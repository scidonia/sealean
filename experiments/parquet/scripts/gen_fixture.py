#!/usr/bin/env python3
"""Generate the bounded flat Parquet fixture and its expected relation.

The byte layout mirrors the uncompressed PLAIN path of sqrl's Parquet test
writer (src/tests.rs): flat required/optional schema, multiple row groups,
DATA_PAGE v1, PLAIN values, RLE/bit-packed definition levels.
"""
import os
import struct

CT_BOOLEAN_TRUE = 1
CT_I32 = 5
CT_I64 = 6
CT_BINARY = 8
CT_LIST = 9
CT_STRUCT = 12

TYPE_BOOLEAN = 0
TYPE_INT64 = 2
TYPE_DOUBLE = 5
TYPE_BYTE_ARRAY = 6

REP_REQUIRED = 0
REP_OPTIONAL = 1
CONVERTED_UTF8 = 0
ENCODING_PLAIN = 0
ENCODING_RLE = 3
ENCODING_RLE_DICTIONARY = 8
CODEC_UNCOMPRESSED = 0
CODEC_SNAPPY = 1
PAGE_DATA_PAGE = 0
PAGE_DICTIONARY_PAGE = 2
PAGE_DATA_PAGE_V2 = 3


class CompactWriter:
    def __init__(self):
        self.bytes = bytearray()

    def raw(self, data):
        self.bytes.extend(data)

    def varint(self, value):
        while True:
            byte = value & 0x7f
            value >>= 7
            if value == 0:
                self.bytes.append(byte)
                return
            self.bytes.append(byte | 0x80)

    def zigzag(self, value):
        raw = ((value << 1) ^ (value >> 63)) & 0xffffffffffffffff
        self.varint(raw)

    def string(self, text):
        data = text.encode("utf-8")
        self.varint(len(data))
        self.raw(data)

    def list_header(self, kind, size):
        if size < 15:
            self.bytes.append((size << 4) | kind)
        else:
            self.bytes.append(0xf0 | kind)
            self.varint(size)

    def field(self, last_id, ident, kind):
        delta = ident - last_id
        if 0 < delta <= 15:
            self.bytes.append((delta << 4) | kind)
        else:
            self.bytes.append(kind)
            self.zigzag(ident)
        return ident

    def stop(self):
        self.bytes.append(0)

    def i32_field(self, last_id, ident, value):
        last_id = self.field(last_id, ident, CT_I32)
        self.zigzag(value)
        return last_id

    def i64_field(self, last_id, ident, value):
        last_id = self.field(last_id, ident, CT_I64)
        self.zigzag(value)
        return last_id


def encode_schema_root(children):
    w = CompactWriter()
    last = 0
    last = w.field(last, 4, CT_BINARY)
    w.string("schema")
    last = w.i32_field(last, 5, children)
    w.stop()
    return bytes(w.bytes)


def encode_schema_leaf(column):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, column["physical_type"])
    last = w.i32_field(last, 3, column["repetition"])
    last = w.field(last, 4, CT_BINARY)
    w.string(column["name"])
    if column.get("converted_type") is not None:
        last = w.i32_field(last, 6, column["converted_type"])
    w.stop()
    return bytes(w.bytes)


def encode_hybrid_bits(values):
    groups = (len(values) + 7) // 8
    w = CompactWriter()
    w.varint((groups << 1) | 1)
    packed = bytearray(groups)
    for i, value in enumerate(values):
        if value:
            packed[i // 8] |= 1 << (i % 8)
    w.raw(packed)
    return bytes(w.bytes)


def encode_definitions(values, nullable):
    if not nullable:
        return b""
    levels = [0 if value is None else 1 for value in values]
    hybrid = encode_hybrid_bits(levels)
    return struct.pack("<I", len(hybrid)) + hybrid


def encode_plain(physical_type, values):
    out = bytearray()
    if physical_type == TYPE_BOOLEAN:
        packed = bytearray((len(values) + 7) // 8)
        for i, value in enumerate(values):
            if value:
                packed[i // 8] |= 1 << (i % 8)
        out.extend(packed)
    elif physical_type == TYPE_INT64:
        for value in values:
            out.extend(struct.pack("<q", value))
    elif physical_type == TYPE_DOUBLE:
        for value in values:
            out.extend(struct.pack("<d", value))
    elif physical_type == TYPE_BYTE_ARRAY:
        for value in values:
            data = value.encode("utf-8")
            out.extend(struct.pack("<I", len(data)))
            out.extend(data)
    else:
        raise ValueError(physical_type)
    return bytes(out)


def encode_page_header(num_values, size):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, PAGE_DATA_PAGE)
    last = w.i32_field(last, 2, size)
    last = w.i32_field(last, 3, size)
    last = w.field(last, 5, CT_STRUCT)
    inner = 0
    inner = w.i32_field(inner, 1, num_values)
    inner = w.i32_field(inner, 2, ENCODING_PLAIN)
    inner = w.i32_field(inner, 3, ENCODING_RLE)
    inner = w.i32_field(inner, 4, ENCODING_RLE)
    w.stop()
    w.stop()
    return bytes(w.bytes)


def encode_column_metadata(column, total_size, data_page_offset):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, column["physical_type"])
    last = w.field(last, 2, CT_LIST)
    w.list_header(CT_I32, 2)
    w.zigzag(ENCODING_PLAIN)
    w.zigzag(ENCODING_RLE)
    last = w.field(last, 3, CT_LIST)
    w.list_header(CT_BINARY, 1)
    w.string(column["name"])
    last = w.i32_field(last, 4, CODEC_UNCOMPRESSED)
    last = w.i64_field(last, 5, column["num_values"])
    last = w.i64_field(last, 6, total_size)
    last = w.i64_field(last, 7, total_size)
    last = w.i64_field(last, 9, data_page_offset)
    w.stop()
    return bytes(w.bytes)


def encode_snappy_literal(payload):
    out = bytearray()
    n = len(payload)
    w = CompactWriter()
    w.varint(n)
    out.extend(w.bytes)
    if n == 0:
        return bytes(out)
    length = n - 1
    if length < 60:
        out.append(length << 2)
    else:
        extra = 1
        while length >= (1 << (8 * extra)):
            extra += 1
        out.append((59 + extra) << 2)
        for index in range(extra):
            out.append((length >> (8 * index)) & 0xff)
    out.extend(payload)
    return bytes(out)


def encode_hybrid_indices(values, width):
    groups = (len(values) + 7) // 8
    w = CompactWriter()
    w.varint((groups << 1) | 1)
    packed = bytearray(groups * width)
    for i, value in enumerate(values):
        for bit in range(width):
            if (value >> bit) & 1:
                pos = i * width + bit
                packed[pos // 8] |= 1 << (pos % 8)
    w.raw(packed)
    return bytes(w.bytes)


def encode_page_header_v1(num_values, uncompressed_size, compressed_size, encoding):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, PAGE_DATA_PAGE)
    last = w.i32_field(last, 2, uncompressed_size)
    last = w.i32_field(last, 3, compressed_size)
    last = w.field(last, 5, CT_STRUCT)
    inner = 0
    inner = w.i32_field(inner, 1, num_values)
    inner = w.i32_field(inner, 2, encoding)
    inner = w.i32_field(inner, 3, ENCODING_RLE)
    inner = w.i32_field(inner, 4, ENCODING_RLE)
    w.stop()
    w.stop()
    return bytes(w.bytes)


def encode_page_header_dictionary(num_values, uncompressed_size, compressed_size):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, PAGE_DICTIONARY_PAGE)
    last = w.i32_field(last, 2, uncompressed_size)
    last = w.i32_field(last, 3, compressed_size)
    last = w.field(last, 7, CT_STRUCT)
    inner = 0
    inner = w.i32_field(inner, 1, num_values)
    inner = w.i32_field(inner, 2, ENCODING_PLAIN)
    w.stop()
    w.stop()
    return bytes(w.bytes)


def encode_page_header_v2(num_values, uncompressed_size, compressed_size,
                          encoding, def_length, is_compressed=True):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, PAGE_DATA_PAGE_V2)
    last = w.i32_field(last, 2, uncompressed_size)
    last = w.i32_field(last, 3, compressed_size)
    last = w.field(last, 8, CT_STRUCT)
    inner = 0
    inner = w.i32_field(inner, 1, num_values)
    inner = w.i32_field(inner, 2, 0)
    inner = w.i32_field(inner, 3, num_values)
    inner = w.i32_field(inner, 4, encoding)
    inner = w.i32_field(inner, 5, def_length)
    inner = w.i32_field(inner, 6, 0)
    if is_compressed:
        inner = w.field(inner, 7, CT_BOOLEAN_TRUE)
    w.stop()
    w.stop()
    return bytes(w.bytes)


def encode_column_metadata_ex(column, total_size, data_page_offset, codec,
                              encodings, dictionary_offset):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, column["physical_type"])
    last = w.field(last, 2, CT_LIST)
    w.list_header(CT_I32, len(encodings))
    for encoding in encodings:
        w.zigzag(encoding)
    last = w.field(last, 3, CT_LIST)
    w.list_header(CT_BINARY, 1)
    w.string(column["name"])
    last = w.i32_field(last, 4, codec)
    last = w.i64_field(last, 5, column["num_values"])
    last = w.i64_field(last, 6, total_size)
    last = w.i64_field(last, 7, total_size)
    last = w.i64_field(last, 9, data_page_offset)
    if dictionary_offset is not None:
        last = w.i64_field(last, 11, dictionary_offset)
    w.stop()
    return bytes(w.bytes)


def encode_column_chunk(file_offset, metadata):
    w = CompactWriter()
    last = 0
    last = w.i64_field(last, 2, file_offset)
    last = w.field(last, 3, CT_STRUCT)
    w.raw(metadata)
    w.stop()
    return bytes(w.bytes)


def encode_row_group(chunks, total_size, num_rows):
    w = CompactWriter()
    last = 0
    last = w.field(last, 1, CT_LIST)
    w.list_header(CT_STRUCT, len(chunks))
    for chunk in chunks:
        w.raw(chunk)
    last = w.i64_field(last, 2, total_size)
    last = w.i64_field(last, 3, num_rows)
    w.stop()
    return bytes(w.bytes)


def encode_file_metadata(schema_elements, num_rows, row_groups):
    w = CompactWriter()
    last = 0
    last = w.i32_field(last, 1, 1)
    last = w.field(last, 2, CT_LIST)
    w.list_header(CT_STRUCT, len(schema_elements))
    for element in schema_elements:
        w.raw(element)
    last = w.i64_field(last, 3, num_rows)
    last = w.field(last, 4, CT_LIST)
    w.list_header(CT_STRUCT, len(row_groups))
    for group in row_groups:
        w.raw(group)
    w.stop()
    return bytes(w.bytes)


def write_fixture(path):
    columns = [
        {"name": "id", "physical_type": TYPE_INT64, "repetition": REP_REQUIRED,
         "converted_type": None, "values": [1, 2, 3, 4]},
        {"name": "name", "physical_type": TYPE_BYTE_ARRAY, "repetition": REP_REQUIRED,
         "converted_type": CONVERTED_UTF8, "values": ["alice", "bob", "carol", "dave"]},
        {"name": "active", "physical_type": TYPE_BOOLEAN, "repetition": REP_REQUIRED,
         "converted_type": None, "values": [True, False, True, False]},
        {"name": "score", "physical_type": TYPE_DOUBLE, "repetition": REP_OPTIONAL,
         "converted_type": None, "values": [1.5, None, 3.5, -2.0]},
        {"name": "note", "physical_type": TYPE_BYTE_ARRAY, "repetition": REP_OPTIONAL,
         "converted_type": CONVERTED_UTF8, "values": ["a", None, "ccc", ""]},
    ]
    total_rows = len(columns[0]["values"])
    group_size = 2
    data = bytearray(b"PAR1")
    schema_elements = [encode_schema_root(len(columns))]
    for column in columns:
        schema_elements.append(encode_schema_leaf(column))

    row_groups = []
    group_start = 0
    while group_start < total_rows:
        group_end = min(group_start + group_size, total_rows)
        group_rows = group_end - group_start
        chunks = []
        total_size = 0
        for column in columns:
            values = column["values"][group_start:group_end]
            chunk_start = len(data)
            definitions = encode_definitions(values, column["repetition"] == REP_OPTIONAL)
            non_null = [value for value in values if value is not None]
            payload = definitions + encode_plain(column["physical_type"], non_null)
            data_page_offset = len(data)
            header = encode_page_header(group_rows, len(payload))
            data.extend(header)
            data.extend(payload)
            chunk_size = len(data) - chunk_start
            total_size += chunk_size
            meta = encode_column_metadata(
                {**column, "num_values": group_rows}, chunk_size, data_page_offset)
            chunks.append(encode_column_chunk(chunk_start, meta))
        row_groups.append(encode_row_group(chunks, total_size, group_rows))
        group_start = group_end

    metadata = encode_file_metadata(schema_elements, total_rows, row_groups)
    data.extend(metadata)
    data.extend(struct.pack("<I", len(metadata)))
    data.extend(b"PAR1")
    with open(path, "wb") as handle:
        handle.write(data)


def write_expected(path):
    lines = [
        "COLS 5",
        "COL id INT64 REQUIRED NONE",
        "COL name BYTE_ARRAY REQUIRED UTF8",
        "COL active BOOLEAN REQUIRED NONE",
        "COL score DOUBLE OPTIONAL NONE",
        "COL note BYTE_ARRAY OPTIONAL UTF8",
        "ROWS 4",
        "ROW 0 INT64:1 BYTES:616c696365 BOOL:1 DOUBLE:3ff8000000000000 BYTES:61",
        "ROW 1 INT64:2 BYTES:626f62 BOOL:0 NULL NULL",
        "ROW 2 INT64:3 BYTES:6361726f6c BOOL:1 DOUBLE:400c000000000000 BYTES:636363",
        "ROW 3 INT64:4 BYTES:64617665 BOOL:0 DOUBLE:c000000000000000 BYTES:",
    ]
    with open(path, "w", encoding="utf-8") as handle:
        handle.write("\n".join(lines) + "\n")


PHYSICAL_NAMES = {
    TYPE_BOOLEAN: "BOOLEAN",
    TYPE_INT64: "INT64",
    TYPE_DOUBLE: "DOUBLE",
    TYPE_BYTE_ARRAY: "BYTE_ARRAY",
}


def render_expected(columns, num_rows):
    lines = ["COLS %d" % len(columns)]
    for column in columns:
        converted = "NONE"
        if column.get("converted_type") == CONVERTED_UTF8:
            converted = "UTF8"
        rep = "REQUIRED" if column["repetition"] == REP_REQUIRED else "OPTIONAL"
        lines.append("COL %s %s %s %s" % (
            column["name"], PHYSICAL_NAMES[column["physical_type"]], rep, converted))
    lines.append("ROWS %d" % num_rows)
    for row in range(num_rows):
        cells = []
        for column in columns:
            value = column["values"][row]
            if value is None:
                cells.append("NULL")
            elif column["physical_type"] == TYPE_BOOLEAN:
                cells.append("BOOL:%d" % (1 if value else 0))
            elif column["physical_type"] == TYPE_INT64:
                cells.append("INT64:%d" % value)
            elif column["physical_type"] == TYPE_DOUBLE:
                bits = struct.unpack("<Q", struct.pack("<d", value))[0]
                cells.append("DOUBLE:%016x" % bits)
            elif column["physical_type"] == TYPE_BYTE_ARRAY:
                cells.append("BYTES:" + value.encode("utf-8").hex())
        lines.append("ROW %d %s" % (row, " ".join(cells)))
    return "\n".join(lines) + "\n"


def write_dictionary_fixture(path, expected_path, use_v2):
    columns = [
        {"name": "id", "physical_type": TYPE_INT64, "repetition": REP_REQUIRED,
         "converted_type": None, "dictionary": False,
         "values": [1, 2, 3, 4, 5, 6]},
        {"name": "name", "physical_type": TYPE_BYTE_ARRAY, "repetition": REP_REQUIRED,
         "converted_type": CONVERTED_UTF8, "dictionary": True,
         "values": ["alpha", "beta", "alpha", "gamma", "beta", "alpha"]},
        {"name": "active", "physical_type": TYPE_BOOLEAN, "repetition": REP_REQUIRED,
         "converted_type": None, "dictionary": True,
         "values": [True, False, True, True, False, True]},
        {"name": "score", "physical_type": TYPE_DOUBLE, "repetition": REP_OPTIONAL,
         "converted_type": None, "dictionary": False,
         "values": [1.5, None, 3.5, 4.0, None, 6.5]},
        {"name": "note", "physical_type": TYPE_BYTE_ARRAY, "repetition": REP_OPTIONAL,
         "converted_type": CONVERTED_UTF8, "dictionary": True,
         "values": ["x", None, "xyz", "x", "q", None]},
    ]
    total_rows = len(columns[0]["values"])
    group_size = 3
    data = bytearray(b"PAR1")
    schema_elements = [encode_schema_root(len(columns))]
    for column in columns:
        schema_elements.append(encode_schema_leaf(column))
    row_groups = []
    group_start = 0
    while group_start < total_rows:
        group_end = min(group_start + group_size, total_rows)
        group_rows = group_end - group_start
        chunks = []
        total_size = 0
        for column in columns:
            values = column["values"][group_start:group_end]
            chunk_start = len(data)
            nullable = column["repetition"] == REP_OPTIONAL
            non_null = [value for value in values if value is not None]
            dictionary_offset = None
            encodings = [ENCODING_PLAIN, ENCODING_RLE]
            if column["dictionary"]:
                dictionary_values = []
                indices = []
                for value in non_null:
                    if value not in dictionary_values:
                        dictionary_values.append(value)
                    indices.append(dictionary_values.index(value))
                dictionary_payload = encode_plain(column["physical_type"], dictionary_values)
                dictionary_header = encode_page_header_dictionary(
                    len(dictionary_values), len(dictionary_payload),
                    len(encode_snappy_literal(dictionary_payload)))
                dictionary_offset = len(data)
                data.extend(dictionary_header)
                data.extend(encode_snappy_literal(dictionary_payload))
                width = max(1, (len(dictionary_values) - 1).bit_length())
                value_payload = bytes([width]) + encode_hybrid_indices(indices, width)
                encodings.append(ENCODING_RLE_DICTIONARY)
                data_encoding = ENCODING_RLE_DICTIONARY
            else:
                value_payload = encode_plain(column["physical_type"], non_null)
                data_encoding = ENCODING_PLAIN
            data_page_offset = len(data)
            if use_v2:
                if nullable:
                    levels = [0 if value is None else 1 for value in values]
                    level_bytes = encode_hybrid_bits(levels)
                else:
                    level_bytes = b""
                compressed_values = encode_snappy_literal(value_payload)
                page_payload = level_bytes + compressed_values
                header = encode_page_header_v2(
                    group_rows, len(level_bytes) + len(value_payload),
                    len(page_payload), data_encoding, len(level_bytes), True)
            else:
                definitions = encode_definitions(values, nullable)
                page_payload = encode_snappy_literal(definitions + value_payload)
                header = encode_page_header_v1(
                    group_rows, len(definitions) + len(value_payload),
                    len(page_payload), data_encoding)
            data.extend(header)
            data.extend(page_payload)
            chunk_size = len(data) - chunk_start
            total_size += chunk_size
            meta = encode_column_metadata_ex(
                {**column, "num_values": group_rows}, chunk_size,
                data_page_offset, CODEC_SNAPPY, encodings, dictionary_offset)
            chunks.append(encode_column_chunk(chunk_start, meta))
        row_groups.append(encode_row_group(chunks, total_size, group_rows))
        group_start = group_end
    metadata = encode_file_metadata(schema_elements, total_rows, row_groups)
    data.extend(metadata)
    data.extend(struct.pack("<I", len(metadata)))
    data.extend(b"PAR1")
    with open(path, "wb") as handle:
        handle.write(data)
    with open(expected_path, "w", encoding="utf-8") as handle:
        handle.write(render_expected(columns, total_rows))


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    fixtures = os.path.join(root, "fixtures")
    os.makedirs(fixtures, exist_ok=True)
    write_fixture(os.path.join(fixtures, "parquet_core.parquet"))
    write_expected(os.path.join(fixtures, "parquet_core.expected"))
    expected = os.path.join(fixtures, "parquet_dict_snappy.expected")
    write_dictionary_fixture(
        os.path.join(fixtures, "parquet_dict_snappy.parquet"), expected, False)
    write_dictionary_fixture(
        os.path.join(fixtures, "parquet_dict_snappy_v2.parquet"), expected, True)


if __name__ == "__main__":
    main()
