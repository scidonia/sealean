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
CODEC_UNCOMPRESSED = 0
PAGE_DATA_PAGE = 0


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


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    fixtures = os.path.join(root, "fixtures")
    os.makedirs(fixtures, exist_ok=True)
    write_fixture(os.path.join(fixtures, "parquet_core.parquet"))
    write_expected(os.path.join(fixtures, "parquet_core.expected"))


if __name__ == "__main__":
    main()
