/*
** Layout and decode probe for the pinned SQLite btree build profile.
**
** The probe compiles the verbatim projection as its whole translation unit,
** asserts the recorded widths, sizes and field offsets at compile time, and
** prints the same facts as one row each. Building against a different type
** layout fails the build instead of printing a different number.
**
** It then drives the projected btreeInitPage / btreeCellSizeCheck path on
** hand-built pages and prints one decode row per case. The preamble below is
** the harness model, not projected source: a one-field sqlite3 for the
** connection flags btreeInitPage reads, and the two VDBE stubs needed to
** link. See docs/planning/btree-source-pin.md section 8 for the boundary.
*/

#include <stdio.h>
#include <string.h>

#define SQLITE_BYTEORDER 1234
#define GCC_VERSION 13003000
struct sqlite3 { unsigned flags; };

#include "btree_pin.c"

int sqlite3CorruptError(int lineno){
  (void)lineno;
  return SQLITE_CORRUPT;
}
void sqlite3VdbeSerialGet(const unsigned char *a, u32 serial_type, Mem *pMem){
  (void)a;
  (void)serial_type;
  (void)pMem;
}
void sqlite3VdbeMemSetNull(Mem *pMem){
  (void)pMem;
}

_Static_assert(sizeof(u8) == 1, "u8 is 1 byte");
_Static_assert(sizeof(u16) == 2, "u16 is 2 bytes");
_Static_assert(sizeof(u32) == 4, "u32 is 4 bytes");
_Static_assert(sizeof(u64) == 8, "u64 is 8 bytes");
_Static_assert(sizeof(i8) == 1, "i8 is 1 byte");
_Static_assert(sizeof(i16) == 2, "i16 is 2 bytes");
_Static_assert(sizeof(i64) == 8, "i64 is 8 bytes");
_Static_assert(sizeof(int) == 4, "int is 4 bytes");
_Static_assert(sizeof(long) == 8, "long is 8 bytes");
_Static_assert(sizeof(void *) == 8, "void pointer is 8 bytes");

_Static_assert(sizeof(Mem) == 56, "sizeof(Mem) is 56");
_Static_assert(offsetof(Mem, u) == 0, "Mem.u at 0");
_Static_assert(offsetof(Mem, z) == 8, "Mem.z at 8");
_Static_assert(offsetof(Mem, n) == 16, "Mem.n at 16");
_Static_assert(offsetof(Mem, flags) == 20, "Mem.flags at 20");
_Static_assert(offsetof(Mem, enc) == 22, "Mem.enc at 22");
_Static_assert(offsetof(Mem, eSubtype) == 23, "Mem.eSubtype at 23");
_Static_assert(offsetof(Mem, db) == 24, "Mem.db at 24");
_Static_assert(offsetof(Mem, szMalloc) == 32, "Mem.szMalloc at 32");
_Static_assert(offsetof(Mem, uTemp) == 36, "Mem.uTemp at 36");
_Static_assert(offsetof(Mem, zMalloc) == 40, "Mem.zMalloc at 40");
_Static_assert(offsetof(Mem, xDel) == 48, "Mem.xDel at 48");

_Static_assert(sizeof(KeyInfo) == 32, "sizeof(KeyInfo) is 32");
_Static_assert(offsetof(KeyInfo, nRef) == 0, "KeyInfo.nRef at 0");
_Static_assert(offsetof(KeyInfo, enc) == 4, "KeyInfo.enc at 4");
_Static_assert(offsetof(KeyInfo, nKeyField) == 6, "KeyInfo.nKeyField at 6");
_Static_assert(offsetof(KeyInfo, nAllField) == 8, "KeyInfo.nAllField at 8");
_Static_assert(offsetof(KeyInfo, db) == 16, "KeyInfo.db at 16");
_Static_assert(offsetof(KeyInfo, aSortFlags) == 24, "KeyInfo.aSortFlags at 24");
_Static_assert(offsetof(KeyInfo, aColl) == 32, "KeyInfo.aColl at 32");

_Static_assert(sizeof(UnpackedRecord) == 40, "sizeof(UnpackedRecord) is 40");
_Static_assert(offsetof(UnpackedRecord, pKeyInfo) == 0, "UnpackedRecord.pKeyInfo at 0");
_Static_assert(offsetof(UnpackedRecord, aMem) == 8, "UnpackedRecord.aMem at 8");
_Static_assert(offsetof(UnpackedRecord, u) == 16, "UnpackedRecord.u at 16");
_Static_assert(offsetof(UnpackedRecord, n) == 24, "UnpackedRecord.n at 24");
_Static_assert(offsetof(UnpackedRecord, nField) == 28, "UnpackedRecord.nField at 28");
_Static_assert(offsetof(UnpackedRecord, default_rc) == 30, "UnpackedRecord.default_rc at 30");
_Static_assert(offsetof(UnpackedRecord, errCode) == 31, "UnpackedRecord.errCode at 31");
_Static_assert(offsetof(UnpackedRecord, r1) == 32, "UnpackedRecord.r1 at 32");
_Static_assert(offsetof(UnpackedRecord, r2) == 33, "UnpackedRecord.r2 at 33");
_Static_assert(offsetof(UnpackedRecord, eqSeen) == 34, "UnpackedRecord.eqSeen at 34");

_Static_assert(sizeof(MemPage) == 136, "sizeof(MemPage) is 136");
_Static_assert(offsetof(MemPage, isInit) == 0, "MemPage.isInit at 0");
_Static_assert(offsetof(MemPage, pgno) == 4, "MemPage.pgno at 4");
_Static_assert(offsetof(MemPage, maxLocal) == 14, "MemPage.maxLocal at 14");
_Static_assert(offsetof(MemPage, pBt) == 72, "MemPage.pBt at 72");
_Static_assert(offsetof(MemPage, aData) == 80, "MemPage.aData at 80");
_Static_assert(offsetof(MemPage, pDbPage) == 112, "MemPage.pDbPage at 112");
_Static_assert(offsetof(MemPage, xCellSize) == 120, "MemPage.xCellSize at 120");
_Static_assert(offsetof(MemPage, xParseCell) == 128, "MemPage.xParseCell at 128");

_Static_assert(sizeof(BtShared) == 152, "sizeof(BtShared) is 152");
_Static_assert(offsetof(BtShared, pPager) == 0, "BtShared.pPager at 0");
_Static_assert(offsetof(BtShared, db) == 8, "BtShared.db at 8");
_Static_assert(offsetof(BtShared, pageSize) == 52, "BtShared.pageSize at 52");
_Static_assert(offsetof(BtShared, usableSize) == 56, "BtShared.usableSize at 56");
_Static_assert(offsetof(BtShared, mutex) == 88, "BtShared.mutex at 88");

_Static_assert(sizeof(CellInfo) == 24, "sizeof(CellInfo) is 24");
_Static_assert(offsetof(CellInfo, nKey) == 0, "CellInfo.nKey at 0");
_Static_assert(offsetof(CellInfo, pPayload) == 8, "CellInfo.pPayload at 8");
_Static_assert(offsetof(CellInfo, nPayload) == 16, "CellInfo.nPayload at 16");
_Static_assert(offsetof(CellInfo, nLocal) == 20, "CellInfo.nLocal at 20");
_Static_assert(offsetof(CellInfo, nSize) == 22, "CellInfo.nSize at 22");

static u8 page[520];
static BtShared bt;
static struct sqlite3 db;
static MemPage mp;

static void reset(void){
  memset(page, 0, sizeof page);
  memset(&bt, 0, sizeof bt);
  memset(&mp, 0, sizeof mp);
  db.flags = 0;
  bt.pageSize = 512;
  bt.usableSize = 512;
  bt.maxLocal = 100;
  bt.minLocal = 10;
  bt.maxLeaf = 100;
  bt.minLeaf = 10;
  bt.max1bytePayload = 100;
  bt.db = &db;
  mp.pBt = &bt;
  mp.aData = page;
  mp.pgno = 2;
  mp.hdrOffset = 0;
  mp.isInit = 0;
}

static void put16(u8 *p, unsigned v){
  p[0] = (u8)(v >> 8);
  p[1] = (u8)v;
}

static int failures;

static void decode_case(const char *name, const char *want){
  int rc = btreeInitPage(&mp);
  const char *got = rc == SQLITE_OK ? "ok" : "corrupt";
  printf("decode %s %s\n", name, got);
  if (strcmp(got, want) != 0){
    fprintf(stderr, "decode %s: expected %s, got %s (rc %d)\n", name, want, got, rc);
    failures++;
  }
}

int main(void){
  printf("layout u8 %zu\n", sizeof(u8));
  printf("layout u16 %zu\n", sizeof(u16));
  printf("layout u32 %zu\n", sizeof(u32));
  printf("layout u64 %zu\n", sizeof(u64));
  printf("layout i8 %zu\n", sizeof(i8));
  printf("layout i16 %zu\n", sizeof(i16));
  printf("layout i64 %zu\n", sizeof(i64));
  printf("layout int %zu\n", sizeof(int));
  printf("layout long %zu\n", sizeof(long));
  printf("layout voidptr %zu\n", sizeof(void *));
  printf("layout Mem.size %zu\n", sizeof(Mem));
  printf("layout Mem.u %zu\n", offsetof(Mem, u));
  printf("layout Mem.z %zu\n", offsetof(Mem, z));
  printf("layout Mem.n %zu\n", offsetof(Mem, n));
  printf("layout Mem.flags %zu\n", offsetof(Mem, flags));
  printf("layout Mem.enc %zu\n", offsetof(Mem, enc));
  printf("layout Mem.eSubtype %zu\n", offsetof(Mem, eSubtype));
  printf("layout Mem.db %zu\n", offsetof(Mem, db));
  printf("layout Mem.szMalloc %zu\n", offsetof(Mem, szMalloc));
  printf("layout Mem.uTemp %zu\n", offsetof(Mem, uTemp));
  printf("layout Mem.zMalloc %zu\n", offsetof(Mem, zMalloc));
  printf("layout Mem.xDel %zu\n", offsetof(Mem, xDel));
  printf("layout KeyInfo.size %zu\n", sizeof(KeyInfo));
  printf("layout KeyInfo.nRef %zu\n", offsetof(KeyInfo, nRef));
  printf("layout KeyInfo.enc %zu\n", offsetof(KeyInfo, enc));
  printf("layout KeyInfo.nKeyField %zu\n", offsetof(KeyInfo, nKeyField));
  printf("layout KeyInfo.nAllField %zu\n", offsetof(KeyInfo, nAllField));
  printf("layout KeyInfo.db %zu\n", offsetof(KeyInfo, db));
  printf("layout KeyInfo.aSortFlags %zu\n", offsetof(KeyInfo, aSortFlags));
  printf("layout KeyInfo.aColl %zu\n", offsetof(KeyInfo, aColl));
  printf("layout UnpackedRecord.size %zu\n", sizeof(UnpackedRecord));
  printf("layout UnpackedRecord.pKeyInfo %zu\n", offsetof(UnpackedRecord, pKeyInfo));
  printf("layout UnpackedRecord.aMem %zu\n", offsetof(UnpackedRecord, aMem));
  printf("layout UnpackedRecord.u %zu\n", offsetof(UnpackedRecord, u));
  printf("layout UnpackedRecord.n %zu\n", offsetof(UnpackedRecord, n));
  printf("layout UnpackedRecord.nField %zu\n", offsetof(UnpackedRecord, nField));
  printf("layout UnpackedRecord.default_rc %zu\n", offsetof(UnpackedRecord, default_rc));
  printf("layout UnpackedRecord.errCode %zu\n", offsetof(UnpackedRecord, errCode));
  printf("layout UnpackedRecord.r1 %zu\n", offsetof(UnpackedRecord, r1));
  printf("layout UnpackedRecord.r2 %zu\n", offsetof(UnpackedRecord, r2));
  printf("layout UnpackedRecord.eqSeen %zu\n", offsetof(UnpackedRecord, eqSeen));
  printf("layout MemPage.size %zu\n", sizeof(MemPage));
  printf("layout MemPage.isInit %zu\n", offsetof(MemPage, isInit));
  printf("layout MemPage.pgno %zu\n", offsetof(MemPage, pgno));
  printf("layout MemPage.maxLocal %zu\n", offsetof(MemPage, maxLocal));
  printf("layout MemPage.pBt %zu\n", offsetof(MemPage, pBt));
  printf("layout MemPage.aData %zu\n", offsetof(MemPage, aData));
  printf("layout MemPage.pDbPage %zu\n", offsetof(MemPage, pDbPage));
  printf("layout MemPage.xCellSize %zu\n", offsetof(MemPage, xCellSize));
  printf("layout MemPage.xParseCell %zu\n", offsetof(MemPage, xParseCell));
  printf("layout BtShared.size %zu\n", sizeof(BtShared));
  printf("layout BtShared.pPager %zu\n", offsetof(BtShared, pPager));
  printf("layout BtShared.db %zu\n", offsetof(BtShared, db));
  printf("layout BtShared.pageSize %zu\n", offsetof(BtShared, pageSize));
  printf("layout BtShared.usableSize %zu\n", offsetof(BtShared, usableSize));
  printf("layout BtShared.mutex %zu\n", offsetof(BtShared, mutex));
  printf("layout CellInfo.size %zu\n", sizeof(CellInfo));
  printf("layout CellInfo.nKey %zu\n", offsetof(CellInfo, nKey));
  printf("layout CellInfo.pPayload %zu\n", offsetof(CellInfo, pPayload));
  printf("layout CellInfo.nPayload %zu\n", offsetof(CellInfo, nPayload));
  printf("layout CellInfo.nLocal %zu\n", offsetof(CellInfo, nLocal));
  printf("layout CellInfo.nSize %zu\n", offsetof(CellInfo, nSize));

  reset();
  page[0] = 0x0D;
  put16(&page[3], 1);
  put16(&page[8], 504);
  page[504] = 0x02;
  page[505] = 0x00;
  db.flags = SQLITE_CellSizeCk;
  decode_case("leaf-table-ok", "ok");

  reset();
  page[0] = 0x00;
  decode_case("bad-flag", "corrupt");

  reset();
  page[0] = 0x0D;
  put16(&page[3], 65535);
  decode_case("ncell-overflow", "corrupt");

  reset();
  page[0] = 0x0D;
  put16(&page[3], 1);
  put16(&page[8], 4);
  db.flags = SQLITE_CellSizeCk;
  decode_case("cell-pointer-below-first", "corrupt");

  reset();
  page[0] = 0x0D;
  put16(&page[3], 1);
  put16(&page[8], 510);
  db.flags = SQLITE_CellSizeCk;
  decode_case("cell-pointer-above-last", "corrupt");

  reset();
  page[0] = 0x0D;
  put16(&page[3], 1);
  put16(&page[8], 505);
  page[505] = 0x7F;
  page[506] = 0x00;
  db.flags = SQLITE_CellSizeCk;
  decode_case("cell-size-overruns", "corrupt");

  reset();
  page[0] = 0x05;
  put16(&page[3], 1);
  put16(&page[12], 504);
  page[508] = 0x00;
  db.flags = SQLITE_CellSizeCk;
  decode_case("interior-child", "ok");

  reset();
  page[0] = 0x0D;
  put16(&page[3], 1);
  put16(&page[8], 4);
  decode_case("cell-pointer-unchecked", "ok");

  return failures == 0 ? 0 : 1;
}
