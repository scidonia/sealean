/*
** Native access check for the pinned btree page decoder.
**
** The probe compiles the verbatim projection as its whole translation unit
** and drives btreeInitPage on hand-built 512-byte page images. Two allocation
** shapes stand in for the pager:
**
**   pager   malloc(512 + 8 + sizeof(MemPage)); the 8-byte PgHdr1 prefix sits
**           at offset 512 and the MemPage at offset 520, with mp->aData at the
**           allocation start. This is the conservative lower bound for the
**           pcache line: szPage + ROUND8(sizeof(PgHdr1)) + szExtra.
**   exact   malloc(512) with a separate static MemPage: the page image has no
**           bytes after its 512-byte buffer.
**
** The bounds are the model's formulas at usableSize 512: maxLeaf 477,
** minLeaf 39, maxLocal 102, minLocal 39, max1bytePayload 102, mxCell 84.
**
** The probe is the harness, not projected source: a one-field sqlite3 for the
** connection flags btreeInitPage reads, and the two VDBE stubs needed to
** link. See docs/planning/btree-source-pin.md section 8 for the boundary.
*/

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SQLITE_BYTEORDER 1234
#define GCC_VERSION 13003000
struct sqlite3 { unsigned flags; };

#ifdef BTREE_PIN_C
#include BTREE_PIN_C
#else
#include "btree_pin.c"
#endif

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

_Static_assert(sizeof(MemPage) == 136, "sizeof(MemPage) is 136");

static BtShared bt;
static struct sqlite3 db;

static u8 *arena;
static size_t arena_len;
#ifdef BTREE_EXACT_ALLOC
static MemPage mp_storage;
#endif
static MemPage *mp;

static void setup_alloc(void){
#ifdef BTREE_EXACT_ALLOC
  arena_len = 512;
  arena = (u8 *)malloc(arena_len);
  mp = &mp_storage;
#else
  arena_len = 512 + 8 + sizeof(MemPage);
  arena = (u8 *)malloc(arena_len);
  mp = (MemPage *)(arena + 520);
#endif
  if( arena==0 ){
    fprintf(stderr, "btree: out of memory\n");
    exit(2);
  }
}

static void reset(void){
  memset(arena, 0, arena_len);
  memset(&bt, 0, sizeof bt);
  memset(&db, 0, sizeof db);
  memset(mp, 0, sizeof *mp);
  bt.pageSize = 512;
  bt.usableSize = 512;
  bt.maxLeaf = 477;
  bt.minLeaf = 39;
  bt.maxLocal = 102;
  bt.minLocal = 39;
  bt.max1bytePayload = 102;
  bt.db = &db;
  mp->pBt = &bt;
  mp->aData = arena;
  mp->pgno = 2;
  mp->hdrOffset = 0;
  mp->isInit = 0;
}

static void put16(u8 *p, unsigned v){
  p[0] = (u8)(v >> 8);
  p[1] = (u8)v;
}

static void build_leaf_table_ok(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 504);
  p[504] = 0x02; p[505] = 0x00;
}
static void build_bad_flag(u8 *p){
  p[0] = 0x00;
}
static void build_ncell_overflow(u8 *p){
  p[0] = 0x0D; put16(p + 3, 65535);
}
static void build_pointer_below(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 4);
}
static void build_pointer_above(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 510);
}
static void build_size_overruns(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 505);
  p[505] = 0x7F; p[506] = 0x00;
}
static void build_interior_child(u8 *p){
  p[0] = 0x05; put16(p + 3, 1); put16(p + 12, 504);
  p[508] = 0x00;
}
static void build_pointer_unchecked(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 4);
}
static void build_page8100(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 400);
  p[400] = 0x81; p[401] = 0x00; p[402] = 0x00;
}
static void build_page8001(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 400);
  p[400] = 0x80; p[401] = 0x01; p[402] = 0x00;
}
static void build_floor(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 504);
  p[504] = 0x00; p[505] = 0x00;
}
static void build_lookahead(u8 *p){
  p[0] = 0x0D; put16(p + 3, 1); put16(p + 8, 508);
  p[508] = 0x80; p[509] = 0x80; p[510] = 0x80; p[511] = 0x80;
}

static void bounds_row(void){
  reset();
  printf("btree: bounds maxLeaf %d minLeaf %d maxLocal %d minLocal %d\n",
         (int)bt.maxLeaf, (int)bt.minLeaf, (int)bt.maxLocal, (int)bt.minLocal);
}

static void decode_row(const char *name, void (*build)(u8 *), unsigned flags){
  int rc;
  reset();
  build(arena);
  db.flags = flags;
  rc = btreeInitPage(mp);
  printf("btree: case %s %s\n", name, rc == SQLITE_OK ? "ok" : "corrupt");
}

static void size_and_decode_row(const char *name, void (*build)(u8 *), int pc){
  u16 sz;
  int rc;
  reset();
  build(arena);
  db.flags = SQLITE_CellSizeCk;
  if( decodeFlags(mp, arena[0]) != SQLITE_OK ){
    printf("btree: size %s 0\n", name);
  }else{
    sz = mp->xCellSize(mp, &arena[pc]);
    printf("btree: size %s %u\n", name, (unsigned)sz);
  }
  reset();
  build(arena);
  db.flags = SQLITE_CellSizeCk;
  rc = btreeInitPage(mp);
  printf("btree: case %s %s\n", name, rc == SQLITE_OK ? "ok" : "corrupt");
}

static void pager_rows(void){
  bounds_row();
  decode_row("leaf-table-ok", build_leaf_table_ok, SQLITE_CellSizeCk);
  decode_row("bad-flag", build_bad_flag, SQLITE_CellSizeCk);
  decode_row("ncell-overflow", build_ncell_overflow, SQLITE_CellSizeCk);
  decode_row("cell-pointer-below-first", build_pointer_below, SQLITE_CellSizeCk);
  decode_row("cell-pointer-above-last", build_pointer_above, SQLITE_CellSizeCk);
  decode_row("cell-size-overruns", build_size_overruns, SQLITE_CellSizeCk);
  decode_row("interior-child", build_interior_child, SQLITE_CellSizeCk);
  decode_row("cell-pointer-unchecked", build_pointer_unchecked, 0);
  size_and_decode_row("page8100", build_page8100, 400);
  size_and_decode_row("page8001", build_page8001, 400);
  size_and_decode_row("floor", build_floor, 504);
  decode_row("lookahead", build_lookahead, SQLITE_CellSizeCk);
}

int main(int argc, char **argv){
  const char *mode;
  setup_alloc();
  mode = argc > 1 ? argv[1] : "good";
#ifdef BTREE_EXACT_ALLOC
  bounds_row();
  if( strcmp(mode, "lookahead")==0 ){
    decode_row("exact-lookahead", build_lookahead, SQLITE_CellSizeCk);
  }else{
    decode_row("exact-good", build_leaf_table_ok, SQLITE_CellSizeCk);
  }
  fflush(stdout);
#else
  (void)argc;
  (void)argv;
  (void)mode;
  pager_rows();
  fflush(stdout);
#endif
  return 0;
}
