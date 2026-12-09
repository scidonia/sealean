/*
** Layout probe for the pinned SQLite build profile.
**
** The probe compiles the verbatim projection as its whole translation unit,
** asserts the recorded widths, sizes, alignments and field offsets at compile
** time, and prints the same facts as one tab-separated row each. Building
** against a different type layout fails the build instead of printing a
** different number.
*/

#include <stdio.h>

#include "wal_pin.c"

_Static_assert(sizeof(u8) == 1, "u8 is 1 byte");
_Static_assert(sizeof(u16) == 2, "u16 is 2 bytes");
_Static_assert(sizeof(u32) == 4, "u32 is 4 bytes");
_Static_assert(sizeof(u64) == 8, "u64 is 8 bytes");
_Static_assert(sizeof(i16) == 2, "i16 is 2 bytes");
_Static_assert(sizeof(i64) == 8, "i64 is 8 bytes");
_Static_assert(sizeof(int) == 4, "int is 4 bytes");
_Static_assert(sizeof(long) == 8, "long is 8 bytes");
_Static_assert(sizeof(void *) == 8, "void pointer is 8 bytes");

_Static_assert(sizeof(Wal) == 144, "sizeof(Wal) is 144");
_Static_assert(_Alignof(Wal) == 8, "alignof(Wal) is 8");
_Static_assert(offsetof(Wal, pVfs) == 0, "Wal.pVfs at 0");
_Static_assert(offsetof(Wal, pDbFd) == 8, "Wal.pDbFd at 8");
_Static_assert(offsetof(Wal, pWalFd) == 16, "Wal.pWalFd at 16");
_Static_assert(offsetof(Wal, iCallback) == 24, "Wal.iCallback at 24");
_Static_assert(offsetof(Wal, mxWalSize) == 32, "Wal.mxWalSize at 32");
_Static_assert(offsetof(Wal, nWiData) == 40, "Wal.nWiData at 40");
_Static_assert(offsetof(Wal, szFirstBlock) == 44, "Wal.szFirstBlock at 44");
_Static_assert(offsetof(Wal, apWiData) == 48, "Wal.apWiData at 48");
_Static_assert(offsetof(Wal, szPage) == 56, "Wal.szPage at 56");
_Static_assert(offsetof(Wal, readLock) == 60, "Wal.readLock at 60");
_Static_assert(offsetof(Wal, syncFlags) == 62, "Wal.syncFlags at 62");
_Static_assert(offsetof(Wal, exclusiveMode) == 63, "Wal.exclusiveMode at 63");
_Static_assert(offsetof(Wal, writeLock) == 64, "Wal.writeLock at 64");
_Static_assert(offsetof(Wal, ckptLock) == 65, "Wal.ckptLock at 65");
_Static_assert(offsetof(Wal, readOnly) == 66, "Wal.readOnly at 66");
_Static_assert(offsetof(Wal, truncateOnCommit) == 67, "Wal.truncateOnCommit at 67");
_Static_assert(offsetof(Wal, syncHeader) == 68, "Wal.syncHeader at 68");
_Static_assert(offsetof(Wal, padToSectorBoundary) == 69, "Wal.padToSectorBoundary at 69");
_Static_assert(offsetof(Wal, bShmUnreliable) == 70, "Wal.bShmUnreliable at 70");
_Static_assert(offsetof(Wal, hdr) == 72, "Wal.hdr at 72");
_Static_assert(offsetof(Wal, minFrame) == 120, "Wal.minFrame at 120");
_Static_assert(offsetof(Wal, iReCksum) == 124, "Wal.iReCksum at 124");
_Static_assert(offsetof(Wal, zWalName) == 128, "Wal.zWalName at 128");
_Static_assert(offsetof(Wal, nCkpt) == 136, "Wal.nCkpt at 136");

_Static_assert(sizeof(WalIndexHdr) == 48, "sizeof(WalIndexHdr) is 48");
_Static_assert(_Alignof(WalIndexHdr) == 4, "alignof(WalIndexHdr) is 4");
_Static_assert(offsetof(WalIndexHdr, iVersion) == 0, "WalIndexHdr.iVersion at 0");
_Static_assert(offsetof(WalIndexHdr, unused) == 4, "WalIndexHdr.unused at 4");
_Static_assert(offsetof(WalIndexHdr, iChange) == 8, "WalIndexHdr.iChange at 8");
_Static_assert(offsetof(WalIndexHdr, isInit) == 12, "WalIndexHdr.isInit at 12");
_Static_assert(offsetof(WalIndexHdr, bigEndCksum) == 13, "WalIndexHdr.bigEndCksum at 13");
_Static_assert(offsetof(WalIndexHdr, szPage) == 14, "WalIndexHdr.szPage at 14");
_Static_assert(offsetof(WalIndexHdr, mxFrame) == 16, "WalIndexHdr.mxFrame at 16");
_Static_assert(offsetof(WalIndexHdr, nPage) == 20, "WalIndexHdr.nPage at 20");
_Static_assert(offsetof(WalIndexHdr, aFrameCksum) == 24, "WalIndexHdr.aFrameCksum at 24");
_Static_assert(offsetof(WalIndexHdr, aSalt) == 32, "WalIndexHdr.aSalt at 32");
_Static_assert(offsetof(WalIndexHdr, aCksum) == 40, "WalIndexHdr.aCksum at 40");

_Static_assert(WAL_FRAME_HDRSIZE == 24, "WAL frame header is 24 bytes");
_Static_assert(SQLITE_BYTEORDER == 1234, "byte order is little-endian 1234");
_Static_assert(SQLITE_BIGENDIAN == 0, "big-endian flag is 0");
_Static_assert(SQLITE_LITTLEENDIAN == 1, "little-endian flag is 1");

static void exercise_projection(void) {
  Wal wal;
  u32 words[2] = {0, 0};
  u32 out[2] = {0, 0};
  u32 page = 0;
  u32 truncate = 0;
  u8 data[8];
  u8 frame[WAL_FRAME_HDRSIZE];

  memset(&wal, 0, sizeof wal);
  memset(data, 0, sizeof data);
  memset(frame, 0, sizeof frame);

  (void)walDecodeFrame(&wal, &page, &truncate, data, frame);
  walChecksumBytes(1, (u8 *)words, (int)sizeof words, NULL, out);
}

int main(void) {
  exercise_projection();

  printf("width\tu8\t%zu\n", sizeof(u8));
  printf("width\tu16\t%zu\n", sizeof(u16));
  printf("width\tu32\t%zu\n", sizeof(u32));
  printf("width\tu64\t%zu\n", sizeof(u64));
  printf("width\ti16\t%zu\n", sizeof(i16));
  printf("width\ti64\t%zu\n", sizeof(i64));
  printf("width\tint\t%zu\n", sizeof(int));
  printf("width\tlong\t%zu\n", sizeof(long));
  printf("width\tvoidptr\t%zu\n", sizeof(void *));

  printf("type\tWal.size\t%zu\n", sizeof(Wal));
  printf("type\tWal.align\t%zu\n", (size_t)_Alignof(Wal));
  printf("field\tWal.pVfs\t%zu\n", offsetof(Wal, pVfs));
  printf("field\tWal.pDbFd\t%zu\n", offsetof(Wal, pDbFd));
  printf("field\tWal.pWalFd\t%zu\n", offsetof(Wal, pWalFd));
  printf("field\tWal.iCallback\t%zu\n", offsetof(Wal, iCallback));
  printf("field\tWal.mxWalSize\t%zu\n", offsetof(Wal, mxWalSize));
  printf("field\tWal.nWiData\t%zu\n", offsetof(Wal, nWiData));
  printf("field\tWal.szFirstBlock\t%zu\n", offsetof(Wal, szFirstBlock));
  printf("field\tWal.apWiData\t%zu\n", offsetof(Wal, apWiData));
  printf("field\tWal.szPage\t%zu\n", offsetof(Wal, szPage));
  printf("field\tWal.readLock\t%zu\n", offsetof(Wal, readLock));
  printf("field\tWal.syncFlags\t%zu\n", offsetof(Wal, syncFlags));
  printf("field\tWal.exclusiveMode\t%zu\n", offsetof(Wal, exclusiveMode));
  printf("field\tWal.writeLock\t%zu\n", offsetof(Wal, writeLock));
  printf("field\tWal.ckptLock\t%zu\n", offsetof(Wal, ckptLock));
  printf("field\tWal.readOnly\t%zu\n", offsetof(Wal, readOnly));
  printf("field\tWal.truncateOnCommit\t%zu\n", offsetof(Wal, truncateOnCommit));
  printf("field\tWal.syncHeader\t%zu\n", offsetof(Wal, syncHeader));
  printf("field\tWal.padToSectorBoundary\t%zu\n", offsetof(Wal, padToSectorBoundary));
  printf("field\tWal.bShmUnreliable\t%zu\n", offsetof(Wal, bShmUnreliable));
  printf("field\tWal.hdr\t%zu\n", offsetof(Wal, hdr));
  printf("field\tWal.minFrame\t%zu\n", offsetof(Wal, minFrame));
  printf("field\tWal.iReCksum\t%zu\n", offsetof(Wal, iReCksum));
  printf("field\tWal.zWalName\t%zu\n", offsetof(Wal, zWalName));
  printf("field\tWal.nCkpt\t%zu\n", offsetof(Wal, nCkpt));

  printf("type\tWalIndexHdr.size\t%zu\n", sizeof(WalIndexHdr));
  printf("type\tWalIndexHdr.align\t%zu\n", (size_t)_Alignof(WalIndexHdr));
  printf("field\tWalIndexHdr.iVersion\t%zu\n", offsetof(WalIndexHdr, iVersion));
  printf("field\tWalIndexHdr.unused\t%zu\n", offsetof(WalIndexHdr, unused));
  printf("field\tWalIndexHdr.iChange\t%zu\n", offsetof(WalIndexHdr, iChange));
  printf("field\tWalIndexHdr.isInit\t%zu\n", offsetof(WalIndexHdr, isInit));
  printf("field\tWalIndexHdr.bigEndCksum\t%zu\n", offsetof(WalIndexHdr, bigEndCksum));
  printf("field\tWalIndexHdr.szPage\t%zu\n", offsetof(WalIndexHdr, szPage));
  printf("field\tWalIndexHdr.mxFrame\t%zu\n", offsetof(WalIndexHdr, mxFrame));
  printf("field\tWalIndexHdr.nPage\t%zu\n", offsetof(WalIndexHdr, nPage));
  printf("field\tWalIndexHdr.aFrameCksum\t%zu\n", offsetof(WalIndexHdr, aFrameCksum));
  printf("field\tWalIndexHdr.aSalt\t%zu\n", offsetof(WalIndexHdr, aSalt));
  printf("field\tWalIndexHdr.aCksum\t%zu\n", offsetof(WalIndexHdr, aCksum));

  return 0;
}
