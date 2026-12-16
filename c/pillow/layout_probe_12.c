/*
** Layout probe for the Pillow 12.3.0 codec state.
**
** The struct is Pillow's own and does not depend on the libjpeg configuration
** macros, so one translation unit compiles the pinned 12.3.0 Imaging.h and
** prints the recorded size, alignment and field offsets. Every row is also a
** compile-time fact: a different layout fails the build instead of printing a
** different number, and the checker compares the printed rows with its
** embedded table.
*/

#include <stdio.h>
#include <stddef.h>

#include <Python.h>

#include "Imaging.h"

_Static_assert(sizeof(struct ImagingCodecStateInstance) == 80,
               "sizeof(struct ImagingCodecStateInstance) is 80");
_Static_assert(_Alignof(struct ImagingCodecStateInstance) == 8,
               "alignof(struct ImagingCodecStateInstance) is 8");
_Static_assert(offsetof(struct ImagingCodecStateInstance, count) == 0,
               "ImagingCodecStateInstance.count at 0");
_Static_assert(offsetof(struct ImagingCodecStateInstance, state) == 4,
               "ImagingCodecStateInstance.state at 4");
_Static_assert(offsetof(struct ImagingCodecStateInstance, errcode) == 8,
               "ImagingCodecStateInstance.errcode at 8");
_Static_assert(offsetof(struct ImagingCodecStateInstance, y) == 16,
               "ImagingCodecStateInstance.y at 16");
_Static_assert(offsetof(struct ImagingCodecStateInstance, xsize) == 24,
               "ImagingCodecStateInstance.xsize at 24");
_Static_assert(offsetof(struct ImagingCodecStateInstance, ysize) == 28,
               "ImagingCodecStateInstance.ysize at 28");
_Static_assert(offsetof(struct ImagingCodecStateInstance, xoff) == 32,
               "ImagingCodecStateInstance.xoff at 32");
_Static_assert(offsetof(struct ImagingCodecStateInstance, yoff) == 36,
               "ImagingCodecStateInstance.yoff at 36");
_Static_assert(offsetof(struct ImagingCodecStateInstance, shuffle) == 40,
               "ImagingCodecStateInstance.shuffle at 40");
_Static_assert(offsetof(struct ImagingCodecStateInstance, bits) == 48,
               "ImagingCodecStateInstance.bits at 48");
_Static_assert(offsetof(struct ImagingCodecStateInstance, bytes) == 52,
               "ImagingCodecStateInstance.bytes at 52");
_Static_assert(offsetof(struct ImagingCodecStateInstance, buffer) == 56,
               "ImagingCodecStateInstance.buffer at 56");
_Static_assert(offsetof(struct ImagingCodecStateInstance, context) == 64,
               "ImagingCodecStateInstance.context at 64");
_Static_assert(offsetof(struct ImagingCodecStateInstance, fd) == 72,
               "ImagingCodecStateInstance.fd at 72");

int main(void) {
  printf("type\tImagingCodecStateInstance.size\t%zu\n",
         sizeof(struct ImagingCodecStateInstance));
  printf("type\tImagingCodecStateInstance.align\t%zu\n",
         (size_t)_Alignof(struct ImagingCodecStateInstance));
  printf("field\tImagingCodecStateInstance.count\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, count));
  printf("field\tImagingCodecStateInstance.state\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, state));
  printf("field\tImagingCodecStateInstance.errcode\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, errcode));
  printf("field\tImagingCodecStateInstance.y\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, y));
  printf("field\tImagingCodecStateInstance.xsize\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, xsize));
  printf("field\tImagingCodecStateInstance.ysize\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, ysize));
  printf("field\tImagingCodecStateInstance.xoff\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, xoff));
  printf("field\tImagingCodecStateInstance.yoff\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, yoff));
  printf("field\tImagingCodecStateInstance.shuffle\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, shuffle));
  printf("field\tImagingCodecStateInstance.bits\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, bits));
  printf("field\tImagingCodecStateInstance.bytes\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, bytes));
  printf("field\tImagingCodecStateInstance.buffer\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, buffer));
  printf("field\tImagingCodecStateInstance.context\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, context));
  printf("field\tImagingCodecStateInstance.fd\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, fd));
  return 0;
}
