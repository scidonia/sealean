/*
** Layout probe for the pinned Pillow JPEG decoder and libjpeg-turbo
** decompression profile.
**
** The translation unit takes the projection's own preamble: Pillow's
** Imaging.h, the same #undef block JpegDecode.c uses before Jpeg.h, then the
** projected jpeg_state.h. It asserts the recorded sizes, alignments, field
** offsets, macros and enum values at compile time and prints them as one
** tab-separated row each. Building against a different layout fails the
** build instead of printing a different number, and the checker compares the
** printed rows with its embedded table.
*/

#include <stdio.h>
#include <stddef.h>

#include <Python.h>

#include "Imaging.h"

#undef HAVE_PROTOTYPES
#undef HAVE_STDLIB_H
#undef HAVE_STDDEF_H
#undef UINT8
#undef UINT16
#undef UINT32
#undef INT16
#undef INT32

#include "jpeg_state.h"

/* The internal view is the library's own translation-unit view; jmorecfg.h
 * defines D_LOSSLESS_SUPPORTED only under JPEG_INTERNAL_OPTIONS. */
#ifdef JPEG_INTERNAL_OPTIONS
#ifndef D_LOSSLESS_SUPPORTED
#error "JPEG_INTERNAL_OPTIONS did not define D_LOSSLESS_SUPPORTED"
#endif
#endif

#define PROBE_STRINGIFY_(x) #x
#define PROBE_STRINGIFY(x) PROBE_STRINGIFY_(x)

/* LIBJPEG_TURBO_VERSION is a preprocessor number (3.1.4), so it can be
 * stringified but not evaluated. */
static const char libjpeg_turbo_version[] =
    PROBE_STRINGIFY(LIBJPEG_TURBO_VERSION);

_Static_assert(sizeof(JDIMENSION) == 4, "JDIMENSION is 4 bytes");
_Static_assert(sizeof(boolean) == 4, "boolean is 4 bytes");
_Static_assert(sizeof(JSAMPLE) == 1, "JSAMPLE is 1 byte");

_Static_assert(sizeof(JPEGSTATE) == 1080, "sizeof(JPEGSTATE) is 1080");
_Static_assert(_Alignof(JPEGSTATE) == 8, "alignof(JPEGSTATE) is 8");
_Static_assert(offsetof(JPEGSTATE, jpegmode) == 0, "JPEGSTATE.jpegmode at 0");
_Static_assert(offsetof(JPEGSTATE, rawmode) == 4, "JPEGSTATE.rawmode at 4");
_Static_assert(offsetof(JPEGSTATE, draft) == 8, "JPEGSTATE.draft at 8");
_Static_assert(offsetof(JPEGSTATE, scale) == 12, "JPEGSTATE.scale at 12");
_Static_assert(offsetof(JPEGSTATE, cinfo) == 16, "JPEGSTATE.cinfo at 16");
_Static_assert(offsetof(JPEGSTATE, error) == 648, "JPEGSTATE.error at 648");
_Static_assert(offsetof(JPEGSTATE, source) == 1016, "JPEGSTATE.source at 1016");

_Static_assert(sizeof(struct ImagingCodecStateInstance) == 88,
               "sizeof(struct ImagingCodecStateInstance) is 88");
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
_Static_assert(offsetof(struct ImagingCodecStateInstance, planes) == 56,
               "ImagingCodecStateInstance.planes at 56");
_Static_assert(offsetof(struct ImagingCodecStateInstance, buffer) == 64,
               "ImagingCodecStateInstance.buffer at 64");
_Static_assert(offsetof(struct ImagingCodecStateInstance, context) == 72,
               "ImagingCodecStateInstance.context at 72");

_Static_assert(sizeof(struct jpeg_decompress_struct) == 632,
               "sizeof(struct jpeg_decompress_struct) is 632");
_Static_assert(_Alignof(struct jpeg_decompress_struct) == 8,
               "alignof(struct jpeg_decompress_struct) is 8");

_Static_assert(JPEG_LIB_VERSION == 62, "JPEG_LIB_VERSION is 62");
_Static_assert(sizeof libjpeg_turbo_version == sizeof("3.1.4"),
               "LIBJPEG_TURBO_VERSION is \"3.1.4\"");
_Static_assert(LIBJPEG_TURBO_VERSION_NUMBER == 3001004,
               "LIBJPEG_TURBO_VERSION_NUMBER is 3001004");

_Static_assert(JCS_GRAYSCALE == 1, "JCS_GRAYSCALE is 1");
_Static_assert(JCS_RGB == 2, "JCS_RGB is 2");
_Static_assert(JCS_YCbCr == 3, "JCS_YCbCr is 3");
_Static_assert(JCS_CMYK == 4, "JCS_CMYK is 4");
_Static_assert(JCS_YCCK == 5, "JCS_YCCK is 5");

_Static_assert(offsetof(struct jpeg_decompress_struct, image_width) == 48,
               "jpeg_decompress_struct.image_width at 48");
_Static_assert(offsetof(struct jpeg_decompress_struct, image_height) == 52,
               "jpeg_decompress_struct.image_height at 52");
_Static_assert(offsetof(struct jpeg_decompress_struct, num_components) == 56,
               "jpeg_decompress_struct.num_components at 56");
_Static_assert(offsetof(struct jpeg_decompress_struct, jpeg_color_space) == 60,
               "jpeg_decompress_struct.jpeg_color_space at 60");
_Static_assert(offsetof(struct jpeg_decompress_struct, out_color_space) == 64,
               "jpeg_decompress_struct.out_color_space at 64");
_Static_assert(offsetof(struct jpeg_decompress_struct, scale_num) == 68,
               "jpeg_decompress_struct.scale_num at 68");
_Static_assert(offsetof(struct jpeg_decompress_struct, scale_denom) == 72,
               "jpeg_decompress_struct.scale_denom at 72");
_Static_assert(offsetof(struct jpeg_decompress_struct, output_width) == 136,
               "jpeg_decompress_struct.output_width at 136");
_Static_assert(offsetof(struct jpeg_decompress_struct, output_height) == 140,
               "jpeg_decompress_struct.output_height at 140");
_Static_assert(offsetof(struct jpeg_decompress_struct, out_color_components) == 144,
               "jpeg_decompress_struct.out_color_components at 144");
_Static_assert(offsetof(struct jpeg_decompress_struct, output_components) == 148,
               "jpeg_decompress_struct.output_components at 148");
_Static_assert(offsetof(struct jpeg_decompress_struct, rec_outbuf_height) == 152,
               "jpeg_decompress_struct.rec_outbuf_height at 152");
_Static_assert(offsetof(struct jpeg_decompress_struct, output_scanline) == 168,
               "jpeg_decompress_struct.output_scanline at 168");
_Static_assert(offsetof(struct jpeg_decompress_struct, data_precision) == 296,
               "jpeg_decompress_struct.data_precision at 296");

int main(void) {
  printf("size\tJDIMENSION\t%zu\n", sizeof(JDIMENSION));
  printf("size\tboolean\t%zu\n", sizeof(boolean));
  printf("size\tJSAMPLE\t%zu\n", sizeof(JSAMPLE));

  printf("type\tJPEGSTATE.size\t%zu\n", sizeof(JPEGSTATE));
  printf("type\tJPEGSTATE.align\t%zu\n", (size_t)_Alignof(JPEGSTATE));
  printf("field\tJPEGSTATE.jpegmode\t%zu\n", offsetof(JPEGSTATE, jpegmode));
  printf("field\tJPEGSTATE.rawmode\t%zu\n", offsetof(JPEGSTATE, rawmode));
  printf("field\tJPEGSTATE.draft\t%zu\n", offsetof(JPEGSTATE, draft));
  printf("field\tJPEGSTATE.scale\t%zu\n", offsetof(JPEGSTATE, scale));
  printf("field\tJPEGSTATE.cinfo\t%zu\n", offsetof(JPEGSTATE, cinfo));
  printf("field\tJPEGSTATE.error\t%zu\n", offsetof(JPEGSTATE, error));
  printf("field\tJPEGSTATE.source\t%zu\n", offsetof(JPEGSTATE, source));

  printf("type\tImagingCodecStateInstance.size\t%zu\n",
         sizeof(struct ImagingCodecStateInstance));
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
  printf("field\tImagingCodecStateInstance.planes\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, planes));
  printf("field\tImagingCodecStateInstance.buffer\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, buffer));
  printf("field\tImagingCodecStateInstance.context\t%zu\n",
         offsetof(struct ImagingCodecStateInstance, context));

  printf("type\tjpeg_decompress_struct.size\t%zu\n",
         sizeof(struct jpeg_decompress_struct));
  printf("type\tjpeg_decompress_struct.align\t%zu\n",
         (size_t)_Alignof(struct jpeg_decompress_struct));

  printf("macro\tJPEG_LIB_VERSION\t%d\n", JPEG_LIB_VERSION);
  printf("macro\tLIBJPEG_TURBO_VERSION\t%s\n", libjpeg_turbo_version);
  printf("macro\tLIBJPEG_TURBO_VERSION_NUMBER\t%d\n",
         LIBJPEG_TURBO_VERSION_NUMBER);

  printf("enum\tJCS_GRAYSCALE\t%d\n", (int)JCS_GRAYSCALE);
  printf("enum\tJCS_RGB\t%d\n", (int)JCS_RGB);
  printf("enum\tJCS_YCbCr\t%d\n", (int)JCS_YCbCr);
  printf("enum\tJCS_CMYK\t%d\n", (int)JCS_CMYK);
  printf("enum\tJCS_YCCK\t%d\n", (int)JCS_YCCK);

  printf("field\tjpeg_decompress_struct.image_width\t%zu\n",
         offsetof(struct jpeg_decompress_struct, image_width));
  printf("field\tjpeg_decompress_struct.image_height\t%zu\n",
         offsetof(struct jpeg_decompress_struct, image_height));
  printf("field\tjpeg_decompress_struct.num_components\t%zu\n",
         offsetof(struct jpeg_decompress_struct, num_components));
  printf("field\tjpeg_decompress_struct.jpeg_color_space\t%zu\n",
         offsetof(struct jpeg_decompress_struct, jpeg_color_space));
  printf("field\tjpeg_decompress_struct.out_color_space\t%zu\n",
         offsetof(struct jpeg_decompress_struct, out_color_space));
  printf("field\tjpeg_decompress_struct.scale_num\t%zu\n",
         offsetof(struct jpeg_decompress_struct, scale_num));
  printf("field\tjpeg_decompress_struct.scale_denom\t%zu\n",
         offsetof(struct jpeg_decompress_struct, scale_denom));
  printf("field\tjpeg_decompress_struct.output_width\t%zu\n",
         offsetof(struct jpeg_decompress_struct, output_width));
  printf("field\tjpeg_decompress_struct.output_height\t%zu\n",
         offsetof(struct jpeg_decompress_struct, output_height));
  printf("field\tjpeg_decompress_struct.out_color_components\t%zu\n",
         offsetof(struct jpeg_decompress_struct, out_color_components));
  printf("field\tjpeg_decompress_struct.output_components\t%zu\n",
         offsetof(struct jpeg_decompress_struct, output_components));
  printf("field\tjpeg_decompress_struct.rec_outbuf_height\t%zu\n",
         offsetof(struct jpeg_decompress_struct, rec_outbuf_height));
  printf("field\tjpeg_decompress_struct.output_scanline\t%zu\n",
         offsetof(struct jpeg_decompress_struct, output_scanline));
  printf("field\tjpeg_decompress_struct.data_precision\t%zu\n",
         offsetof(struct jpeg_decompress_struct, data_precision));

  return 0;
}
