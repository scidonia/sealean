/*
 * Read a JPEG header through the pinned libjpeg-turbo and report the geometry
 * the decoder would produce for a requested scale. No scanline is read, so the
 * probe measures what libjpeg's header and start_decompress agree on without
 * exercising the row buffer Pillow allocates.
 *
 * usage: jpeg_geometry PATH SCALE_DENOM
 *
 * The denominator is the draft scale Pillow requests (1/2 for the 1200x1100
 * witnesses against a 512-pixel draft edge).
 *
 * Exit status: 0 on success, 2 for a usage or libjpeg error.
 */

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <jpeglib.h>

struct geometry_error {
    struct jpeg_error_mgr pub;
    jmp_buf jump;
};

static void
geometry_error_exit(j_common_ptr cinfo) {
    struct geometry_error *err = (struct geometry_error *)cinfo->err;
    char message[JMSG_LENGTH_MAX];

    (*cinfo->err->format_message)(cinfo, message);
    fprintf(stderr, "jpeg_geometry: %s\n", message);
    longjmp(err->jump, 1);
}

int
main(int argc, char **argv) {
    const char *name;
    char *end = NULL;
    long denom;
    FILE *in;
    struct jpeg_decompress_struct cinfo;
    struct geometry_error jerr;

    if (argc != 3) {
        fprintf(stderr, "usage: jpeg_geometry PATH SCALE_DENOM\n");
        return 2;
    }

    denom = strtol(argv[2], &end, 10);
    if (argv[2][0] == '\0' || *end != '\0' || denom < 1 || denom > 8) {
        fprintf(stderr, "jpeg_geometry: scale denominator must be 1..8, got %s\n",
            argv[2]);
        return 2;
    }

    in = fopen(argv[1], "rb");
    if (in == NULL) {
        fprintf(stderr, "jpeg_geometry: cannot open %s\n", argv[1]);
        return 2;
    }

    name = strrchr(argv[1], '/');
    name = (name == NULL) ? argv[1] : name + 1;

    memset(&cinfo, 0, sizeof cinfo);
    cinfo.err = jpeg_std_error(&jerr.pub);
    jerr.pub.error_exit = geometry_error_exit;

    if (setjmp(jerr.jump) != 0) {
        jpeg_destroy_decompress(&cinfo);
        fclose(in);
        return 2;
    }

    jpeg_create_decompress(&cinfo);
    jpeg_stdio_src(&cinfo, in);
    if (jpeg_read_header(&cinfo, TRUE) != JPEG_HEADER_OK) {
        fprintf(stderr, "jpeg_geometry: %s: no JPEG header\n", name);
        jpeg_destroy_decompress(&cinfo);
        fclose(in);
        return 2;
    }

    cinfo.scale_num = 1;
    cinfo.scale_denom = (unsigned int)denom;
    if (!jpeg_start_decompress(&cinfo)) {
        fprintf(stderr, "jpeg_geometry: %s: jpeg_start_decompress failed\n", name);
        jpeg_destroy_decompress(&cinfo);
        fclose(in);
        return 2;
    }

    printf("jpeg_geometry: %s image %ux%u request 1/%ld output %ux%u components %d\n",
        name, cinfo.image_width, cinfo.image_height, denom, cinfo.output_width,
        cinfo.output_height, cinfo.output_components);

    jpeg_destroy_decompress(&cinfo);
    fclose(in);
    return 0;
}
