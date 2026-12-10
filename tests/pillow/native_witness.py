#!/usr/bin/env python3
"""Report what a built Pillow does with a JPEG witness.

The harness is run against a Pillow source tree whose ``_imaging`` extension
has been built against the pinned, sanitizer-instrumented libjpeg-turbo. It
opens the witness, reports the decoded size, asks the JPEG decoder for a
draft tile of the requested edge (the same ``thumbnail((256, 256))`` request
Pillow's default makes, so a 1200x1100 image is drafted 1/2 to 600x550), and
then acts on the draft tile according to the mode:

``overflow``
    Load the draft tile. A successful return prints ``unexpected-return`` and
    exits 1; the expected outcome is the process dying on the sanitizer
    report.

``reject``
    Load the draft tile. An ``OSError`` from the decoder's geometry guard
    prints ``guard-rejected`` and exits 0; a successful return prints
    ``unexpected-return`` and exits 1.

``decode``
    Load the draft tile and print its size, mode and byte count, then exit 0.

Every line is flushed as it is written, so a line printed before an abort is
still visible in the harness's captured output.

Exit status: 0 when the mode's expected outcome was observed, 1 otherwise,
2 for a usage or setup error.
"""

from __future__ import annotations

import argparse
import sys


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="native_witness.py",
        description="Open a JPEG witness through a built Pillow and report what the decoder does.",
    )
    parser.add_argument(
        "--witness",
        required=True,
        metavar="PATH",
        help="JPEG file to open",
    )
    parser.add_argument(
        "--mode",
        required=True,
        choices=("overflow", "reject", "decode"),
        help="expected outcome to drive and report",
    )
    parser.add_argument(
        "--size",
        type=int,
        default=512,
        metavar="N",
        help="draft edge requested from the decoder (default: 512)",
    )
    args = parser.parse_args(argv)
    if args.size <= 0:
        parser.error("--size must be a positive integer")
    return args


def emit(line: str) -> None:
    print(line, flush=True)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)

    try:
        import PIL
        from PIL import Image, features
    except ImportError as exc:
        print(f"native_witness: cannot import Pillow: {exc}", file=sys.stderr)
        return 2

    jpg = bool(features.check("jpg"))
    jpeglib = features.version("jpg") or "unknown"
    libjpeg_turbo = getattr(getattr(Image, "core", None), "libjpeg_turbo_version", None)
    if libjpeg_turbo is None:
        libjpeg_turbo = features.version("libjpeg_turbo")
    libjpeg_turbo = libjpeg_turbo or "unknown"
    emit(
        f"sof3_witness: pillow {PIL.__version__} jpeglib {jpeglib} "
        f"libjpeg-turbo {libjpeg_turbo} jpg {jpg}"
    )
    if not jpg:
        print("native_witness: Pillow was built without JPEG support", file=sys.stderr)
        return 2

    # The first handle reports the stored geometry; the second one is drafted
    # and then decoded, so the draft request cannot be confused with the size
    # the file declares.
    with Image.open(args.witness) as probe:
        emit(f"size {probe.width}x{probe.height}")

    image = Image.open(args.witness)
    image.draft(None, (args.size, args.size))
    emit(f"draft {image.width}x{image.height}")

    if args.mode == "decode":
        image.load()
        data = image.tobytes()
        emit(f"decoded {image.width}x{image.height} {image.mode} {len(data)}")
        return 0

    if args.mode == "reject":
        try:
            image.load()
        except OSError as exc:
            emit(f"guard-rejected OSError {exc}")
            return 0
        emit("unexpected-return")
        return 1

    image.load()
    emit("unexpected-return")
    return 1


if __name__ == "__main__":
    sys.exit(main())
