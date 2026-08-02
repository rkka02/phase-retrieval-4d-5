#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from phaseverify.exactgen import generate_all
from phaseverify.frameio import load_exact_frame


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate complete exact real-root verification systems for a phase-retrieval frame."
    )
    parser.add_argument("frame", type=Path, help="exact frame JSON")
    parser.add_argument("outdir", type=Path, help="output directory")
    parser.add_argument(
        "--coordinates", choices=["auto", "ambient", "kernel"], default="auto",
        help="coordinate formulation; auto uses kernel for d<=4 and ambient for d>=5",
    )
    parser.add_argument(
        "--include-global",
        action="store_true",
        help="also generate the heavy all-3x3-minors + sphere fallback system",
    )
    args = parser.parse_args()

    frame = load_exact_frame(args.frame)
    summary = generate_all(
        frame, args.outdir, include_global=args.include_global, coordinates=args.coordinates
    )
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
