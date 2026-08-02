#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from phaseverify.frameio import load_exact_frame
from phaseverify.numeric import run_numerical_screen


def load_frame(path: Path, npz_key: str | None, input_layout: str):
    if path.suffix.lower() == ".npy":
        array = np.load(path)
        name = path.stem
    elif path.suffix.lower() == ".npz":
        data = np.load(path)
        if npz_key is None:
            if len(data.files) != 1:
                raise ValueError(f"NPZ has keys {data.files}; pass --npz-key")
            npz_key = data.files[0]
        array = data[npz_key]
        name = path.stem
    else:
        exact = load_exact_frame(path)
        return exact.name, exact.as_numpy()

    array = np.asarray(array, dtype=np.complex128)
    if array.ndim != 2:
        raise ValueError("NumPy frame must be a two-dimensional matrix")
    if input_layout == "rows":
        array = array.T
    return name, array


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Numerically attack a complex phase-retrieval frame A in d-by-m column layout. "
            "Near-zero finds a counterexample candidate; positive minima never prove injectivity."
        )
    )
    parser.add_argument("frame", type=Path, help="exact JSON, .npy, or .npz")
    parser.add_argument("--npz-key")
    parser.add_argument(
        "--input-layout",
        choices=["columns", "rows"],
        default="columns",
        help="NumPy only: default is project convention A.shape=(d,m)",
    )
    parser.add_argument(
        "--drop-last",
        type=int,
        default=0,
        help="drop this many final measurement columns (useful as a negative control)",
    )
    parser.add_argument("--attack", choices=["both", "kernel", "rank2"], default="both")
    parser.add_argument("--restarts", type=int, default=256)
    parser.add_argument("--steps", type=int, default=1500)
    parser.add_argument("--lr", type=float, default=0.03)
    parser.add_argument("--batch-size", type=int, default=64)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--device", default="cpu")
    parser.add_argument(
        "--collision-tolerance",
        type=float,
        default=1e-8,
        help="scale-aware numerical flag threshold after unit column normalization",
    )
    parser.add_argument(
        "--no-column-normalization",
        action="store_true",
        help="do not unit-normalize measurement columns for the numerical attacks",
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    frame_name, frame = load_frame(args.frame, args.npz_key, args.input_layout)
    frame = np.asarray(frame, dtype=np.complex128)
    if args.drop_last:
        if args.drop_last >= frame.shape[1]:
            raise ValueError("--drop-last removes every measurement column")
        frame = frame[:, :-args.drop_last]

    result = run_numerical_screen(
        frame,
        restarts=args.restarts,
        steps=args.steps,
        learning_rate=args.lr,
        batch_size=args.batch_size,
        seed=args.seed,
        device=args.device,
        attack=args.attack,
        normalize_measurement_columns=not args.no_column_normalization,
        collision_tolerance=args.collision_tolerance,
    )
    payload = result.to_dict()
    payload["frame_name"] = frame_name
    payload["drop_last"] = args.drop_last
    text = json.dumps(payload, indent=2)
    print(text)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
