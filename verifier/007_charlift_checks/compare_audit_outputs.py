#!/usr/bin/env python3
"""Cross-check the two independently generated exact-audit records.

This script does not redo the mathematics.  It verifies that the SymPy/Fraction primary
path and the standard-library-only path agree on every shared invariant.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def require_equal(label: str, left: Any, right: Any) -> None:
    if left != right:
        raise AssertionError(f"{label}: primary={left!r}, independent={right!r}")


def main() -> None:
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--primary", type=Path, default=root / "verification_output.json")
    ap.add_argument("--independent", type=Path, default=root / "independent_audit_output.json")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()

    primary = json.loads(args.primary.read_text(encoding="utf-8"))
    independent = json.loads(args.independent.read_text(encoding="utf-8"))
    require_equal("primary status", primary["status"], "ALL_EXACT_CHECKS_PASSED")
    require_equal("independent status", independent["status"], "INDEPENDENT_STDLIB_AUDIT_PASSED")

    p_examples = {x["name"]: x for x in primary["examples"]}
    i_examples = {x["name"]: x for x in independent["examples"]}
    require_equal("example names", sorted(p_examples), sorted(i_examples))

    compared: dict[str, list[str]] = {}
    for name in sorted(p_examples):
        p = p_examples[name]
        i = i_examples[name]
        pairs = {
            "base_forcing_rank": (p["base_forcing_rank"], i["base_forcing_rank"]),
            "interpolation_rank": (p["matrix_rank_fraction"], i["interpolation_rank"]),
            "kernel_dimension": (p["kernel_dimension"], i["kernel_dimension"]),
            "C_coefficients": (p["C_coefficients_ascending"], i["C_coefficients_ascending"]),
            "E_coefficients": (p["E_coefficients_ascending"], i["E_coefficients_ascending"]),
            "squarefree": (p["E_squarefree"], i["squarefree"]),
            "real_root_count": (p["n_real_roots_exact"], i["real_root_count_sturm"]),
            "conjugate_pairs": (p["n_conjugate_pairs"], i["conjugate_pairs"]),
            "mu": (p["mu"], i["mu"]),
            "character": (p["chi_subset"], i["chi_frobenius"]),
            "gr24_discriminant": (p["gr24_fibre_discriminant"], i["gr24_discriminant"]),
            "gr24_regular": (p["gr24_complex_regular_value"], i["gr24_complex_regular_value"]),
            "real_fibre_count": (p["gr24_real_fibre_count"], i["real_fibre_count"]),
        }
        for field, (left, right) in pairs.items():
            require_equal(f"{name}.{field}", left, right)
        compared[name] = sorted(pairs)

    for field in ("instances_checked", "basis_invariance_checks", "e_min", "e_max"):
        require_equal(
            f"combined_first_jet_identity.{field}",
            primary["combined_first_jet_identity"][field],
            independent["combined_first_jet_identity"][field],
        )

    require_equal(
        "d11 chi(2,1^6)",
        primary["d11_label_correction"]["previous_candidate_chi"],
        independent["d11_characters"]["chi_(4,4)(2,1^6)"],
    )
    require_equal(
        "d11 chi(1^8)",
        primary["d11_label_correction"]["natural_matching-pair_chi"],
        independent["d11_characters"]["chi_(4,4)(1^8)"],
    )
    p_d13 = [row["chi"] for row in primary["binary_character_tables_n4_n5"]["5"]]
    require_equal(
        "d13 binary table",
        p_d13,
        independent["d13_lower_binary_characters_q_pairs_0_to_5"],
    )

    report = {
        "status": "CROSS_AUDIT_CONSISTENCY_PASSED",
        "python": sys.version.split()[0],
        "script_sha256": sha256(Path(__file__).resolve()),
        "primary_sha256": sha256(args.primary),
        "independent_sha256": sha256(args.independent),
        "examples_compared": compared,
        "shared_first_jet_fields": ["e_min", "e_max", "instances_checked", "basis_invariance_checks"],
        "shared_character_tables": ["d11", "d13"],
    }
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    print("CHARACTER_ZERO_LIFTING_CROSS_AUDIT_CONSISTENCY_PASSED")
    if args.out:
        args.out.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
