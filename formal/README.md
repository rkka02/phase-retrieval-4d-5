# PhaseRetrieval Lean formalization

This directory contains a **conditional formalization** of the phase-retrieval
classification in Lean 4.  All elementary, polynomial, combinatorial,
analytic-extraction, algebro-geometric completion, and assembly arguments
are kernel-checked.  The remaining inputs are exactly the **two classical
literature packages** listed in [`AXIOMS.md`](AXIOMS.md)
(`ax_odd_catalan_real_section`, `ax_parity_kernel`).  **No project-internal
statement is assumed** (v2.0, Campaigns A and B complete):

- the paper's key new theorem (Theorem 4.3, `thm:evenescape`) is
  machine-checked **end to end with zero custom axioms, in its full
  uniform small-rotation form** (`even_escape_eventually`: one threshold
  `ε > 0` valid for every rotation `0 < |c| < ε`) — analytic extraction
  (`escape_extraction`, ExtractionLimit.lean) plus algebraic core
  (`escape_algebraic`, EvenEscape.lean), with the separator consequence
  used by the assembly split off as `even_escape_separator`;
- the strong completion of separators (paper Lemma 3.4,
  `lem:strongcompletion`, in the registered weaker form — see
  [`DEVIATIONS.md`](DEVIATIONS.md)) is likewise a **zero-custom-axiom theorem**
  (`strong_completion`, StrongCompletion.lean), proved by a constructive
  route: base-point freeness on a non-resonant line (paper Appendix A,
  `lem:linebpf`), Plücker decomposability, a Macaulay slice elimination
  over the pencil parameter, and compactness persistence of the separator
  property.

Kernel-measured inventory (2026-08-03): `classification` (stated for
`d ≥ 4`; the classical low dimensions `d = 2, 3` are not restated) depends
on `ax_parity_kernel` only; `separator_existence` on
`ax_odd_catalan_real_section` only; `even_escape_eventually`,
`even_escape_separator`, `propagation`, `escape_extraction`,
`strong_completion` on no custom axioms at all.

The geometric and K-theoretic construction of the spinor obstruction (paper
§7.1–7.3) is **not formalized** in this package — of the spinor argument,
only the coefficient arithmetic (Proposition `prop:integrality`, for all
`s`, axiom-free) is, in `SpinorArithmetic.lean`.

The toolchain is pinned to Lean `v4.32.2` and mathlib `v4.32.2` by
`lean-toolchain` and `lakefile.toml`.

## Reproduce the build and trust audit

From this directory, run:

```bash
lake build
bash audit.sh
```

`audit.sh` (strict form, adopted from 008/review4) rebuilds the library,
rejects `sorry`/`admit`/`native_decide`/`unsafe`/`extern`/`opaque`/
`constant`, checks that the declared custom-axiom set is exactly the
two-entry whitelist (`ax_odd_catalan_real_section`, `ax_parity_kernel`),
and — for each of the 35 audited theorems — checks its `#print axioms`
output against the *expected* dependency set, failing on any mismatch.
Logs are saved to `audit-logs/`.

The most important outputs are:

- `PhaseRetrieval.classification` (paper Theorem 1.2, for `d ≥ 4`):
  conditional on `ax_parity_kernel` only;
- `PhaseRetrieval.separator_existence` (paper Theorem 5.3): conditional on
  `ax_odd_catalan_real_section` only;
- **no custom axioms at all** for the entire even-dimensional pipeline and
  the spinor/parity arithmetic:
  `PhaseRetrieval.even_escape_eventually` (the paper's key new theorem in
  its uniform form — Theorem 4.3, `thm:evenescape`) with its consequence
  `PhaseRetrieval.even_escape_separator`,
  `PhaseRetrieval.escape_extraction` (its analytic half, Steps 0–3 with
  Lemmas 4.1–4.2),
  `PhaseRetrieval.escape_algebraic` (its algebraic half, Steps 4–5),
  `PhaseRetrieval.strong_completion` (Lemma 3.4, registered weaker form),
  `PhaseRetrieval.line_bpf` (Lemma A.1),
  `PhaseRetrieval.plucker_decompose`,
  `PhaseRetrieval.propagation` (Corollary 5.2),
  `PhaseRetrieval.catalan_two_adic_valuation`,
  `PhaseRetrieval.detDegree_two_adic_valuation` (Lemma 6.2),
  `PhaseRetrieval.thetaTop_integral_iff_not_pow_two`,
  `PhaseRetrieval.thetaCoeff_truncated_integral_iff_not_pow_two`
  (Proposition 7.2, all `s`), and
  `PhaseRetrieval.thetaKClass_not_integral` (the Theorem 7.3 lattice
  endpoint in the concrete quotient-ring model `ℚ[μ]/(μ^(d−1))`:
  `Θ_d` admits no integer-polynomial representative).

T10/Wang--Xu is intentionally not axiomatized in this package: adding it
would enlarge the reviewed trust boundary.

Historical development documents referenced by source headers and the
campaign contract (`blueprint/`, `CONVENTION.md`, `LEAN_HANDOFF.md`) are
preserved in the author's development archive; a frozen registry
snapshot ships with the artifact bundle under `../exports/`.

See [`DEVIATIONS.md`](DEVIATIONS.md) for deliberate statement-level
specializations (including the v2.0 discharge of both former
project-internal axioms, `ax_escape_extraction` and
`ax_strong_completion`, as theorems with verbatim-identical statements)
and [`AXIOMS.md`](AXIOMS.md) for the mathematical meaning, honesty tier,
and source of each of the two remaining assumptions.
