# Complex phase retrieval with 4d−5 measurements — a complete classification

[![Formal Lean CI](https://github.com/rkka02/phase-retrieval-4d-5/actions/workflows/formal-lean.yml/badge.svg)](https://github.com/rkka02/phase-retrieval-4d-5/actions/workflows/formal-lean.yml)

This repository accompanies the paper

> **Complex phase retrieval with 4d−5 measurements: a complete
> classification of dimensions** — [`paper/main.pdf`](paper/main.pdf)

**Main result.** For every d ≥ 2, a phase-retrieving family of 4d−5
vectors in ℂ^d exists **if and only if d−1 is not a power of two**.
Combined with a spinor (K-theoretic) obstruction, the minimal measurement
number is determined exactly for an infinite family: for d = 2^s + 2
(s ≥ 1), m_ℂ(d) = 4d−5 — generalizing the m_ℂ(4) = 11 of Zhang–Xu
and Huang to d = 4, 6, 10, 18, 34, …

## What is machine-verified (exact scope)

The Lean 4 package in [`formal/`](formal/) (toolchain and mathlib pinned
to v4.32.2) kernel-checks the classification pipeline end to end.

**Custom axioms: exactly two**, both published classical inputs declared
with their full hypotheses so the machine discharges every application
condition — the odd-degree real-section principle with the Plücker degree
of Gr(2, n+1) (`ax_odd_catalan_real_section`), and the rank-two Hermitian
kernel criterion with the determinantal degree formula
(`ax_parity_kernel`). See [`formal/AXIOMS.md`](formal/AXIOMS.md).
**No statement original to the paper is assumed.**

Kernel-measured inventory (2026-08-03):

| Lean theorem | Paper statement | Custom axioms used |
|---|---|---|
| `classification` (stated for d ≥ 4) | Theorem 1.2 | `ax_parity_kernel` only |
| `separator_existence` | Theorem 5.3 | `ax_odd_catalan_real_section` only |
| `even_escape_eventually` — the key new theorem, in its full uniform small-rotation form (one ε > 0 valid for every 0 < \|c\| < ε), with its consequence `even_escape_separator` | Theorem 4.3 | **none** |
| `escape_extraction`, `escape_algebraic` (its two halves) | Theorem 4.3, Steps 0–3 / 4–5 | **none** |
| `strong_completion`, `line_bpf`, `plucker_decompose` | Lemma 3.4, Lemma A.1 | **none** |
| `propagation` (doubling towers) | Corollary 5.2 | **none** |
| parity & spinor arithmetic (2-adic valuations, Θ_d integrality for all s, and `thetaKClass_not_integral` — no integer representative in the concrete K-ring model ℚ[μ]/(μ^(d−1))) | Lemma 6.2, Proposition 7.2, Theorem 7.3 endpoint | **none** |

**Not formalized** (scoped precisely in the paper, §1.5 and Remark 7.4):
the geometric and K-theoretic construction of the spinor obstruction
(§7.1–7.3) — of the spinor argument only the coefficient arithmetic and
the quotient-ring lattice endpoint are machine-checked; the Wronski
geometry of §8; the computational certificate pipeline of the appendices;
and the classical low dimensions d = 2, 3 of Theorem 1.2 (their
nonexistence is classical — the Lean statement covers d ≥ 4).

Reproduce the audit (about 10 minutes after the mathlib cache):

```bash
cd formal && lake build && bash audit.sh
```

`audit.sh` rejects `sorry`/`admit`/`native_decide` and friends, pins the
two-axiom whitelist, and diffs the `#print axioms` output of each of the
35 audited theorems against its expected dependency set. The latest PASS
logs are committed under `formal/audit-logs/`, and CI runs the same audit
on every push.

## Exact numerical certificates

Every concrete frame in the paper carries an exact certificate — rational
arithmetic only: Gröbner bases (msolve / Macaulay2), Sturm real-root
counts, and two independently written emitters per polynomial system.

- [`frames/`](frames/) — certified frame data (JSON)
- [`verifier/`](verifier/) — verification scripts and check records
- [`exports/complete_classification_bundle_2026-08-02/`](exports/complete_classification_bundle_2026-08-02/)
  — the frozen artifact bundle: results ledger, msolve inputs with
  SHA-256 hashes, solver outputs, chart-coverage manifests;
  `python3 selftest.py` inside it re-runs the top-level spot checks

## Repository layout

| Path | Contents |
|---|---|
| [`paper/`](paper/) | LaTeX source and compiled PDF |
| [`formal/`](formal/) | Lean 4 formalization — start at [`formal/README.md`](formal/README.md) |
| [`verifier/`](verifier/), [`frames/`](frames/), [`exports/`](exports/) | exact certificates and frozen bundles |

## Collaboration model

The mathematics in this repository was developed by AI systems (Anthropic
Claude and OpenAI GPT) working under the direction of the human author.
Every registered statement required an exact certificate and at least one
independent re-verification; a registry snapshot, provenance records, and
day-level research logs ship with the frozen bundle in
[`exports/`](exports/), and the complete development record is preserved
by the author. AI systems are not authors; the human author has reviewed
the results and takes full responsibility for correctness. See Appendix D
of the paper.

## License and citation

Code and formalization sources: MIT ([`LICENSE`](LICENSE)). Paper text
(`paper/`): CC BY 4.0. Cite via [`CITATION.cff`](CITATION.cff).
Frozen artifact archive:
[doi:10.5281/zenodo.21764848](https://doi.org/10.5281/zenodo.21764848).
