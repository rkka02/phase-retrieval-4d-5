#!/usr/bin/env python3
"""Independent standard-library audit for the character-zero lifting package.

This file deliberately does not import SymPy, NumPy, Sage, or the main verifier.
It redoes the fixed rational computations using only fractions.Fraction:

  * exact RREF ranks and one-dimensional interpolation kernels;
  * half-turn base-forcing ranks;
  * the combined normal/angle first-jet identity and GL_2 basis covariance;
  * exact Sturm real-root counts and squarefreeness for the d=7 targets;
  * the two-row character via the two-variable Frobenius coefficient formula;
  * the Gr(2,4) Plücker-fibre discriminant and regular-value test;
  * the inverse split-to-target construction;
  * matching-pair and root-budget regressions.

Usage:
    python3 audit_character_zero_lifting_stdlib.py
    python3 audit_character_zero_lifting_stdlib.py --out independent_audit.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


def F(value: object) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value)
    raise TypeError(value)


def fs(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def trim(p: list[Fraction]) -> list[Fraction]:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return trim([
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ])


def psub(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return trim([
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ])


def pscale(a: Sequence[Fraction], c: Fraction) -> list[Fraction]:
    return trim([c * v for v in a])


def pmul(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pder(a: Sequence[Fraction]) -> list[Fraction]:
    if len(a) <= 1:
        return [Fraction(0)]
    return trim([Fraction(i) * a[i] for i in range(1, len(a))])


def peval(a: Sequence[Fraction], x: Fraction) -> Fraction:
    out = Fraction(0)
    for v in reversed(a):
        out = out * x + v
    return out


def pdivmod(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = trim(list(a))
    b = trim(list(b))
    if b == [0]:
        raise ZeroDivisionError
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [0]:
        k = len(a) - len(b)
        c = a[-1] / b[-1]
        q[k] = c
        for j in range(len(b)):
            a[k + j] -= c * b[j]
        a = trim(a)
    return trim(q), trim(a)


def pgcd(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    a, b = trim(list(a)), trim(list(b))
    while b != [0]:
        _, r = pdivmod(a, b)
        a, b = b, r
    if a == [0]:
        return a
    return pscale(a, Fraction(1, 1) / a[-1])


def sturm_sequence(p: Sequence[Fraction]) -> list[list[Fraction]]:
    p0 = trim(list(p))
    p1 = pder(p0)
    seq = [p0, p1]
    while seq[-1] != [0]:
        _, r = pdivmod(seq[-2], seq[-1])
        if r == [0]:
            break
        seq.append(pscale(r, Fraction(-1)))
    return seq


def sign_at_infinity(p: Sequence[Fraction], positive: bool) -> int:
    p = trim(list(p))
    if p == [0]:
        return 0
    s = 1 if p[-1] > 0 else -1
    if not positive and (len(p) - 1) % 2:
        s = -s
    return s


def variations(signs: Iterable[int]) -> int:
    vals = [v for v in signs if v]
    return sum(vals[i] != vals[i - 1] for i in range(1, len(vals)))


def real_root_count_squarefree(p: Sequence[Fraction]) -> tuple[int, bool]:
    p = trim(list(p))
    squarefree = len(pgcd(p, pder(p))) == 1
    seq = sturm_sequence(p)
    vminus = variations(sign_at_infinity(q, False) for q in seq)
    vplus = variations(sign_at_infinity(q, True) for q in seq)
    return vminus - vplus, squarefree


def rref_rank_null(matrix: Sequence[Sequence[Fraction]]) -> tuple[int, list[Fraction] | None]:
    a = [list(row) for row in matrix]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if a[i][c]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        pv = a[r][c]
        a[r] = [x / pv for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c]:
                f = a[i][c]
                a[i] = [a[i][j] - f * a[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in pivots]
    if len(free) != 1:
        return r, None
    f = free[0]
    v = [Fraction(0)] * cols
    v[f] = Fraction(1)
    for i, pc in enumerate(pivots):
        v[pc] = -a[i][f]
    for row in matrix:
        assert sum(x * y for x, y in zip(row, v)) == 0
    return r, v


def interpolation_matrix(d: int, samples: Sequence[Fraction], slopes: Sequence[Fraction]) -> list[list[Fraction]]:
    cdeg, edeg = d - 2, d - 3
    out = []
    for s, rho in zip(samples, slopes):
        x = s * s
        out.append([x**k for k in range(cdeg + 1)] + [2 * rho * s * x**k for k in range(edeg + 1)])
    return out


def base_matrix(d: int, samples: Sequence[Fraction]) -> list[list[Fraction]]:
    return [[s * (s * s) ** k for k in range(d - 1)] for s in samples]


def normalize_kernel(d: int, v: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    cdeg, edeg = d - 2, d - 3
    lc = v[cdeg + 1 + edeg]
    if lc == 0:
        raise AssertionError("zero E leading coefficient")
    v = [x / lc for x in v]
    return v[: cdeg + 1], v[cdeg + 1 :]


def cheb_u_at_zero(n: int) -> Fraction:
    if n % 2:
        return Fraction(0)
    return Fraction((-1) ** (n // 2))


def cheb_u_derivative_at_zero(n: int) -> Fraction:
    if n % 2 == 0:
        return Fraction(0)
    j = (n - 1) // 2
    return Fraction(2 * (j + 1) * ((-1) ** j))


def qwronski_jet(
    u0: Sequence[Fraction], v0: Sequence[Fraction], u1: Sequence[Fraction], v1: Sequence[Fraction]
) -> tuple[list[Fraction], list[Fraction]]:
    """Return delta-jet at c=0 and c-jet at delta=0."""
    degree = 2 * len(u0) - 3
    normal = [Fraction(0)] * (degree + 1)
    angle = [Fraction(0)] * (degree + 1)
    for i in range(len(u0)):
        for j in range(i + 1, len(u0)):
            p0 = u0[i] * v0[j] - u0[j] * v0[i]
            p1 = u1[i] * v0[j] + u0[i] * v1[j] - u1[j] * v0[i] - u0[j] * v1[i]
            m = j - i - 1
            normal[i + j] += cheb_u_at_zero(m) * p1
            angle[i + j] += cheb_u_derivative_at_zero(m) * p0
    return trim(normal), trim(angle)


def lift_t_C_minus(C: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (2 * len(C))
    for k, c in enumerate(C):
        out[2 * k + 1] = c
    return trim(out)


def lift_2t2_E_minus(E: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (2 * len(E) + 1)
    for k, c in enumerate(E):
        out[2 * k + 2] = 2 * c * ((-1) ** k)
    return trim(out)


def first_jet_audit() -> dict[str, int]:
    checked = 0
    basis_checked = 0
    for e in range(3, 8):
        P = [Fraction((k + 1) * (e + 1) - 3) for k in range(e)]
        Q = [Fraction((k + 2) * (e + 2) + (-1) ** k) for k in range(e)]
        A = [Fraction((k + 1) ** 2 + e) for k in range(e - 1)]
        B = [Fraction(2 * k * k + 3 * k + e + 1) for k in range(e - 1)]
        size = 2 * e - 1
        u0 = [Fraction(0)] * size
        v0 = [Fraction(0)] * size
        u1 = [Fraction(0)] * size
        v1 = [Fraction(0)] * size
        for k in range(e):
            u0[2 * k], v0[2 * k] = P[k], Q[k]
        for k in range(e - 1):
            u1[2 * k + 1], v1[2 * k + 1] = A[k], B[k]
        normal, angle = qwronski_jet(u0, v0, u1, v1)

        Pm = [c * ((-1) ** k) for k, c in enumerate(P)]
        Qm = [c * ((-1) ** k) for k, c in enumerate(Q)]
        Am = [c * ((-1) ** k) for k, c in enumerate(A)]
        Bm = [c * ((-1) ** k) for k, c in enumerate(B)]
        C = psub(pmul(Pm, Bm), pmul(Am, Qm))
        wr = psub(pmul(P, pder(Q)), pmul(pder(P), Q))
        want_normal = lift_t_C_minus(C)
        # wr itself is in y. 2 t^2 wr(-t^2):
        want_angle = [Fraction(0)] * (2 * len(wr) + 1)
        for k, c in enumerate(wr):
            want_angle[2 * k + 2] = 2 * c * ((-1) ** k)
        if trim(normal) != trim(want_normal):
            raise AssertionError(("normal jet", e, normal, want_normal))
        if trim(angle) != trim(want_angle):
            raise AssertionError(("angle jet", e, angle, want_angle))

        # Independent GL_2 covariance check with g=[[2,1],[1,3]], det=5.
        Pt = padd([2 * x for x in P], Q)
        Qt = padd(P, [3 * x for x in Q])
        At = padd([2 * x for x in A], B)
        Bt = padd(A, [3 * x for x in B])
        Ptm = [c * ((-1) ** k) for k, c in enumerate(Pt)]
        Qtm = [c * ((-1) ** k) for k, c in enumerate(Qt)]
        Atm = [c * ((-1) ** k) for k, c in enumerate(At)]
        Btm = [c * ((-1) ** k) for k, c in enumerate(Bt)]
        Ct = psub(pmul(Ptm, Btm), pmul(Atm, Qtm))
        wrt = psub(pmul(Pt, pder(Qt)), pmul(pder(Pt), Qt))
        if trim(Ct) != trim([5 * x for x in C]) or trim(wrt) != trim([5 * x for x in wr]):
            raise AssertionError(("basis covariance", e))
        basis_checked += 1
        checked += 1
    return {
        "e_min": 3,
        "e_max": 7,
        "instances_checked": checked,
        "basis_invariance_checks": basis_checked,
    }


def chi_two_row_frobenius(n: int, mu: Sequence[int]) -> int:
    """Coefficient of x^(n+1)y^n in (x-y) prod_j(x^mu_j+y^mu_j)."""
    terms: dict[tuple[int, int], int] = {(0, 0): 1}
    for m in mu:
        nxt: dict[tuple[int, int], int] = {}
        for (a, b), c in terms.items():
            nxt[(a + m, b)] = nxt.get((a + m, b), 0) + c
            nxt[(a, b + m)] = nxt.get((a, b + m), 0) + c
        terms = nxt
    # Multiply by x-y.
    return terms.get((n, n), 0) - terms.get((n + 1, n - 1), 0)


def gr24_discriminant(E: Sequence[Fraction]) -> Fraction:
    e0, e1, e2, e3, e4 = E
    return e2 * e2 + 12 * e0 * e4 - 3 * e1 * e3


def load_config(path: Path) -> tuple[str, int, list[Fraction], list[Fraction], dict[str, object]]:
    obj = json.loads(path.read_text(encoding="utf-8"))
    samples: list[Fraction] = []
    slopes: list[Fraction] = []
    for block in obj["blocks"]:
        rho = F(block["rho"])
        for s in block["samples"]:
            samples.append(F(s))
            slopes.append(rho)
    return str(obj["name"]), int(obj["d"]), samples, slopes, obj


def audit_example(path: Path) -> dict[str, object]:
    name, d, samples, slopes, obj = load_config(path)
    if len(samples) != 2 * d - 4:
        raise AssertionError((name, len(samples)))
    brank, _ = rref_rank_null(base_matrix(d, samples))
    # base matrix is tall, so the generic rref helper sees >1 free columns only if rank deficient;
    # compute rank by augmenting a harmless extra zero column is not desired. Use direct rank below.
    def rank_only(m: list[list[Fraction]]) -> int:
        a = [row[:] for row in m]
        rows, cols = len(a), len(a[0])
        r = 0
        for c in range(cols):
            p = next((i for i in range(r, rows) if a[i][c]), None)
            if p is None:
                continue
            a[r], a[p] = a[p], a[r]
            pv = a[r][c]
            a[r] = [x / pv for x in a[r]]
            for i in range(r + 1, rows):
                if a[i][c]:
                    f = a[i][c]
                    a[i] = [a[i][j] - f * a[r][j] for j in range(cols)]
            r += 1
            if r == rows:
                break
        return r
    brank = rank_only(base_matrix(d, samples))
    if brank != d - 1:
        raise AssertionError((name, "base rank", brank))

    M = interpolation_matrix(d, samples, slopes)
    rank, v = rref_rank_null(M)
    if rank != 2 * d - 4 or v is None:
        raise AssertionError((name, rank))
    C, E = normalize_kernel(d, v)
    expected_E = [F(x) for x in obj["expected_E"]]
    if E != expected_E:
        raise AssertionError((name, E, expected_E))

    nreal, squarefree = real_root_count_squarefree(E)
    if not squarefree:
        raise AssertionError((name, "not squarefree"))
    npairs = (len(E) - 1 - nreal) // 2
    mu = tuple([2] * npairs + [1] * nreal)
    expected_mu = tuple(int(x) for x in obj["expected_mu"])
    if mu != expected_mu:
        raise AssertionError((name, mu, expected_mu))
    n = (d - 3) // 2
    chi = chi_two_row_frobenius(n, mu)
    if chi != int(obj["expected_chi"]):
        raise AssertionError((name, chi))

    disc = gr24_discriminant(E)
    if disc != F(obj["expected_gr24_discriminant"]):
        raise AssertionError((name, disc))

    matching: list[dict[str, str]] = []
    sample_rhos: dict[Fraction, list[Fraction]] = {}
    for s, rho in zip(samples, slopes):
        sample_rhos.setdefault(s, []).append(rho)
    for a in sorted({abs(s) for s in samples}):
        if a in sample_rhos and -a in sample_rhos:
            for rp in sample_rhos[a]:
                for rm in sample_rhos[-a]:
                    if rp + rm:
                        evE, evC = peval(E, a * a), peval(C, a * a)
                        if evE or evC:
                            raise AssertionError((name, "matching pair", a, evC, evE))
                        matching.append({"s": fs(a), "rho_plus": fs(rp), "rho_minus": fs(rm)})

    return {
        "name": name,
        "base_forcing_rank": brank,
        "interpolation_rank": rank,
        "kernel_dimension": len(M[0]) - rank,
        "C_coefficients_ascending": [fs(x) for x in C],
        "E_coefficients_ascending": [fs(x) for x in E],
        "squarefree": squarefree,
        "real_root_count_sturm": nreal,
        "conjugate_pairs": npairs,
        "mu": list(mu),
        "chi_frobenius": chi,
        "gr24_discriminant": fs(disc),
        "gr24_complex_regular_value": disc != 0,
        "real_fibre_count": 0 if disc < 0 else 2 if disc > 0 else "nonreduced",
        "matching_pairs": matching,
    }


def inverse_dictionary_audit() -> dict[str, object]:
    d = 7
    # E=(x-1)(x-2)(x^2+x+1) = x^4-2x^3+x^2-2x+2; C=1.
    E = [Fraction(2), Fraction(-2), Fraction(1), Fraction(-2), Fraction(1)]
    C = [Fraction(1)] + [Fraction(0)] * 5
    samples = [Fraction(k) for k in range(3, 13)]
    slopes = [-peval(C, s * s) / (2 * s * peval(E, s * s)) for s in samples]
    M = interpolation_matrix(d, samples, slopes)
    rank, v = rref_rank_null(M)
    if rank != 10 or v is None:
        raise AssertionError(("inverse", rank))
    Cout, Eout = normalize_kernel(d, v)
    if Cout != C or Eout != E:
        raise AssertionError((Cout, Eout))
    return {"rank": rank, "samples": [fs(x) for x in samples], "slopes": [fs(x) for x in slopes]}


def root_budget(d: int, r: int) -> list[tuple[int, int, int]]:
    out = []
    for a in range(r // 2 + 1):
        for b in range(r + 1):
            if 2 * a + b <= r:
                out.append((a, b, d - a - b))
    return out


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    root = Path(__file__).resolve().parent

    # Rational unit-circle parametrisation numerator identity.
    for u in [Fraction(1, 7), Fraction(-3, 11), Fraction(5, 9)]:
        if 4 * u * u + (1 - u * u) ** 2 != (1 + u * u) ** 2:
            raise AssertionError("unit-circle identity")

    examples = [
        audit_example(root / "examples" / "d7_natural_bundle.json"),
        audit_example(root / "examples" / "d7_chi0_nonempty.json"),
        audit_example(root / "examples" / "d7_chi0_empty.json"),
    ]
    first_jet = first_jet_audit()
    inverse = inverse_dictionary_audit()

    if chi_two_row_frobenius(4, (2, 1, 1, 1, 1, 1, 1)) != 4:
        raise AssertionError("d11 character 4")
    if chi_two_row_frobenius(4, (1,) * 8) != 14:
        raise AssertionError("d11 Catalan 14")
    binary_n5 = [
        chi_two_row_frobenius(5, (2,) * q + (1,) * (10 - 2 * q))
        for q in range(6)
    ]
    if binary_n5 != [42, 14, 6, 2, 2, -10]:
        raise AssertionError(("d13 binary table", binary_n5))
    if root_budget(7, 1) != [(0, 0, 7), (0, 1, 6)]:
        raise AssertionError("root budget")

    report = {
        "status": "INDEPENDENT_STDLIB_AUDIT_PASSED",
        "python": sys.version.split()[0],
        "script_sha256": sha256(Path(__file__).resolve()),
        "combined_first_jet_identity": first_jet,
        "inverse_dictionary": inverse,
        "examples": examples,
        "d11_characters": {"chi_(4,4)(2,1^6)": 4, "chi_(4,4)(1^8)": 14},
        "d13_lower_binary_characters_q_pairs_0_to_5": binary_n5,
        "root_budget_d7_defect1": [list(x) for x in root_budget(7, 1)],
    }
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    print("CHARACTER_ZERO_LIFTING_INDEPENDENT_STDLIB_AUDIT_PASSED")
    if args.out:
        args.out.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
