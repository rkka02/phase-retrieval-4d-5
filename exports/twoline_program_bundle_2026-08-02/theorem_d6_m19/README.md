# Exact `d=6, m=19` two-line certificate

This directory contains an exact certificate for a complex phase-retrievable
measurement family with `d=6` and `m=19`, using the project convention that
measurement vectors are the columns of `A` and

\[
\Phi_A(x)_j=|a_j^\dagger x|^2.
\]

## Structured frame

For

\[
a(z):=(1,\bar z,\bar z^2,\bar z^3,\bar z^4,\bar z^5)^\top,
\qquad
\zeta=\frac{-7+24\mathrm i}{25},
\]

use the eleven real points

\[
r=(-5,-4,-3,-2,-1,0,1,2,3,4,5)
\]

and the eight points on the rotated line

\[
s=(-5,-4,-3,-2,-1,1,3,4).
\]

Thus

\[
A=\bigl[a(r_1)\ \cdots\ a(r_{11})\ a(\zeta s_1)\ \cdots\ a(\zeta s_8)\bigr].
\]

Nonzero independent column scalings may be applied without changing phase
retrievability. `frame_gaussian_integer.json` gives a Gaussian-integer-scaled
version.

## Exact reduction

The first eleven measurements force equality of two degree-at-most-five
polynomial magnitudes on the whole real axis. A zero-flip argument and the
additional eight nonzero samples imply that every nontrivial ambiguity must be
of the form `y ~ conjugate(x)`. Writing `x=u+i v` reduces the ambiguity to a
real decomposable bivector `u wedge v`, hence to a real point of `Gr(2,6)`.

In the chart `p_12=1`, the eight rotated-line constraints reduce to five
quadratic equations. For the parameters above, the target polynomial is

\[
g(t)=(t^2-1)(t^2-9)(t^2-16)(t+2)(t+5).
\]

The exact lexicographic Groebner basis contains a squarefree degree-14
eliminant in `beta_5`. Its Sturm chain has

\[
V(-\infty)=V(+\infty)=7,
\]

so the eliminant has no real root. Hence the five quadratics have no real
solution, the Grassmannian fiber has no real point, and the frame is phase
retrievable.

## Run

```bash
python verify_exact.py
```

Expected first line:

```text
EXACT-CERTIFIED
```

The verifier uses exact rational arithmetic throughout. It checks the
eliminant twice: with SymPy's exact root counter and with a separate
`fractions.Fraction` implementation of Sturm's theorem.

## Files

- `verify_exact.py`: standalone exact verifier.
- `certificate.json`: eliminant coefficients and full Sturm data.
- `frame_gaussian_integer.json`: explicit 19-column Gaussian-integer frame.
- `PROOF.md`: self-contained proof note.
