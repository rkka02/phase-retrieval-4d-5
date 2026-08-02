# A two-line open chamber for complex phase retrieval in `d=6, m=19`

## 1. Statement

Let

\[
p_x(z):=\sum_{k=0}^{5}x_{k+1}z^k,
\qquad
a(z):=(1,\bar z,\ldots,\bar z^5)^\top,
\]

so that `a(z)^dagger x = p_x(z)`. Put

\[
\zeta:=\frac{-7+24\mathrm i}{25},
\]

\[
(r_1,\ldots,r_{11})=(-5,-4,-3,-2,-1,0,1,2,3,4,5),
\]

and

\[
(s_1,\ldots,s_8)=(-5,-4,-3,-2,-1,1,3,4).
\]

Define

\[
A:=\bigl[a(r_1)\ \cdots\ a(r_{11})\ a(\zeta s_1)\ \cdots\ a(\zeta s_8)\bigr]
\in\mathbb C^{6\times19}.
\]

**Theorem.** `A` is phase retrievable. Consequently, phase-retrievable
19-vector frames in `C^6` contain a nonempty Euclidean-open set.

## 2. Eleven real samples leave only zero flips

For a polynomial `f`, write

\[
f^\#(z):=\overline{f(\bar z)}.
\]

Suppose `Phi_A(x)=Phi_A(y)`. The first eleven measurements imply that the
real polynomial

\[
p_x(r)p_x^\#(r)-p_y(r)p_y^\#(r)
\]

of degree at most ten vanishes at eleven distinct real points. Hence

\[
p_xp_x^\#=p_yp_y^\#.
\]

After excluding the trivial zero case, let `h=gcd(p_x,p_y)` and write
`p_x=h u`, `p_y=h v`, with `gcd(u,v)=1`. Cancelling `h h^#` gives
`u u^#=v v^#`. Thus `u` divides `v^#`; equality of degrees yields

\[
p_x=h u,
\qquad
p_y=\omega h u^\#
\]

for some `omega` on the unit circle.

Let `n=deg p_x` and `k=deg u`. On the rotated line,

\[
D(t):=|p_x(\zeta t)|^2-|p_y(\zeta t)|^2
=|h(\zeta t)|^2G_u(t),
\]

where

\[
G_u(t):=|u(\zeta t)|^2-|u^\#(\zeta t)|^2.
\]

If `G_u` is nonzero, its leading and constant coefficients cancel, so it has
degree at most `2k-1` and is divisible by `t`. It therefore has at most
`2k-2` distinct nonzero real roots. The factor `|h(zeta t)|^2` has at most
`n-k` distinct real roots. Thus a nonzero `D` has at most

\[
(n-k)+(2k-2)=n+k-2\le8
\]

distinct nonzero roots. Since it vanishes at the eight distinct nonzero
`s_l`, equality is forced throughout:

\[
n=k=5,
\qquad
\deg h=0.
\]

If instead `G_u` is identically zero, the rational function `u/u^#` is
invariant under multiplication of its argument by `zeta^2`. Since `zeta^2`
has infinite order, this rational function is constant; hence `u^#` differs
from `u` only by a unit-modulus scalar and the ambiguity is trivial.

Therefore every nontrivial ambiguity has

\[
p_y=\omega p_x^\#,
\]

or, modulo global phase, `y=conjugate(x)`.

The fact that `zeta^2` has infinite order is elementary here: if `zeta` were
a root of unity, then

\[
\zeta+\zeta^{-1}=2\Re\zeta=-\frac{14}{25}
\]

would be a rational algebraic integer, hence an integer, which it is not.

## 3. Grassmann reduction

Write

\[
x=u+\mathrm i v,
\qquad u,v\in\mathbb R^6.
\]

The ambiguity between `x` and `conjugate(x)` is nontrivial precisely when
`u` and `v` are linearly independent. Define Plucker coordinates

\[
p_{pq}:=u_pv_q-u_qv_p.
\]

If `zeta=e^{i phi}`, direct expansion gives

\[
|p_x(\zeta t)|^2-|p_{\bar x}(\zeta t)|^2
=-4\sum_{n=1}^{9}d_nt^n,
\]

\[
d_n=
\sum_{\substack{1\le p<q\le6\\p+q=n+2}}
\sin((q-p)\varphi)p_{pq}.
\]

Thus a nontrivial ambiguity is equivalent to a real point of
`Gr(2,6)` satisfying eight linear equations.

Let

\[
g(t):=\prod_{\ell=1}^{8}(t-s_\ell)
=(t^2-1)(t^2-9)(t^2-16)(t+2)(t+5).
\]

Since all `s_l` are nonzero, a polynomial `sum d_n t^n` vanishing at those
eight points has the form `c t g(t)`. The associated multiplicative
Wronskian has no nonzero decomposable base point because `zeta^2` has
infinite order. Therefore `c` is nonzero, and

\[
d_1=\sin\varphi\,p_{12}=c g(0)\ne0.
\]

Every projective solution lies in the single chart `p_12=1`.

Represent that chart by

\[
u=(1,0,\alpha_3,\alpha_4,\alpha_5,\alpha_6)^\top,
\qquad
v=(0,1,\beta_3,\beta_4,\beta_5,\beta_6)^\top.
\]

The first three coefficient equations solve uniquely for
`beta_3, alpha_3, alpha_4`. Substitution leaves the following five equations
in `beta_4,beta_5,alpha_5,alpha_6,beta_6`:

\[
\begin{aligned}
0={}&617760000\alpha_5-617760000\beta_4^2
 +966250000\beta_4-1897200000\beta_5\\
&+141790464\beta_6-1707265625,\\[1mm]
0={}&-225000\alpha_5-303552\alpha_6
 +123552\beta_4\beta_5-193250\beta_5-40625,\\[1mm]
0={}&-225000000\alpha_5\beta_4-193050000\alpha_6
 +106007616\beta_4\beta_6\\
&-379440000\beta_5^2-330078125\beta_5
 -165808500\beta_6-2500000,\\[1mm]
0={}&360000\alpha_6\beta_4+607104\beta_5\beta_6
 +528125\beta_6+3125,\\[1mm]
0={}&1440\alpha_5\beta_6-1440\alpha_6\beta_5+1.
\end{aligned}
\]

## 4. Exact real-root certificate

An exact grevlex Groebner basis followed by FGLM conversion to lexicographic
order contains a primitive degree-14 polynomial `P(beta_5)`. Its full integer
coefficient list is stored in `certificate.json` and reconstructed by
`verify_exact.py`.

The polynomial is squarefree. Its exact Sturm sequence has degrees

\[
14,13,\ldots,1,0
\]

and sign patterns

\[
(+,-,+,+,-,-,+,+,-,-,+,+,+,-,-)
\]

at minus infinity and

\[
(+,+,+,-,-,+,+,-,-,+,+,-,+,+,-)
\]

at plus infinity. Both patterns have seven sign variations. Sturm's theorem
therefore gives

\[
\#\{t\in\mathbb R:P(t)=0\}=7-7=0.
\]

Any real common zero of the five quadratics would give a real root of
`P(beta_5)`, so no such common zero exists. Hence the Grassmannian fiber has
no real point, and the frame is phase retrievable.

All arithmetic in this step is rational/integer arithmetic. The verifier also
checks independently that the exact lifted measurement matrix has real rank
19.

## 5. Open chamber

Let

\[
\mathcal S:=\{Q\in\mathrm{Herm}(6):\operatorname{rank}Q\le2,
\ \|Q\|_F=1\}.
\]

This set is compact. The function

\[
\delta(A):=\min_{Q\in\mathcal S}\|\mathcal L_A(Q)\|_2
\]

is continuous, and `A` is phase retrievable exactly when `delta(A)>0`.
The exact exclusion above gives `delta(A)>0` for the displayed frame.
Therefore every sufficiently small perturbation of the nineteen measurement
vectors is also phase retrievable.

This proves a nonempty Euclidean-open good chamber. It does **not** assert
that phase retrievability is Zariski generic or almost everywhere at
`m=19`; open noninjective chambers may coexist at this boundary.
