# Dyadic separator theorem and the complete `4d-5` classification

Date: 2026-08-02  
Status: project theorem candidate; self-contained reduction and audit targets are stated below.  
Convention: project `CONVENTION.md`, especially §7 and §15.

## 0. Executive statement

Put

\[
n:=d-1.
\]

Assume the already established right-angle theorem in even signal dimension:
for every odd `q>1`, there are `2q-2` nonreal Vandermonde sample points whose
full-conjugation Grassmannian section in `Gr(2,q+1)(R)` has no real point.

Then:

### Theorem A — dyadic separator theorem

For every integer `n>=2` which is **not** a power of two, there exist `2n-2`
nonreal points

\[
Z_n=(z_1,\ldots,z_{2n-2})\subset\mathbb C\setminus\mathbb R
\]

such that no real two-plane

\[
P\subset \mathbb R[t]_{\le n}
\]

satisfies all secant equations attached to `Z_n`.

### Theorem B — phase retrieval consequence

For every `d>=4` such that `d-1` is not a power of two, there exists a complex
phase-retrievable Vandermonde frame with

\[
(2d-1)+(2d-4)=4d-5
\]

measurement vectors. Equivalently,

\[
\boxed{\mathrm{PR}(d)\text{ holds whenever }d\ne2^k+1.}
\]

For `d=2^k+1`, the known Conca--Edidin--Hering--Vinzant lower bound gives
`m_C(d)=4d-4`, so `PR(d)` is false. Consequently, conditional only on the
right-angle even-dimensional theorem, the `4d-5` existence question is
completely classified:

\[
\boxed{
\mathrm{PR}(d)\iff d-1\text{ is not a power of two}
\qquad(d\ge4).
}
\]

### Unconditional propagation from the exact project registry

The degree-doubling part does **not** require the all-even theorem.  It yields the
standalone implication

\[
\boxed{
\text{real-anchor Vandermonde }\mathrm{PR}(d)
\Longrightarrow
\text{real-anchor Vandermonde }\mathrm{PR}(2d-1).
}
\tag{0.1}
\]

Therefore the already exact-certified project bases immediately generate four
infinite towers:

\[
\begin{aligned}
d=4&\longrightarrow7\longrightarrow13\longrightarrow25\longrightarrow\cdots,\\
d=6&\longrightarrow11\longrightarrow21\longrightarrow41\longrightarrow\cdots,\\
d=8&\longrightarrow15\longrightarrow29\longrightarrow57\longrightarrow\cdots,\\
d=10&\longrightarrow19\longrightarrow37\longrightarrow73\longrightarrow\cdots.
\end{aligned}
\tag{0.2}
\]

Here the first arrow in the `d=4` tower gives an independent conceptual
existence proof of `PR(7)`; the project also has the stronger explicit exact
`13+9+1` certificate.  In particular, `PR(11)`, `PR(13)`, `PR(15)`, and
`PR(19)` already follow from exact-certified bases plus the new lifting and
generic-completion lemmas, even before the all-even right-angle theorem is
accepted into the registry.

The new ingredient is a degree-doubling construction for real-empty secant
sections. It explains the empirical three-way split by the 2-adic factorization

\[
n=2^\nu q,\qquad q\text{ odd}.
\]

If `q>1`, start from the already solved even dimension `q+1` and lift `nu`
times. If `q=1`, one is exactly in the exceptional dimensions
`d=2^nu+1`.

---

## 1. Secant hyperplanes

Let

\[
\mathcal P_n:=\mathbb R[t]_{\le n},
\qquad
X_n:=\operatorname{Gr}(2,\mathcal P_n).
\]

For a nonreal point `z` and a plane represented by real polynomials `U,V`, set

\[
\Delta_z(U,V)
:=\frac{1}{2i}
\bigl(U(z)V(\bar z)-U(\bar z)V(z)\bigr).
\tag{1.1}
\]

This is a real linear form in the Pluecker coordinates of `U wedge V`; its zero
set does not depend on the chosen basis of the plane.

If

\[
u=U+iV,
\qquad
u^\#=U-iV,
\]

then direct expansion gives

\[
|u(z)|^2-|u^\#(z)|^2=4\,\Delta_z(U,V).
\tag{1.2}
\]

Only the zero set matters, so the harmless normalization and sign in (1.1) are
fixed once and for all here.

### Definition 1.1 — real separator

A list `Z=(z_1,...,z_{2n-2})` of nonreal points is an **`n`-separator** if

\[
X_n(\mathbb R)\cap
\bigcap_{z\in Z}\{\Delta_z=0\}
=\varnothing.
\tag{1.3}
\]

Thus an `n`-separator removes the full coefficient-conjugation ambiguity for
polynomials of degree at most `n`.

### Definition 1.2 — strong separator

An `n`-separator `Z` is **strong** if, in addition, for every `1<=k<n` and every
subset `I subset Z` with `|I|=2k-1`,

\[
\operatorname{Gr}(2,\mathbb C[t]_{\le k})
\cap\bigcap_{z\in I}\{\Delta_z=0\}
=\varnothing.
\tag{1.4}
\]

The lower-degree condition is deliberately imposed over `C`, hence is stronger
than is needed for the final real ambiguity problem. Its purpose is to make all
partial zero-flip strata disappear after some measurement points have been
absorbed by a common factor.

---

## 2. Strong completion is generic inside every separator chamber

### Lemma 2.1 — the secant family is base-point-free over `C`

For every `k>=1`, the family of complexified secant hyperplanes

\[
\{\Delta_z=0:z\in\mathbb C\setminus\mathbb R\}
\]

has no common point on

\[
\operatorname{Gr}(2,\mathbb C[t]_{\le k}).
\]

**Proof.** Suppose a complex plane represented by independent complex
polynomials `U,V` satisfied `Delta_z(U,V)=0` for every nonreal `z`. Writing
`z=x+iy` and `w=x-iy`, the polynomial

\[
U(z)V(w)-U(w)V(z)
\]

vanishes for all real `x,y` in an open set. Since `(x,y) -> (z,w)` is an
invertible complex-linear change of variables after complexification, it
vanishes identically in two independent variables `z,w`. Hence `U/V` is
constant and `U,V` are dependent, a contradiction. ∎

### Lemma 2.2 — generic overdetermined secant sections are empty

Fix `k>=1`. A generic ordered list of `2k-1` nonreal points satisfies

\[
\operatorname{Gr}(2,\mathbb C[t]_{\le k})
\cap\bigcap_{j=1}^{2k-1}\{\Delta_{z_j}=0\}
=\varnothing.
\tag{2.1}
\]

**Proof.** The Grassmannian has complex dimension `2k-2`. By Lemma 2.1, no
positive-dimensional irreducible component is contained in every member of the
secant family. Choose the points successively outside the proper algebraic set
of parameters whose divisor contains one of the current components. Each
choice drops every surviving component by at least one dimension. After
`2k-1` choices nothing remains.

Equivalently, the bad tuples are the projection of a projective incidence
variety, hence form a proper algebraic subset of the parameter space. ∎

### Lemma 2.3 — every separator can be made strong

If an `n`-separator exists, then a strong `n`-separator exists arbitrarily close
to it. Its points may be chosen with rational real and imaginary parts.

**Proof.** The real Grassmannian is compact. For a separator `Z`, after fixing a
norm on Pluecker space,

\[
\min_{P\in X_n(\mathbb R)}
\sum_{z\in Z}|\Delta_z(P)|^2>0.
\]

Therefore the separator property is Euclidean-open in the point parameters.
For every pair `(k,I)` occurring in Definition 1.2, Lemma 2.2 says that the
corresponding strong condition is a nonempty Zariski-open condition. There are
only finitely many such pairs. Their intersection is Euclidean-dense and hence
meets the open separator neighborhood. Rational points are dense as well. ∎

This lemma is the only generic-completion step. It is finite and
code-verifiable: enumerate rational perturbations and reject a candidate as
soon as either the real full-degree section or one of the finitely many complex
lower-degree sections is nonempty. Openness and density prove that this exact
enumeration terminates.

---

## 3. The dyadic lifting lemma

### Theorem 3.1 — degree doubling

Let `N>=2` and suppose a strong `N`-separator

\[
Z_N=(w_1,\ldots,w_{2N-2})
\]

is given. Choose distinct positive real numbers

\[
r_1,\ldots,r_{2N}
\]

and, for each `w_l`, choose one square root `z_l` with

\[
z_l^2=w_l.
\]

Choose the roots so that the pairs `{z_l,bar z_l}` are pairwise disjoint and
also disjoint from the first block. Define

\[
\widetilde Z_{2N}
:=\{ir_1,\ldots,ir_{2N}\}
\cup\{z_1,\ldots,z_{2N-2}\}.
\tag{3.1}
\]

Then `tilde Z_{2N}` is a `2N`-separator. Consequently, by Lemma 2.3, a strong
`2N`-separator exists.

**Proof.** Assume a real plane represented by independent

\[
U,V\in\mathbb R[t]_{\le2N}
\]

satisfies all secant equations for (3.1).

For the first block define

\[
D(t):=U(it)V(-it)-U(-it)V(it).
\tag{3.2}
\]

This is odd and has degree at most `4N-1`; hence

\[
D(t)=tE(t^2),
\qquad
\deg E\le2N-1.
\tag{3.3}
\]

The `2N` distinct positive numbers `r_j^2` are roots of `E`, so `E=0` and
`D=0` identically.

Remove the real gcd of `U,V`. The identity

\[
U(t)V(-t)=U(-t)V(t)
\]

forces the coprime reduced pair to have the same parity. They cannot both be
odd, because then they would share the factor `t`. Therefore there are real
polynomials `h,A,B`, with `A,B` independent, such that

\[
U(t)=h(t)A(t^2),
\qquad
V(t)=h(t)B(t^2).
\tag{3.4}
\]

Put

\[
b:=\deg h,
\qquad
k:=\max(\deg A,\deg B).
\]

Then

\[
b+2k\le2N.
\tag{3.5}
\]

At a lifted point `z_l`, with `w_l=z_l^2`, one has the exact factorization

\[
\Delta_{z_l}(U,V)
=h(z_l)h(\bar z_l)\,\Delta_{w_l}(A,B).
\tag{3.6}
\]

Let `e` be the number of lifted indices for which the factor
`h(z_l)h(bar z_l)` vanishes. Since `h` is real, each such index consumes both
conjugate roots `z_l,bar z_l`; the pairs are disjoint, so

\[
2e\le b.
\tag{3.7}
\]

If `k=N`, (3.5) gives `b=0` and hence `e=0`. All equations from the strong
`N`-separator survive, contradicting its separator property.

Now suppose `k<N`. From (3.5) and (3.7),

\[
e\le N-k.
\]

Thus the number of unabsorbed lifted equations is at least

\[
(2N-2)-e
\ge N+k-2
\ge2k-1.
\tag{3.8}
\]

Choose any `2k-1` of them. The strong lower-degree property of `Z_N` says that
no complex, hence no real, plane represented by `A,B` can satisfy those
equations. This is the final contradiction. ∎

The count in (3.8) is the key numerical identity. The first block enforces the
field descent `t -> t^2`; the reality of the common factor makes every deleted
lower equation cost two polynomial degrees.

### Corollary 3.2 — recursive phase-retrieval propagation

Suppose a real-anchor Vandermonde frame in signal dimension `d=N+1` has
`2N+1` real anchors and `2N-2` nonreal points and is phase retrievable.  Its
nonreal points form an `N`-separator: otherwise a full coefficient-conjugation
pair would survive all measurements.  Lemma 2.3 makes this separator strong,
Theorem 3.1 lifts it to degree `2N`, and Theorem 5.1 below supplies a
phase-retrievable frame in dimension

\[
2N+1=2d-1
\]

with

\[
4(2d-1)-5
\]

measurements.  This proves (0.1).

---

## 4. Construction in every nonexceptional degree

### Theorem 4.1 — separators in exactly the non-dyadic degrees

Let `n>=2`. If `n` is not a power of two, an `n`-separator exists.

**Proof.** Write

\[
n=2^\nu q,
\qquad q>1\text{ odd}.
\]

The signal dimension `q+1` is even. The right-angle even-dimensional theorem
provides a full-conjugation separator of size `2q-2` in degree `q`. By Lemma
2.3, choose it strong. Apply Theorem 3.1 and then Lemma 2.3 exactly `nu` times.
The result is a strong, in particular ordinary, `n`-separator. ∎

For a power of two `n`, the degree of

\[
\operatorname{Gr}(2,n+1)
\]

is the odd Catalan number `C_{n-1}`. Hence every complementary-dimensional
real linear section has a real point. In particular no `n`-separator can exist.
Thus the separator existence problem itself is classified:

\[
\boxed{
\text{an }n\text{-separator exists}
\iff n\text{ is not a power of two}.
}
\tag{4.1}
\]

The reverse implication uses only the standard odd-degree real-section lemma;
it does not depend on the special secant form of the hyperplanes.

---

## 5. From a strong separator to a `4d-5` phase-retrievable frame

Let `n=d-1`, and choose

- `2n+1=2d-1` distinct real points `r_1,...,r_{2n+1}`;
- a strong `n`-separator `Z_n=(z_1,...,z_{2n-2})`.

Use the project measurement curve

\[
a(z)=(1,\bar z,\ldots,\bar z^n)^T.
\]

The resulting frame has

\[
(2n+1)+(2n-2)=4n-1=4d-5
\]

columns.

### Theorem 5.1

This frame is complex phase retrievable.

**Proof.** Suppose two signals give the same intensities, with corresponding
polynomials `F,G`. Equality at the `2n+1` real points gives

\[
FF^\#=GG^\#
\]

identically. The zero-flip normal form from the project reduction is

\[
F=hu,
\qquad
G=\omega h u^\#,
\qquad |\omega|=1,
\tag{5.1}
\]

where

\[
b:=\deg h,
\qquad
k:=\deg u,
\qquad
b+k\le n.
\tag{5.2}
\]

If `u` is a unimodular multiple of a real polynomial, (5.1) is only a global
phase ambiguity. Otherwise write

\[
u=U+iV,
\qquad U,V\in\mathbb R[t]_{\le k},
\]

with `U,V` independent.

At a complex sample point where `h(z_j) != 0`, equality of intensities and
(1.2) force

\[
\Delta_{z_j}(U,V)=0.
\tag{5.3}
\]

The complex polynomial `h` can vanish at at most `b` distinct sample points.
Therefore at least

\[
(2n-2)-b
\ge n+k-2
\tag{5.4}
\]

secant equations survive.

If `k=n`, then `b=0`, and all equations survive; the separator property gives a
contradiction.

If `k<n`, then

\[
n+k-2\ge2k-1.
\tag{5.5}
\]

Choose any `2k-1` surviving equations. The strong lower-degree property gives a
contradiction. Hence no nontrivial ambiguity exists. ∎

Combining Theorems 4.1 and 5.1 proves Theorems A and B.

---

## 6. The 2-adic research map

The theorem turns the previous empirical case split into an exact recursive
structure.

| `d` | `n=d-1` | odd core `q` | construction |
|---:|---:|---:|---|
| 4 | 3 | 3 | even-dimensional base |
| 5 | 4 | 1 | exceptional; impossible at `4d-5` |
| 6 | 5 | 5 | even-dimensional base |
| 7 | 6 | 3 | one lift from `d=4` base |
| 8 | 7 | 7 | even-dimensional base |
| 9 | 8 | 1 | exceptional; impossible at `4d-5` |
| 10 | 9 | 9 | even-dimensional base; exact frame already certified |
| 11 | 10 | 5 | one lift from `d=6` base |
| 13 | 12 | 3 | two lifts from `d=4` base |
| 15 | 14 | 7 | one lift from `d=8` base |
| 17 | 16 | 1 | exceptional; impossible at `4d-5` |

Thus the first genuinely new theorem-level dimensions after the already
certified `d=4,6,7,8,10` are

\[
\boxed{d=11,12,13,14,15,16,18,\ldots}
\]

with only `d=17,33,...` excluded, together with the already known `d=5,9`.

---

## 7. Exact-computation realization

The proof is existential but admits a fully exact terminating realization.

1. **Base.** For odd `q>1`, use a certified or theorem-guaranteed near-right-angle
   two-line separator in degree `q`.
2. **Lift.** Build the algebraic pre-separator (3.1). Its real emptiness is
   proved symbolically by Theorem 3.1; no solver is required.
3. **Strong completion.** Enumerate rational perturbations of all points.
4. **Exact tests.** For each perturbation:
   - certify the full degree-`2N` real section is empty;
   - for every `k<2N` and every `2k-1` subset, certify the complex section is
     empty.
5. **Termination.** The separator property is open and all lower-degree
   conditions are finite Zariski-open conditions, so the enumeration must
   eventually stop.
6. **Frame export.** Add `2d-1` distinct real anchors and clear column
   denominators to obtain a Gaussian-integer frame.

For large `d`, checking every subset is deliberately conservative. A practical
implementation should replace it by a single stratified incidence computation,
or exploit the dyadic tree to certify many subsets simultaneously. The theorem
only requires the finite conditions above.

---

## 8. Audit-sensitive points

The following are the places that deserve independent hand verification.

1. The complex base-point-free argument in Lemma 2.1, especially the passage
   from `w=bar z` on a real open set to two independent complex variables.
2. Projectivity of the incidence projection in Lemma 2.2, ensuring that
   emptiness is Zariski-open.
3. The root count in (3.3): an odd polynomial of degree at most `4N-1` becomes
   `tE(t^2)` with `deg E<=2N-1`, so exactly `2N` positive squared roots force
   zero.
4. Completeness of the parity base-locus factorization (3.4), including common
   factors.
5. The factor-of-two deletion cost (3.7), which uses both reality of `h` and
   disjoint conjugate pairs.
6. The inequality (3.8), which is where the measurement budget closes exactly.
7. In Theorem 5.1, `h` is complex and therefore only costs one degree per
   deleted measurement; this is why the stronger `2k-1` lower-degree condition
   is used.
8. The logical dependency on the even-dimensional right-angle theorem.

