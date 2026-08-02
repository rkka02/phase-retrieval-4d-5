# Proof audit — dyadic separator theorem

Date: 2026-08-02  
Scope: `DYADIC_SEPARATOR_THEOREM.md`  
Status: internal audit checklist; algebraic identities and integer inequalities are independently machine-checked by `verify_dyadic_separator_identities.py`.

## A. Dependency graph

The claimed classification uses exactly four inputs.

1. The project zero-flip factorization after `2d-1` real Vandermonde anchors.
2. The right-angle theorem giving one real-empty separator in every odd polynomial degree `q>1` (equivalently every even signal dimension `q+1`).
3. The dyadic lifting lemma, proved in the new note.
4. The known odd-Catalan/CEHV obstruction when `d-1` is a power of two.

No numerical root count in `d=11` or above is used.  The unconditional
propagation theorem uses only an existing real-anchor Vandermonde separator;
therefore the exact `d=4,6,8,10` project certificates already seed the four
infinite towers listed in the theorem note.

## B. Local audits

### B1. Secant/intensity identity

For `u=U+iV`, with `U,V` real-coefficient polynomials,

\[
|u(z)|^2-|u^\#(z)|^2
=2i\{V(z)U(\bar z)-U(z)V(\bar z)\}.
\]

With the normalization in the theorem note this equals `4 Delta_z(U,V)`. Only its zero set is used.

**Verdict:** passed symbolically.

### B2. Complex base-point freeness

If `Delta_z(U,V)=0` for all nonreal `z`, then the polynomial in real variables `(x,y)` vanishes on an open subset of `R^2`. After the invertible complex-linear substitution

\[
z=x+iy,\qquad w=x-iy,
\]

one gets

\[
U(z)V(w)-U(w)V(z)=0
\]

in `C[z,w]`. Independent `U,V` are impossible.

**Verdict:** logically complete.

### B3. Generic strong completion

For a fixed `k` and fixed index subset, bad tuples are the projection of the closed incidence subset

\[
\{(P,Z): P\in Gr(2,k+1),\ \Delta_{z_j}(P)=0\ \forall j\}.
\]

The Grassmannian factor is projective, so the projection is closed. Base-point freeness exhibits tuples outside it. Hence the good condition is nonempty Zariski-open. There are finitely many subset conditions. Separator emptiness is Euclidean-open by compactness.

**Verdict:** passed. This is an existence/genericity step, not an explicit certificate.

### B4. First-block root count

For `deg U,deg V<=2N`,

\[
D(t)=U(it)V(-it)-U(-it)V(it)
\]

is odd of degree at most `4N-1`. Hence `D=tE(t^2)` with `deg E<=2N-1`. The `2N` distinct roots `r_j^2` force `E=0`.

**Verdict:** passed symbolically and by degree enumeration.

### B5. Complete parity base locus

After removing `gcd(U,V)`, the identity `U(t)V(-t)=U(-t)V(t)` implies the reduced pair has the same parity. Both odd would share `t`; therefore both are even. Restoring the gcd gives

\[
U=hA(t^2),\qquad V=hB(t^2).
\]

**Verdict:** passed; no common-factor stratum omitted.

### B6. Lift factorization

For `z^2=w`,

\[
\Delta_z(hA(t^2),hB(t^2))
=h(z)h(\bar z)\Delta_w(A,B).
\]

**Verdict:** passed symbolically.

### B7. Deletion cost

Here `h` is real. If a nonreal lifted point `z_l` is a root, so is `bar z_l`. With pairwise-disjoint conjugate pairs, `e` deleted lower equations cost at least `2e` roots, so `2e<=deg h`.

**Verdict:** passed. This reality hypothesis must not be confused with the complex common factor in the later zero-flip argument.

### B8. Closing inequality

With `b=deg h`, `k=max(deg A,deg B)`,

\[
b+2k\le2N,\qquad 2e\le b.
\]

Thus `e<=N-k`. For `k<N`,

\[
2N-2-e\ge N+k-2\ge2k-1.
\]

For `k=N`, one has `b=e=0`.

**Verdict:** passed for every integer `N>=2`, `1<=k<=N` by exhaustive machine enumeration up to `N=512` and algebraically by the displayed inequalities.

### B9. Partial zero flips after real anchors

In the phase-retrieval step, the common factor `h` is complex. It may therefore delete one point per degree, not one conjugate pair per two degrees. The surviving count is

\[
2n-2-b\ge n+k-2.
\]

For `k<n`, this is at least `2k-1`; for `k=n`, no point is deleted. This is precisely why strong completion uses `2k-1` equations.

**Verdict:** passed.

### B10. Exceptional powers of two

If `n=2^v`, then

\[
\deg Gr(2,n+1)=C_{n-1}
\]

is odd. A complementary-dimensional real linear section cannot avoid the real locus. Therefore no secant separator of size `2n-2` exists. The known phase-retrieval theorem is stronger: `m_C(n+1)=4(n+1)-4`.

**Verdict:** consistent with `d=5,9,17,...` and with the project real-anchor obstruction.

## C. Attempted attacks and outcomes

1. **Could a first-block polynomial have degree `4N`?** No. Antisymmetry under `t -> -t` removes every even term, including degree `4N`.
2. **Could both reduced polynomials be odd without sharing a factor?** No. Every odd polynomial is divisible by `t`.
3. **Could one lifted point consume only one real root of `h`?** No. Real coefficients force the conjugate root.
4. **Could the strong conditions fail to be simultaneously generic?** Their bad loci are finitely many proper real-algebraic subsets. A finite union cannot fill the open separator chamber.
5. **Could a lower-degree zero flip have `U,V` dependent?** Then `u` is a scalar multiple of a real polynomial and the ambiguity is only global phase; it is excluded before applying Grassmannian conditions.
6. **Does the proof accidentally claim `m_C(d)=4d-5`?** No. It proves only existence with `4d-5` in nonexceptional dimensions. Exact minimality below `4d-5` remains separate.

## D. Current theorem status

The dyadic lifting and strong-completion argument is internally complete. The full classification should be entered into the project theorem registry only after an independent human audit of:

- Lemmas 2.1--2.3;
- the use of the right-angle even-dimensional theorem as the odd-core base;
- the CEHV special-dimension statement and indexing.

