# A rank-one half-spinor obstruction at $m=4d-6$

This section is written as a paper-ready insertion. Throughout, measurement vectors are
columns and

\[
\Phi_A(x)_j=|a_j^\dagger x|^2.
\]

## Theorem

Let \(d\ge 4\) be even and put \(m=4d-6\). There is no phase-retrievable family of \(m\)
rank-one intensity measurements in \(\mathbb C^d\) whenever \(d-2\) is a power of two.
More precisely, a hypothetical phase-retrievable family would produce an oriented spin
bundle

\[
\eta\longrightarrow H\cong\mathbb{CP}^{d-2},
\qquad
\operatorname{rank}_{\mathbb R}\eta=2d-6,
\]

whose half-spinor bundles satisfy

\[
[S^+(\eta)]=[S^-(\eta)]
=2^{d-4}(1+\mu)^{d/2}(1+\mu/2)^{-d}
\]

in \(K^0(H)\otimes\mathbb Q\), where \(\mu=[\mathcal O_H(1)]-1\). If \(d-2=2^s\), the coefficient of
\(\mu^{d-2}\) on the right is a half-integer, contradicting the integrality of the left-hand
side.

## Proof

Assume that \(A=(a_1,\ldots,a_m)\) is phase retrievable. Its frame operator is positive
definite, so an invertible change of variables reduces us to a Parseval frame
\(B=(b_1,\ldots,b_m)\):

\[
\sum_{j=1}^m b_jb_j^\dagger=I_d.
\]

For a unit representative \(x\) of \([x]\in M:=\mathbb{CP}^{d-1}\), define

\[
\rho_j([x])=|b_j^\dagger x|^2,
\qquad
G([x])=(\rho_1([x]),\ldots,\rho_m([x]))-\frac1m\mathbf1.
\]

Then \(G\) takes values in

\[
E_0=\{u\in\mathbb R^m:\textstyle\sum_j u_j=0\}\cong\mathbb R^{m-1}.
\]

Phase retrieval makes \(G\) injective. It is also an immersion. Indeed, identify a tangent
vector at \([x]\) with \(z\in x^\perp_{\mathbb C}\) and put

\[
X=xz^\dagger+zx^\dagger.
\]

Then \(\operatorname{rank}X\le 2\) and

\[
d\rho_j(z)=\operatorname{tr}(b_jb_j^\dagger X).
\]

If \(dG(z)=0\), then \(X\) belongs to the kernel of the lifted measurement map. The usual
rank-two kernel criterion for phase retrieval gives \(X=0\); since \(Xx=z\), we get \(z=0\).
Compactness of \(M\) now implies that

\[
G:M\hookrightarrow E_0\cong\mathbb R^{4d-7}
\]

is a smooth embedding. Let \(\nu\) be its oriented normal bundle, of real rank \(2d-5\).

Choose an index \(j\) with \(b_j\ne0\) and set

\[
H=\{[x]\in M:b_j^\dagger x=0\}\cong\mathbb{CP}^{d-2},
\qquad
\gamma=e_j-\frac1m\mathbf1\in E_0.
\]

For \([x]\in H\), the rank-one form of the coordinate gives

\[
d\rho_j|_{[x]}(v)=0
\]

for every \(v\in T_{[x]}M\), not only for \(v\in T_{[x]}H\). Since \(\sum_k d\rho_k=0\),

\[
\langle\gamma,dG(v)\rangle=0.
\]

Thus \(\gamma\) is a nowhere-zero constant section of \(\nu|_H\), and

\[
\nu|_H\cong\underline{\mathbb R}\oplus\eta
\]

for an oriented real bundle \(\eta\) of rank \(2d-6\).

The key additional observation is that \(G(H)\) lies in the affine hyperplane

\[
\Pi=\{y\in E_0:\langle\gamma,y\rangle=-1/m\}
\cong\mathbb R^{4d-8}.
\]

Moreover \(dG(TM|_H)\subset T\Pi\). Let \(\xi=N_{H/\Pi}\). From

\[
TH\subset TM|_H\subset T\Pi
\]

we obtain an exact sequence

\[
0\longrightarrow N_{H/M}\longrightarrow\xi\longrightarrow\eta\longrightarrow0,
\]

hence

\[
\xi\cong N_{H/M}\oplus\eta.
\]

Here

\[
\operatorname{rank}\xi=(4d-8)-(2d-4)=2d-4=\dim_{\mathbb R}H.
\]

Because \(H\) is compact and \(\Pi\) is Euclidean, the compact-support Gysin map

\[
i_!:H^0(H;\mathbb Z)\longrightarrow H_c^{2d-4}(\Pi;\mathbb Z)
\]

vanishes: the target is zero. The self-intersection formula therefore yields

\[
e(\xi)=i^*i_!(1)=0.
\]

The complex normal line of the hyperplane \(H\subset M\) is \(\mathcal O_H(1)\). Writing
\(h=c_1(\mathcal O_H(1))\), we obtain

\[
0=e(\xi)=h e(\eta).
\]

Since \(e(\eta)\) has degree \(2d-6\), it is of the form \(k h^{d-3}\). As \(h^{d-2}\)
generates the top cohomology of \(H\), it follows that

\[
e(\eta)=0. \tag{1}
\]

Put \(E=TM|_H\). The stable tangent-normal relation reads

\[
E\oplus\underline{\mathbb R}\oplus\eta
\cong\underline{\mathbb R}^{4d-7}.
\]

The Euler sequence gives \(c_1(E)=dh\), hence

\[
w_2(\eta)=w_2(E)=d h\pmod2=0.
\]

Thus \(\eta\) is spin. Since \(H\) is simply connected, all spin structures involved below are
unique.

Let \(S^\pm(\eta)\) denote the complex half-spinor bundles. Under the splitting principle,

\[
\operatorname{ch}(S^+)-\operatorname{ch}(S^-)
=\prod_q(e^{x_q/2}-e^{-x_q/2})
=e(\eta)\prod_q\frac{2\sinh(x_q/2)}{x_q}.
\]

Equation (1), together with the torsion-freeness of \(K^0(\mathbb{CP}^{d-2})\), gives

\[
[S^+(\eta)]=[S^-(\eta)]. \tag{2}
\]

Let \(L=\mathcal O_H(1)\) and let \(\Sigma(V)=S^+(V)\oplus S^-(V)\) denote the total spinor class.
Realifying the Euler sequence gives

\[
E\oplus\underline{\mathbb R}^2\cong(L_{\mathbb R})^{\oplus d}.
\]

Since \(d\) is even, the determinant of \(L^{\oplus d}\) has the square root \(L^{d/2}\), and

\[
2[\Sigma(E)]=L^{-d/2}(1+L)^d. \tag{3}
\]

Adding one trivial line to the stable tangent-normal relation gives

\[
E\oplus\eta\oplus\underline{\mathbb R}^2
\cong\underline{\mathbb R}^{4d-6}.
\]

Spinor multiplicativity therefore gives

\[
2[\Sigma(E)][\Sigma(\eta)]=2^{2d-3}. \tag{4}
\]

Combining (2)--(4) in rational \(K\)-theory yields

\[
[S^+(\eta)]
=2^{2d-4}L^{d/2}(1+L)^{-d}.
\]

With \(\mu=L-1\), this becomes

\[
[S^+(\eta)]
=2^{d-4}(1+\mu)^{d/2}(1+\mu/2)^{-d}
=: \Theta_d(\mu)
\pmod{\mu^{d-1}}. \tag{5}
\]

Finally let \(n=d-2=2^s\). In the coefficient of \(\mu^n\) in (5), all summands indexed by
\(a\ge2\) are integers. The two remaining summands have sum

\[
\frac{A-dB}{4},
\qquad
A=\binom{2n+1}{n},
\qquad
B=\binom{2n}{n-1}.
\]

Writing \(C=\binom{2n}{n}\), one has

\[
A=\frac{2n+1}{n+1}C,
\qquad
B=\frac{n}{n+1}C.
\]

Kummer's theorem gives \(\nu_2(C)=1\); consequently \(\nu_2(A)=1\), whereas
\(\nu_2(dB)\ge4\). Hence \(\nu_2(A-dB)=1\), and \((A-dB)/4\) has denominator exactly two.
Thus the top coefficient of \(\Theta_d\) is a half-integer.

But

\[
K^0(\mathbb{CP}^{d-2})
\cong\mathbb Z[\mu]/(\mu^{d-1})
\]

is free over \(\mathbb Z\) with basis \(1,\mu,\ldots,\mu^{d-2}\). Equation (5) cannot be the class of an
actual vector bundle. This contradiction proves the theorem. \(\square\)

## Scope remark

No genericity or structured-frame hypothesis occurs in the proof. The argument applies to
an arbitrary list of rank-one measurement vectors. Rank one is used precisely in the
hyperplane-criticality statement

\[
\rho_j^{-1}(0)\cong\mathbb{CP}^{d-2},
\qquad
d\rho_j|_{TM|_H}=0.
\]

The argument therefore does not automatically extend to general higher-rank positive
semidefinite observables.
