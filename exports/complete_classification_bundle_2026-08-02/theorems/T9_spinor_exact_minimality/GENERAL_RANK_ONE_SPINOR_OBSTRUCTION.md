# 일반 rank-one 프레임의 half-spinor 정합성과 dyadic obstruction

**상태:** 완결 증명 원고 후보  
**대상:** 복소 위상복원, 임의 rank-one 측정벡터 프레임  
**핵심 결론:** 짝수 `d >= 4`에서 가상의 `(d, 4d-6)` phase-retrievable rank-one 프레임은
`CP^{d-2}` 위의 실제 half-spinor 번들 `S^+`를 만들며,

\[
[S^+]
=\Theta_d(\mu)
=2^{d-4}(1+\mu)^{d/2}(1+\mu/2)^{-d}
\quad\text{in }K^0(\mathbb{CP}^{d-2})\otimes\mathbb Q.
\]

여기서 `mu=[O(1)]-1`. 특히 `d-2=2^s`이면 최고차 계수가 반정수이므로 모순이다.
따라서 그러한 `(d,4d-6)` 프레임은 존재하지 않는다.

---

## 0. 정리와 적용 범위

측정벡터를 열로 모은

\[
A=(a_1,\ldots,a_m)\in\mathbb C^{d\times m}
\]

에 대해

\[
\Phi_A(x)
=\bigl(|a_1^\dagger x|^2,\ldots,|a_m^\dagger x|^2\bigr)
\]

라 하자. `A`가 **phase retrievable**이라는 것은

\[
\Phi_A(x)=\Phi_A(y)
\quad\Longrightarrow\quad
y=\omega x\quad(|\omega|=1)
\]

임을 뜻한다.

### 정리 A — 일반 rank-one spinor realization

`d >= 4`가 짝수이고 `m=4d-6`이라 하자. 임의의 phase-retrievable rank-one 프레임

\[
A=(a_1,\ldots,a_m)\in\mathbb C^{d\times m}
\]

가 존재한다고 가정한다. 그러면 다음이 성립한다.

1. `A`를 Parseval 정규화한 프레임 `B=(b_1,...,b_m)`의 임의의 비영 열 `b_j`에 대해
   
   \[
   H_j:=\{[x]\in\mathbb{CP}^{d-1}:b_j^\dagger x=0\}
   \cong\mathbb{CP}^{d-2}
   \]
   
   위에 방향지어진 실 rank `2d-6` 번들 `eta_j`가 존재한다.

2. `eta_j`는 spin이고
   
   \[
   e(\eta_j)=0.
   \]

3. `eta_j`의 실제 complex half-spinor 번들 `S^\pm(eta_j)`는
   
   \[
   \operatorname{rank}_{\mathbb C}S^\pm(\eta_j)=2^{d-4}
   \]
   
   이며, `L=O_{H_j}(1)`, `mu=[L]-1`로 두면
   
   \[
   [S^+(\eta_j)]=[S^-(\eta_j)]
   =2^{2d-4}L^{d/2}(1+L)^{-d}
   =\Theta_d(\mu)
   \]
   
   가 `K^0(H_j) tensor Q`에서 성립한다.

따라서 `Theta_d(mu)`는 실제 벡터번들의 `K`-class이므로

\[
K^0(\mathbb{CP}^{d-2})
\cong\mathbb Z[\mu]/(\mu^{d-1})
\]

의 정수 기저 `1,mu,...,mu^{d-2}`에 대한 모든 계수가 정수여야 한다.

### 따름정리 B — `d-2=2^s` obstruction

`s>=1`, `d=2^s+2`이면 `(d,4d-6)` phase-retrievable rank-one 프레임은 존재하지 않는다.

프로젝트의 완전분류 정리 T8과 기존 일반 하한

\[
m_{\mathbb C}(d)\ge 4d-2-2\alpha(d-1)
\]

을 결합하면, `alpha(2^s+1)=2`이므로

\[
\boxed{m_{\mathbb C}(2^s+2)=4d-5.}
\]

즉

\[
d=4,6,10,18,34,66,\ldots
\]

에서 정확한 최소 측정수는 각각 `4d-5`이다.

---

## 1. 가정의 정확한 스코프

정리 A의 “일반 프레임”은 다음 의미이다.

- 측정벡터 `a_j`는 `C^d`의 임의의 벡터이다.
- two-line, Vandermonde, orbit, equal-norm, genericity, full-spark, 선형독립 같은 가정을 쓰지 않는다.
- 중복된 측정방향이나 서로 다른 크기의 열도 허용된다.
- phase retrieval 자체가 비영 열들이 `C^d`를 span함을 강제한다.
- 영벡터 열이 있더라도 적어도 하나의 비영 열을 골라 논증한다.

반면 이 정리는 임의의 고랭크 PSD 관측

\[
x\longmapsto x^\dagger E_jx
\]

에 자동으로 적용되지 않는다. rank-one 가정은 아래 4절에서 정확히 쓰인다.

\[
E_j=b_jb_j^\dagger
\quad\Longrightarrow\quad
\rho_j^{-1}(0)=\mathbb P(\ker b_j^\dagger)\cong\mathbb{CP}^{d-2}
\]

이고, 그 영집합 위에서 `d rho_j`가 `TH_j`뿐 아니라
`T CP^{d-1}` 전체에 대해 소멸한다. 일반 PSD `E_j`에서는 영집합의 차원과
이 임계성질이 모두 달라질 수 있다.

---

## 2. Parseval 정규화

프레임 연산자를

\[
S:=\sum_{j=1}^m a_ja_j^\dagger
\]

라 하자. `A`가 phase retrievable이면 `a_j`들은 `C^d`를 span한다. 실제로 span하지 않으면
`0 != v`이면서 모든 `a_j^dagger v=0`인 `v`가 존재하여 `Phi_A(v)=Phi_A(0)`가 된다.
따라서 `S`는 양의 정부호이다.

\[
b_j:=S^{-1/2}a_j
\]

로 놓으면

\[
\sum_{j=1}^m b_jb_j^\dagger=I_d.
\]

또한

\[
|b_j^\dagger x|^2=|a_j^\dagger S^{-1/2}x|^2
\]

이므로 가역변환 `x -> S^{-1/2}x`에 의해 phase retrieval은 보존된다.
이하 `B=(b_1,...,b_m)`가 Parseval이고 phase retrievable이라고 가정한다.

### 보조정리 2.1 — rank-two kernel criterion의 필요한 방향


\[
\mathcal L_B(Q)_j:=\operatorname{tr}(b_jb_j^\dagger Q)
\]

라 하자. `B`가 phase retrievable이면

\[
\ker\mathcal L_B\cap\{Q\in\operatorname{Herm}(d):\operatorname{rank}Q\le2\}
=\{0\}.
\]

실제로 비영 `Q`가 이 교집합에 있다고 하자. `Q`가 indefinite이면 spectral decomposition으로

\[
Q=xx^\dagger-yy^\dagger
\]

꼴로 쓸 수 있고, `L_B(Q)=0`은 `Phi_B(x)=Phi_B(y)`를 뜻한다. 양·음 고유공간이
직교하므로 `x`와 `y`는 전역위상으로 같을 수 없어 phase retrieval에 모순이다.

`Q`가 positive semidefinite이면 Parseval identity로

\[
0=\sum_j\mathcal L_B(Q)_j
=\operatorname{tr}\!\left(\sum_jb_jb_j^\dagger Q\right)
=\operatorname{tr}Q,
\]

따라서 `Q=0`; negative semidefinite인 경우도 `-Q`에 같은 논증을 적용한다.
그러므로 비영 rank-at-most-two kernel 원소는 없다.

---

## 3. projective intensity map은 매끄러운 embedding이다

`M:=CP^{d-1}`라 놓고 `[x] in M`에 대해 `||x||=1`인 대표자를 택한다. Parseval 좌표

\[
\rho_j([x]):=|b_j^\dagger x|^2
\]

는 전역위상에 무관하며

\[
\sum_{j=1}^m\rho_j([x])=1.
\]

다음 공간을 둔다.

\[
E_0:=\left\{u\in\mathbb R^m:\sum_{j=1}^m u_j=0\right\}
\cong\mathbb R^{m-1}.
\]

중심화된 projective intensity map을

\[
G:M\longrightarrow E_0,
\qquad
G([x]):=(\rho_1([x]),\ldots,\rho_m([x]))-\frac1m\mathbf 1
\]

로 정의한다.

### 보조정리 3.1 — injectivity

`G([x])=G([y])`이면 모든 intensity가 같고, `B`의 phase retrieval에 의해
`y=omega x`이다. 따라서 `[x]=[y]`이고 `G`는 injective이다.

### 보조정리 3.2 — immersion

`[x] in M`에서 수평 tangent vector를

\[
z\in x^\perp_{\mathbb C},
\qquad x^\dagger z=0
\]

로 나타내자. 대응하는 Hermitian 행렬

\[
X:=xz^\dagger+zx^\dagger
\]

는 rank가 2 이하이고

\[
d\rho_j|_{[x]}(z)
=2\operatorname{Re}\bigl((b_j^\dagger x)^*(b_j^\dagger z)\bigr)
=\operatorname{tr}(b_jb_j^\dagger X).
\]

따라서 `dG(z)=0`이면

\[
\mathcal L_B(X)=0,
\qquad
\mathcal L_B(Q)_j:=\operatorname{tr}(b_jb_j^\dagger Q).
\]

phase retrieval의 rank-two kernel criterion에 의해

\[
\ker\mathcal L_B\cap\{Q\in\operatorname{Herm}(d):\operatorname{rank}Q\le2\}
=\{0\},
\]

이므로 `X=0`. 한편 `||x||=1`, `x^dagger z=0`에서

\[
Xx=x(z^\dagger x)+z(x^\dagger x)=z.
\]

따라서 `z=0`이고 `dG`는 injective이다.

### 결론

`M`은 compact이고 `E_0`은 Hausdorff이므로 injective immersion `G`는 smooth embedding이다.
차원은

\[
\dim_{\mathbb R}M=2d-2,
\qquad
\dim_{\mathbb R}E_0=m-1=4d-7.
\]

따라서 normal bundle `nu -> M`의 rank는

\[
\operatorname{rank}_{\mathbb R}\nu
=(4d-7)-(2d-2)=2d-5.
\]

`M`의 complex orientation과 `E_0`의 Euclidean orientation으로 `nu`를 방향짓는다.

---

## 4. rank-one 좌표가 만드는 상수 normal line

비영 `b_j` 하나를 고정하고

\[
H:=H_j
=\{[x]\in M:b_j^\dagger x=0\}
\cong\mathbb{CP}^{d-2}
\]

라 하자. 이는 비영 복소 선형함수의 kernel을 projectivize한 hyperplane이다.

표준기저 `e_j in R^m`에 대해

\[
\gamma:=e_j-\frac1m\mathbf1\in E_0
\]

를 둔다. `[x] in H`이면 `b_j^dagger x=0`이므로 모든 `v in T_[x]M`에 대해

\[
d\rho_j|_{[x]}(v)=0.
\]

여기서 중요한 점은 `v`가 `TH`에 속할 필요가 없다는 것이다. 또한
`sum_k d rho_k=0`이므로

\[
\langle\gamma,dG(v)\rangle
=d\rho_j(v)-\frac1m\sum_{k=1}^m d\rho_k(v)=0.
\]

따라서 `gamma`는 `H` 위에서 `nu`의 nowhere-zero constant section이다. 실제로

\[
\|\gamma\|^2=1-\frac1m>0.
\]

그 직교여공간을 `eta`라 두면

\[
\boxed{\nu|_H\cong\underline{\mathbb R}\oplus\eta,}
\qquad
\operatorname{rank}_{\mathbb R}\eta=2d-6.
\]

`nu`와 상수 line의 방향으로 `eta`를 방향짓는다.

이 단계까지가 Huang의 `d=4` normal-section 구조의 차원독립적 일반화이다.
고차원 spinor 논증에는 다음 절의 추가 기하가 결정적이다.

---

## 5. affine touching hyperplane과 `e(eta)=0`

`[x] in H`에서는 `rho_j([x])=0`이고 `sum rho_k=1`이므로

\[
\langle\gamma,G([x])\rangle=-\frac1m.
\]

따라서 `G(H)` 전체는 affine hyperplane

\[
\Pi:=\left\{y\in E_0:\langle\gamma,y\rangle=-\frac1m\right\}
\cong\mathbb R^{m-2}=\mathbb R^{4d-8}
\]

안에 놓인다. 더욱이 4절에서 `dG(T M|_H) subset gamma^perp=T Pi`를 보였으므로
`M`은 `H`를 따라 `Pi`에 접한다.

`H hookrightarrow Pi`의 normal bundle을

\[
\xi:=N_{H/\Pi}
\]

라 하자. rank 계산은

\[
\operatorname{rank}\xi
=(4d-8)-(2d-4)=2d-4
=\dim_{\mathbb R}H.
\]

한 점에서 `TH subset TM|_H subset TPi`이므로 quotient bundle의 exact sequence

\[
0\longrightarrow N_{H/M}
\longrightarrow \xi
\longrightarrow \eta
\longrightarrow0
\]

를 얻는다. Euclidean metric으로 split하면

\[
\boxed{\xi\cong N_{H/M}\oplus\eta.}
\]

hyperplane inclusion의 complex normal line은

\[
N_{H/M}\cong\mathcal O_H(1)_{\mathbb R}.
\]

`h:=c_1(O_H(1))`라 두면

\[
e(N_{H/M})=h.
\]

### 보조정리 5.1 — Euclidean middle-normal Euler class의 소멸

`i:H^{2d-4} hookrightarrow Pi^{4d-8}`는 compact oriented submanifold의 embedding이고
`rank xi=dim H=2d-4`이다. compact-support Gysin map은

\[
i_!:H^0(H;\mathbb Z)
\longrightarrow H_c^{2d-4}(\Pi;\mathbb Z).
\]

그런데 `Pi cong R^{4d-8}`이므로 compact-support cohomology는 top degree에서만 비영이고

\[
H_c^{2d-4}(\Pi;\mathbb Z)=0.
\]

따라서 `i_!(1)=0`. self-intersection formula

\[
i^*i_!(1)=e(\xi)
\]

에 의해

\[
\boxed{e(\xi)=0.}
\]

### 독립 재서술 — intersection number 경로

`Pi`를 one-point compactification하면 `S^{4d-8}`이다. 중간차원 homology

\[
H_{2d-4}(S^{4d-8};\mathbb Z)=0
\]

이므로 `i_*[H]=0`. normal 방향의 generic push-off와 원래 `H`의 intersection number는
`<e(xi),[H]>`인 동시에 self-intersection `i_*[H] dot i_*[H]=0`이다.
`H^{2d-4}(H;Z)=Z`이므로 이 pairing의 소멸은 다시 `e(xi)=0`을 준다.

### `eta`의 Euler class

Whitney product formula에서

\[
0=e(\xi)
=e(N_{H/M})e(\eta)
=h\,e(\eta).
\]

한편

\[
H^*(H;\mathbb Z)
=\mathbb Z[h]/(h^{d-1})
\]

이고 `e(eta)`의 degree는 `2d-6`, 따라서 어떤 `k in Z`에 대해

\[
e(\eta)=k h^{d-3}.
\]

그러므로

\[
0=h e(\eta)=k h^{d-2}.
\]

`h^{d-2}`는 `H^{2d-4}(H;Z)`의 generator이므로 `k=0`. 즉

\[
\boxed{e(\eta)=0.}
\]

이다.

---

## 6. `eta`는 spin이다

`E:=TM|_H`라 쓰자. ambient Euclidean embedding의 stable tangent-normal relation과
4절의 splitting은

\[
E\oplus\underline{\mathbb R}\oplus\eta
\cong\underline{\mathbb R}^{4d-7}
\]

을 준다. 모든 번들은 방향지어져 있으므로

\[
w_2(\eta)=w_2(E).
\]

Euler sequence

\[
0\longrightarrow\mathcal O
\longrightarrow\mathcal O(1)^{\oplus d}
\longrightarrow T^{1,0}\mathbb{CP}^{d-1}
\longrightarrow0
\]

에서

\[
c_1(T^{1,0}\mathbb{CP}^{d-1})=d h.
\]

복소번들의 underlying real bundle에 대해 `w_2=c_1 mod 2`이므로

\[
w_2(E)=d h\pmod2=0
\]

이다. 여기서 `d`가 짝수라는 가정이 정확히 쓰인다. 따라서

\[
\boxed{w_2(\eta)=0,}
\]

즉 `eta`는 spin이다.

`H=CP^{d-2}`는 simply connected이므로

\[
H^1(H;\mathbb Z/2)=0.
\]

따라서 관련 spin structure들은 유일하다. 이후의 stable isomorphism에서 숨은
`Z/2` flat twist가 발생하지 않는다.

---

## 7. 두 half-spinor class가 같다

`eta`의 실 rank를 `2r`이라 두면

\[
r=d-3.
\]

복소 half-spinor bundles를 `S^+(eta)`, `S^-(eta)`라 하자. splitting principle에서
`eta`의 formal roots를 `+/- x_1,...,+/- x_r`로 쓰면

\[
\operatorname{ch}(S^+)-\operatorname{ch}(S^-)
=\prod_{q=1}^r\left(e^{x_q/2}-e^{-x_q/2}\right).
\]

우변은

\[
\left(\prod_{q=1}^r x_q\right)
\prod_{q=1}^r\frac{2\sinh(x_q/2)}{x_q}
=e(\eta)\cdot U(p_1(\eta),p_2(\eta),\ldots)
\]

의 꼴이다. 5절에서 `e(eta)=0`이므로

\[
\operatorname{ch}(S^+)-\operatorname{ch}(S^-)=0.
\]

또한

\[
K^0(H)\cong\mathbb Z[\mu]/(\mu^{d-1})
\]

는 free abelian group이므로 torsion이 없다. Chern character가 rationalization 후 injective이므로

\[
\boxed{[S^+(\eta)]=[S^-(\eta)]\quad\text{in }K^0(H).}
\]

특히 plus/minus labeling의 선택은 최종 class에 영향을 주지 않는다.

---

## 8. total spinor class 계산

이 절의 등식은 우선 `K^0(H) tensor Q`에서 계산한다. 마지막에 실제 half-spinor가
integral `K`-class라는 사실을 사용한다.

\[
\Sigma(V):=S^+(V)\oplus S^-(V)
\]

를 짝수 rank spin bundle `V`의 total complex spinor bundle이라 쓰자.

### 8.1 `Sigma(E)`

`L:=O_H(1)`라 하자. Euler sequence를 realification하면 stable isomorphism

\[
E\oplus\underline{\mathbb R}^2
\cong (L_{\mathbb R})^{\oplus d}
\]

을 얻는다.

복소 rank `d` bundle `W=L^{\oplus d}`의 determinant는 `L^d`이고, `d`가 짝수이므로
square root `L^{d/2}`가 존재한다. underlying real spin bundle의 total spinor class는

\[
[\Sigma(W_{\mathbb R})]
=(\det W)^{-1/2}\sum_{q=0}^d[\Lambda^qW]
=L^{-d/2}(1+L)^d.
\]

한편 trivial oriented 2-plane의 total spinor는 trivial rank 2 bundle이므로

\[
[\Sigma(E\oplus\mathbb R^2)]
=2[\Sigma(E)].
\]

따라서

\[
\boxed{2[\Sigma(E)]=L^{-d/2}(1+L)^d.}
\]

### 8.2 `Sigma(eta)`

6절의 stable trivialization에 trivial line 하나를 더하면

\[
E\oplus\eta\oplus\underline{\mathbb R}^2
\cong\underline{\mathbb R}^{4d-6}.
\]

spinor multiplicativity를 적용하면

\[
2[\Sigma(E)][\Sigma(\eta)]
=2^{2d-3},
\]

왜냐하면 real rank `4d-6=2(2d-3)`인 trivial bundle의 total spinor rank가
`2^{2d-3}`이기 때문이다. 즉

\[
[\Sigma(E)][\Sigma(\eta)]=2^{2d-4}.
\]

8.1의 식을 대입하고 rational `K`-ring에서 역을 취하면

\[
\begin{aligned}
[\Sigma(\eta)]
&=2^{2d-4}[\Sigma(E)]^{-1}\\
&=2^{2d-3}L^{d/2}(1+L)^{-d}.
\end{aligned}
\]

7절에서 두 half가 같은 class이므로

\[
\boxed{
[S^+(\eta)]=[S^-(\eta)]
=2^{2d-4}L^{d/2}(1+L)^{-d}.
}
\]

상수항을 `L=1`에서 평가하면

\[
2^{2d-4}\,2^{-d}=2^{d-4},
\]

이는 실제 half-spinor rank `2^{r-1}=2^{d-4}`와 일치한다.

### 8.3 `mu` 좌표

\[
\mu:=L-1,
\qquad
L=1+\mu,
\qquad
1+L=2+\mu=2(1+\mu/2).
\]

따라서

\[
\boxed{
[S^+(\eta)]
=2^{d-4}(1+\mu)^{d/2}(1+\mu/2)^{-d}
=: \Theta_d(\mu)
\pmod{\mu^{d-1}}.
}
\]

이것이 기존 `verify_spinor_obstruction.py`가 검사하던 식의 기하적 출처이다.

---

## 9. `d-2=2^s`일 때 최고계수는 반정수

\[
n:=d-2.
\]

`d`는 짝수이므로 `n`도 짝수이다. binomial expansion으로

\[
\Theta_d(\mu)
=2^{d-4}
\left(\sum_{a=0}^{d/2}\binom{d/2}{a}\mu^a\right)
\left(\sum_{b\ge0}(-1)^b\binom{d+b-1}{b}\frac{\mu^b}{2^b}\right).
\]

최고차 `mu^n`의 계수 `c_n`에서 `b=n-a`이므로

\[
c_n
=\sum_{a=0}^{d/2}
2^{a-2}(-1)^{n-a}
\binom{d/2}{a}
\binom{2d-a-3}{d-2-a}.
\]

`a>=2`인 모든 항은 정수이다. 비정수 가능성이 있는 `a=0,1` 두 항의 합은

\[
\frac{A-dB}{4},
\qquad
A:=\binom{2n+1}{n},
\qquad
B:=\binom{2n}{n-1}.
\]

이제 `n=2^s`라 하자. 중앙이항계수

\[
C:=\binom{2n}{n}
\]

에 대해 Kummer의 정리, 또는 Legendre 공식으로

\[
\nu_2(C)=1
\]

이다. 또한

\[
A=\frac{2n+1}{n+1}C,
\qquad
B=\frac{n}{n+1}C.
\]

`n+1`과 `2n+1`은 홀수이므로

\[
\nu_2(A)=1.
\]

반면

\[
\nu_2(B)=s+1.
\]

`s=1`이면 `nu_2(dB)=4`; `s>=2`이면 `nu_2(d)=1`이므로

\[
\nu_2(dB)=s+2\ge4.
\]

따라서

\[
\nu_2(A-dB)=1,
\]

즉 `(A-dB)/4`는 정확히 denominator 2를 갖는다. 나머지 `a>=2` 항들이 정수이므로

\[
\boxed{c_n\in\mathbb Z+\tfrac12.}
\]

그러나 실제 vector bundle `S^+(eta)`의 class는

\[
K^0(\mathbb{CP}^{n})
=\mathbb Z\{1,\mu,\ldots,\mu^n\}
\]

에 속하므로 모든 좌표가 정수여야 한다. 모순이다.

따라서

\[
\boxed{
\text{짝수 }d\ge4,\ d-2=2^s
\Longrightarrow
(d,4d-6)\text{ rank-one PR frame은 존재하지 않는다.}
}
\]

---

## 10. 정확한 최소값 귀결

`s>=1`, `d=2^s+2`이면 binary digit sum은

\[
\alpha(d-1)=\alpha(2^s+1)=2.
\]

기존 일반 lower bound는

\[
m_{\mathbb C}(d)
\ge4d-2-2\alpha(d-1)
=4d-6.
\]

9절은 equality `m=4d-6`을 배제하므로

\[
m_{\mathbb C}(d)\ge4d-5.
\]

한편 프로젝트 등재 정리 T8은 `d-1 != 2^k`인 정확한 경우에 `4d-5` 측정의 존재를 준다.
`2^s+1`은 2의 거듭제곱이 아니므로

\[
m_{\mathbb C}(d)\le4d-5.
\]

따라서

\[
\boxed{m_{\mathbb C}(2^s+2)=4(2^s+2)-5.}
\]

---

## 11. `d=4`와 Huang의 논증과의 관계

`d=4`, `m=10`이면

\[
M=\mathbb{CP}^3,
\quad
H=\mathbb{CP}^2,
\quad
\operatorname{rank}\nu=3,
\quad
\operatorname{rank}\eta=2.
\]

Huang의 논증은 `nu|_H=R+eta`와

\[
p_1(\eta)=e(\eta)^2
\]

를 사용하여 `k^2=-4` 모순을 얻는다. 본 원고는 동일한 rank-one normal section을
모든 짝수 차원으로 확장하되, 추가로 `G(H) subset Pi`와
middle-dimensional Euclidean normal bundle `xi=N_{H/Pi}`를 사용하여

\[
e(\eta)=0
\]

을 먼저 강제한다. 이 Euler 소멸이 두 half-spinor `K`-class를 같게 만드는 연결고리이다.

`d=4`에서는 본 식이

\[
\Theta_4(\mu)
=(1+\mu)^2(1+\mu/2)^{-4}
=1-\frac12\mu^2
\pmod{\mu^3}
\]

를 주어 즉시 nonintegrality contradiction을 낸다. 따라서 Huang의 결과를 재현하면서
고차원 dyadic family로 일반화한다.

---

## 12. 가정별 사용 위치

| 가정 | 사용 위치 | 제거 가능성 |
|---|---|---|
| phase retrieval | `G`의 injectivity와 rank-two kernel criterion에 의한 immersion | 핵심 |
| rank-one `b_jb_j^dagger` | `H_j cong CP^{d-2}` 및 `d rho_j=0` on all `TM|_H` | 핵심; 일반 PSD에는 자동 확장 불가 |
| Parseval | `sum rho_j=1`, 따라서 `G:M->E_0`와 constant normal `gamma` | 일반 프레임에서 가역 정규화 가능 |
| `m=4d-6` | `rank eta=2d-6`, `rank xi=dim H`인 middle-dimensional equality | 핵심 경계값 |
| `d` 짝수 | `w_2(E)=dh=0`, determinant square root `L^{d/2}` | spinor realization에 핵심 |
| `d-2=2^s` | 최고 `K`-계수의 2-adic half-integrality | obstruction의 무한 부분가족 |
| genericity/구조화 아키텍처 | 사용하지 않음 | 불필요 |

---

## 13. 독립 재검증 경로

이 패키지는 다음 두 층의 재검증을 제공한다.

1. **기하 감사:** `PROOF_AUDIT.md`
   - normal-section 경로
   - affine hyperplane containment
   - `e(xi)=0`의 Gysin 경로와 self-intersection 경로
   - spin 및 half-spinor class 계산의 rank/degree 추적

2. **exact 산술 감사:**
   - `verify_spinor_obstruction_exact.py`
     - direct `mu`-series
     - stable-spinor `K`-theory inversion
     - Chern-character `cosh` 경로
   - `audit_top_coefficient_2adic.py`
     - 별도 구현의 Legendre/Kummer valuation과 최고계수 분수부 검증

두 스크립트는 부동소수점 없이 Python 표준 라이브러리의 `Fraction`과 정수 산술만 사용한다.


---

## 14. 참고문헌

1. M. Huang, *Phase Retrieval in `C^4` Requires Exactly Eleven Measurements*,
   arXiv:2607.27719v1, 2026.
2. Y. Wang and Z. Xu, *Generalized phase retrieval: measurement number, matrix recovery and beyond*,
   Applied and Computational Harmonic Analysis **47** (2019), 423–446; arXiv:1605.08034.
3. J. Milnor and J. Stasheff, *Characteristic Classes*, Princeton University Press, 1974.
4. H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989.
5. M. F. Atiyah, *K-Theory*, W. A. Benjamin, 1967.
