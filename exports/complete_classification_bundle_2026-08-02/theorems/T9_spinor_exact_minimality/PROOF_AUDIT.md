# Proof audit — general rank-one half-spinor obstruction

## 1. 판정

**판정: 기하 단계는 일반 rank-one 프레임에 대해 성립한다.**

필요한 핵심 보강은 다음 한 줄이다.

> rank-one hyperplane `H`의 영상은 constant normal `gamma`에 수직인 affine hyperplane
> `Pi cong R^{4d-8}` 안에 놓이며, `H`는 그 안에서 middle-dimensional submanifold이다.
> 따라서 `xi=N_{H/Pi}`의 Euler class가 0이고,
> `xi cong O(1)_R + eta`에서 `h e(eta)=0`, hence `e(eta)=0`이다.

이 보강 없이 `nu|_H=R+eta`만으로는 고차원에서 두 half-spinor class의 equality가 나오지 않는다.

---

## 2. 객체와 rank 장부

가정: `d` even, `m=4d-6`.

| 객체 | 실차원/rank |
|---|---:|
| `M=CP^{d-1}` | `2d-2` |
| `E0={sum u_j=0}` | `m-1=4d-7` |
| `nu=N_{M/E0}` | `2d-5` |
| `H=CP^{d-2}` | `2d-4` |
| constant normal line `R gamma` | `1` |
| `eta` in `nu|H=R+eta` | `2d-6` |
| `Pi=gamma^perp` affine | `m-2=4d-8` |
| `xi=N_{H/Pi}` | `(4d-8)-(2d-4)=2d-4=dim H` |
| `N_{H/M}=O(1)_R` | `2` |
| `eta` from quotient | `(2d-4)-2=2d-6` |
| `S^pm(eta)` complex rank | `2^{d-4}` |

모든 equality가 정확히 맞는다. 특히 `m=4d-6`이 `rank xi=dim H`를 만드는 유일한 경계값이다.

---

## 3. 국소 선형대수 감사

### 3.1 immersion

수평 tangent `z in x^perp_C`에 대해

\[
X=xz^\dagger+zx^\dagger
\]

는 Hermitian, rank at most 2이고

\[
drho_j(z)=tr(b_jb_j^\dagger X).
\]

`dG(z)=0`이면 `X in ker L_B`. phase retrieval의 rank-two kernel criterion으로 `X=0`.
그리고 `Xx=z`, 따라서 `z=0`.

**공격 시도:** centered map에서 한 coordinate가 사라지는가?  
**해소:** `dG=dF`이고 `dF(z)`는 이미 `sum_j drho_j=0`이므로 `E0`에 놓인다.
따라서 `dG=0` iff 모든 `drho_j=0`이다.

### 3.2 constant normal

`x in H_j`이면 `b_j^dagger x=0`, 따라서 임의의 ambient projective tangent `z`에 대해

\[
drho_j(z)=2 Re((b_j^dagger x)^*(b_j^dagger z))=0.
\]

`gamma=e_j-(1/m)1`에 대해

\[
<gamma,dG(z)>=drho_j(z)-(1/m)sum_k drho_k(z)=0.
\]

**공격 시도:** `drho_j`가 `TH`에서만 0일 수 있는가?  
**해소:** rank-one square의 첫 factor `b_j^dagger x`가 0이므로 `TM|H` 전체에서 0이다.
이것이 rank-one의 정확한 역할이다.

---

## 4. `e(eta)=0` 감사

### 4.1 affine containment

`x in H`에서 `rho_j=0`, `sum rho=1`이므로

\[
<gamma,G(x)>=-1/m.
\]

따라서 `G(H) subset Pi`. 미분하면 `dG(TH) subset TPi`; 더 강하게 constant-normal 계산으로
`dG(TM|H) subset TPi`.

### 4.2 quotient exact sequence

점별 flag

\[
TH\subset TM|_H\subset TPi
\]

에서

\[
0 -> TM|_H/TH -> TPi/TH -> TPi/TM|_H -> 0.
\]

각 항은 순서대로

\[
N_{H/M},\quad xi=N_{H/Pi},\quad eta
\]

이다. 따라서 `xi cong N_{H/M}+eta`.

### 4.3 Euler 소멸 경로 A — compact-support Gysin

`i:H^n -> R^{2n}`에서 `n=2d-4>0`. Gysin target은

\[
H_c^n(R^{2n};Z)=0.
\]

따라서 `i_!(1)=0`; self-intersection formula로 `e(xi)=i^*i_!(1)=0`.

### 4.4 Euler 소멸 경로 B — homological self-intersection

one-point compactification `R^{2n} subset S^{2n}`에서

\[
H_n(S^{2n};Z)=0.
\]

따라서 `[H]`의 pushforward는 0이고 self-intersection number도 0. 이는
`<e(xi),[H]>`와 같다. `H^n(H;Z)=Z`이므로 `e(xi)=0`.

### 4.5 cancellation

`N_{H/M}=O(1)_R`이므로 `e(N)=h`. 또 `e(eta)=k h^{d-3}`. 따라서

\[
0=e(xi)=h e(eta)=k h^{d-2}.
\]

`h^{d-2}`가 top generator라서 `k=0`.

**공격 시도:** `h`가 zero divisor이므로 cancellation이 불가능하지 않은가?  
**해소:** 일반 degree에서는 그렇지만 `e(eta)`는 정확히 degree `2d-6`, 즉 `k h^{d-3}` 한 항뿐이다.
`h:k h^{d-3}->k h^{d-2}`는 이 degree에서 injective이다.

---

## 5. spin 감사

`E=TM|H`. stable relation은

\[
E+R+eta=R^{4d-7}.
\]

방향지어진 bundle이므로 degree 2 Whitney formula에서

\[
w_2(eta)=w_2(E).
\]

Euler sequence로 `c1(E)=d h`, 따라서 `w2(E)=d h mod2=0` for even `d`.
`H^1(CP^{d-2};Z/2)=0`이므로 spin structure ambiguity가 없다.

**공격 시도:** `eta`만 spin이고 `E`는 아닐 수 있는가?  
**해소:** 둘의 `w2`가 같고 even `d`에서 둘 다 0이다.

---

## 6. half-spinor equality 감사

formal roots `+/-x_q`에서

\[
ch(S^+-S^-)=prod_q 2sinh(x_q/2)
=e(eta) prod_q [2sinh(x_q/2)/x_q].
\]

`e(eta)=0`이므로 Chern character는 0. `K^0(CP^n)`은 torsion-free이므로
`[S^+]=[S^-]`가 integral `K`-theory에서 성립한다.

**공격 시도:** Chern character 0은 torsion만 의미하는가?  
**해소:** 그렇다. 그러나 `K^0(CP^n)=Z[mu]/mu^{n+1}`는 free abelian이라 torsion이 없다.

---

## 7. spinor class 감사

Euler sequence realification:

\[
E+R^2=dL_R.
\]

`W=L^d`의 underlying real spinor class:

\[
Sigma(W_R)=(det W)^{-1/2} Lambda^*W
=L^{-d/2}(1+L)^d.
\]

따라서

\[
2 Sigma(E)=L^{-d/2}(1+L)^d.
\]

또

\[
E+eta+R^2=R^{4d-6}
\]

에서

\[
2 Sigma(E)Sigma(eta)=2^{2d-3}.
\]

그러므로

\[
Sigma(eta)=2^{2d-3}L^{d/2}(1+L)^{-d}.
\]

두 half가 같으므로

\[
S^+=2^{2d-4}L^{d/2}(1+L)^{-d}.
\]

`L=1+mu` 대입 후

\[
S^+=2^{d-4}(1+mu)^{d/2}(1+mu/2)^{-d}.
\]

rank sanity check: `mu=0`에서 `2^{d-4}`, half-spinor rank와 일치.

---

## 8. 산술 감사의 독립성

`verify_spinor_obstruction_exact.py`는 같은 class를 세 경로로 계산한다.

1. `mu`에서 직접 binomial convolution.
2. `2 Sigma(E)=L^{-d/2}(1+L)^d`를 먼저 만들고 rational `K`-ring에서 invert.
3. Chern character
   
   \[
   ch(Theta_d)=2^{d-4}cosh(h/2)^{-d}
   \]
   
   를 `h=log(1+mu)`로 되돌림.

세 경로가 exact `Fraction` 계수로 일치한다.

`audit_top_coefficient_2adic.py`는 메인 verifier를 import하지 않고 Legendre 공식

\[
nu_2(n!)=n-s_2(n)
\]

과 별도 최고계수 쌍 `(A-dB)/4`만으로 half-integrality를 재확인한다.

---

## 9. 최종 스코프 판정

- **적용됨:** 모든 rank-one measurement-vector frame.
- **필요 없음:** genericity, two-line 구조, frame-vector independence, equal norm.
- **미적용:** arbitrary higher-rank POVM/PSD observables.
- **짝수 차원 전체에서 기하 realization:** 성립.
- **즉시 모순을 주는 검증된 무한 가족:** `d-2=2^s`.
- **정확 최소값:** 프로젝트 T8을 accepted input으로 쓰면 `m_C(2^s+2)=4d-5`.
