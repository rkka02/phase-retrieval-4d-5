# Real-form conjugation obstruction의 정확한 Stiefel--Whitney 높이

작성일: 2026-08-02  
상태: **THEOREM — mod-2 Schubert calculus proof**  
표기: 프로젝트 `CONVENTION.md`를 따른다.

---

## 0. 결론

`d>=3`이고

\[
2^q\le d-1<2^{q+1}
\]

라 하자. 다음 정수를 둔다.

\[
\boxed{h(d):=2^{q+1}-2.}
\tag{0.1}
\]

표준 conjugation `Jx=bar x`에 대해 측정벡터

\[
a_j=\alpha_j+i\beta_j,\qquad \alpha_j,\beta_j\in\mathbb R^d
\]

가 만드는 실 bivector를

\[
b_j:=\alpha_j\wedge\beta_j\in\Lambda^2\mathbb R^d
\tag{0.2}
\]

라 하자. 그러면 다음이 성립한다.

> **Theorem F — exact real-form rank obstruction.**  
> 만약
> \[
> \operatorname{rank}_{\mathbb R}\operatorname{span}\{b_1,\ldots,b_m\}
> \le h(d),
> \tag{0.3}
> \]
> 이면 프레임 `A=(a_1,...,a_m)`은 phase retrievable하지 않다.

따라서 phase-retrievable frame의 필요조건은

\[
\boxed{
\operatorname{rank}_{\mathbb R}\operatorname{span}\{\Re a_j\wedge\Im a_j\}
\ge 2^{\lfloor\log_2(d-1)\rfloor+1}-1.
}
\tag{0.4}
\]

이 정리는 genuinely complex 방향의 **개수**보다 강하다. 방향이 많이 있어도 그
bivector들이 낮은 차원 부분공간에 몰리면 즉시 실패한다.

더 일반적으로 임의의 antiunitary involution `J`에 대해 `J`-real/imaginary part를
써도 같은 정리가 성립한다. 따라서 PR frame은 **모든 real form `J`** 에 대해
(0.4)를 통과해야 한다.

---

## 1. conjugation ambiguity는 Pluecker 선형절단이다

`x=u+iv`라 하자. 직접 전개하면

\[
|a_j^\dagger x|^2-|a_j^\dagger\bar x|^2
=4\langle b_j,u\wedge v\rangle.
\tag{1.1}
\]

따라서 `x`와 `bar x`를 모든 측정에서 구별하지 못하는 조건은

\[
\ell_j(p)=0,\qquad p=u\wedge v\in\operatorname{Gr}(2,d)(\mathbb R),
\tag{1.2}
\]

이다. 여기서 `ell_j`는 `b_j`가 정의하는 Pluecker 선형형식이다.

`b_j`들의 span rank를 `r`이라 하면 독립 조건은 정확히 `r`개다. 이 `r`개 section의
공통 영점이 real Grassmannian에 존재하면 비자명한 conjugation ambiguity가 생긴다.

---

## 2. real Grassmannian 위 Pluecker line bundle의 높이

다음을 둔다.

\[
X_d:=\operatorname{Gr}_{\mathbb R}(2,d),
\qquad n:=d-2.
\]

Pluecker embedding의 real hyperplane line bundle을 `L=O_{X_d}(1)`이라 하고

\[
x:=w_1(L)\in H^1(X_d;\mathbb F_2)
\]

라 하자.

### Theorem 2.1 — exact height formula

\[
\boxed{
\operatorname{height}(x)
:=\max\{k:x^k\ne0\}
=2^{\lfloor\log_2(n+1)\rfloor+1}-2
=h(d).
}
\tag{2.1}
\]

### 증명

`2^q<=n+1<2^{q+1}`이고 `M:=2^q`라 하자. real Grassmannian의 mod-2 Schubert
basis를 두 줄 partition

\[
(a,b),\qquad n\ge a\ge b\ge0
\]

으로 표시한다. Pieri rule을 반복하면

\[
x^k
=\sum_{a+b=k} f^{(a,b)}\,\sigma_{a,b}\pmod2,
\tag{2.2}
\]

여기서 `f^(a,b)`는 shape `(a,b)`의 standard Young tableau 수다.

먼저 `k=2M-2`에서 shape `(M-1,M-1)`가 rectangle 안에 들어간다. 그 계수는

\[
f^{(M-1,M-1)}=C_{M-1}.
\]

`M`이 2의 거듭제곱이므로 Catalan `C_{M-1}`은 홀수다. 따라서

\[
x^{2M-2}\ne0.
\tag{2.3}
\]

다음 `k=2M-1`을 보자. `a+b=2M-1`이고 `a<=n<=2M-2`인 모든 fitting shape는
`b>=1`이다. 두 줄 hook formula는

\[
f^{(a,b)}
=\binom{2M-1}{b}-\binom{2M-1}{b-1}.
\tag{2.4}
\]

그런데 `2M-1`의 이진표현은 전부 `1`이므로 Lucas theorem에 의해

\[
\binom{2M-1}{j}\equiv1\pmod2
\]

가 모든 `j`에 대해 성립한다. 따라서 (2.4)는 `b>=1`에서 모두 짝수다. 즉

\[
x^{2M-1}=0.
\tag{2.5}
\]

(2.3), (2.5)로 (2.1)이 증명된다. `QED`

---

## 3. rank obstruction의 증명

독립 Pluecker 조건 `ell_1,...,ell_r`는 각각 line bundle `L`의 section이다. 공통
영점이 없다고 가정하면

\[
s=(\ell_1,\ldots,\ell_r)
\]

는 rank-`r` bundle `L^{\oplus r}`의 nowhere-zero section이다. 그러면 trivial line
subbundle이 갈라져 나오므로 top Stiefel--Whitney class는 0이어야 한다.

하지만

\[
w_r(L^{\oplus r})=w_1(L)^r=x^r.
\tag{3.1}
\]

`r<=h(d)`이면 Theorem 2.1과 `x^{h(d)}!=0` 때문에 `x^r!=0`이다. 모순이다.
따라서 real Grassmannian 위 공통 영점 `p=u wedge v`가 존재한다. `u,v`를 독립으로
잡으면 `x=u+iv`와 `bar x`는 전역위상 동치가 아니지만 모든 측정이 같다. 따라서
프레임은 PR이 아니다. `QED`

---

## 4. 기존 odd-Catalan 장벽과의 관계

`d-1=2^q`일 때

\[
h(d)=2(d-2)=\dim X_d.
\]

즉 Theorem F는 기존 odd-Catalan top-degree obstruction을 정확히 복원한다. 이때

\[
\operatorname{rank}\{b_j\}\ge2d-3
\]

가 필요하다. 특히

- `d=5`: rank `>=7`,
- `d=9`: rank `>=15`,
- `d=17`: rank `>=31`.

반면 power-of-two 바로 다음 구간에서도 비자명한 하한을 준다. 예를 들어

\[
\begin{array}{c|c|c}
d&h(d)&\text{필요 rank}\ h(d)+1\\ \hline
6,7,8&6&7\\
9,10,\ldots,16&14&15\\
17,18,\ldots,32&30&31.
\end{array}
\]

---

## 5. `m=4d-5` 설계에 대한 즉시 pruning

한 real form `J`에 projectively real인 측정방향이 `r_J`개라 하자. 그런 방향은
`b_j=0`이므로

\[
\operatorname{rank}\operatorname{span}\{b_j\}\le m-r_J.
\]

따라서 `m=4d-5` PR 후보의 필요조건은

\[
\boxed{
r_J\le4d-6-h(d).}
\tag{5.1}
\]

`d=9`에서는 `h=14`이므로 `r_J<=16`; 따라서 17-real backbone은 전부 폐기된다.
단순히 complex 점을 15개 두는 것으로도 충분하지 않다. 그 15개 bivector가 exact
rank 15를 가져야 한다.

이 판정은 Gaussian-integer/rational frame에서 정수 행렬 rank 하나로 끝난다. solver를
돌리기 전에 적용할 수 있는 강한 구조 필터다.

---

## 6. 코드 검증

`verify_real_form_height.py`는 다음을 exact/combinatorial하게 검사한다.

1. mod-2 Pieri recurrence로 `x^k`를 전개하고 높이를 직접 계산;
2. 닫힌식 (2.1)과 `d<=256`에서 일치 확인;
3. `k=2M-2`의 Catalan 계수가 홀수이고 `k=2M-1`의 모든 fitting 두 줄 계수가
   짝수임을 확인;
4. rational complex frame이 주어졌을 때 bivector constraint matrix의 exact rank를
   계산하는 함수 제공.

이 코드는 위상정리의 대체물이 아니라, parity와 indexing 실수를 막는 독립 체크다.
