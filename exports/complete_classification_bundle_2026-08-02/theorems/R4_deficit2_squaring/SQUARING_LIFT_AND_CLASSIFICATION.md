# Squaring lift와 4d−5 가능 차원의 완전 분류

작성일: 2026-08-02  
표기: 프로젝트 `CONVENTION.md` 및 `GENERAL_COMPLEX_POINT_REDUCTION.md`를 따른다.  
상태: **신규 정리.** 아래 squaring-lift 정리의 논증은 자립적이다. 마지막 전차원 귀결은 프로젝트의 all-even 정리와 결합한다.

---

## 0. 결론

`2d-1`개의 실수 polynomial sample과 `2d-4`개의 임의 복소 polynomial sample을 쓰는 구조를 생각한다.

dimension `D`에서 exact certificate가 하나 있으면 dimension

\[
 d=2D-1
\]

에도 exact certificate가 존재한다. 이 재귀를 **squaring lift**라 부른다.

프로젝트의 all-even 정리와 결합하면

\[
\boxed{
 m_{\mathbb C}(d)\le 4d-5
 \qquad
 (d\ge4,\ d\ne 2^q+1)
}
\]

을 얻는다.

반대쪽은 기존의 전역 하한으로 이미 닫혀 있다. `d=2^q+1`이면 어떤 frame도 `4d-5`개로 phase retrieval을 할 수 없고

\[
 m_{\mathbb C}(d)=4d-4
\]

이다. 따라서 squaring lift는 단지 특수 architecture를 분류하는 것이 아니라 다음 전역 명제를 완성한다.

\[
\boxed{
 m_{\mathbb C}(d)\le4d-5
 \iff
 d-1\text{ is not a power of }2
}
\qquad(d\ge2).
\tag{0.1}
\]

동시에 polynomial-sampling architecture 자체도 정확히 같은 경계에서 성공/실패한다.

\[
\boxed{
\text{`2d-1 real + 2d-4 arbitrary complex points'가 성공 가능}
\iff d\ne2^q+1.
}
\tag{0.2}
\]

따라서 지금까지 보이던 세 갈래

1. 짝수 `d`,
2. 홀수이지만 `d\ne2^q+1`,
3. `d=2^q+1`,

는 우연한 계산 패턴이 아니다. 첫 두 갈래는 squaring 재귀로 `4d-5`에 들어오고, 마지막 갈래는 알려진 위상·대수적 하한 때문에 정확히 `4d-4`에 머문다.

---

## 1. admissible certificate

`D\ge3`이라 하고 서로 다른 복소점

\[
W=(w_1,\ldots,w_M),\qquad M=2D-4
\]

를 잡는다. `0\le r<s\le q`에 대한 Plücker 좌표를 `p_{r+1,s+1}`로 쓰고

\[
\ell_w^{(q)}(p)
:=
\sum_{0\le r<s\le q}
\operatorname{Im}(w^r\bar w^s)p_{r+1,s+1}
\]

라 둔다.

다음 두 조건을 만족하는 `W`를 **dimension-D admissible certificate**라 부른다.

### (P_D) 모든 partial stratum의 복소 공집합

각 `q=1,\ldots,D-2`와 모든

\[
J\subseteq[M],\qquad |J|=D+q-3
\]

에 대해

\[
\operatorname{Gr}(2,q+1)(\mathbb C)
\cap
\bigcap_{j\in J}\{\ell_{w_j}^{(q)}=0\}
=\varnothing.
\tag{P_D}
\]

### (F_D) full-flip 실점 공집합

\[
\operatorname{Gr}(2,D)(\mathbb R)
\cap
\bigcap_{j=1}^{M}\{\ell_{w_j}^{(D-1)}=0\}
=\varnothing.
\tag{F_D}
\]

프로젝트의 general complex-point reduction에 의해 admissible certificate는 임의의 서로 다른 실수 anchor `2D-1`개와 결합하여 `4D-5` 측정의 phase-retrievable frame을 준다.

---

## 2. generic completion lemma

### Lemma 2.1

`(F_D)`를 만족하는 복소점 configuration이 하나 있으면, 그 임의의 작은 Euclidean 근방에 rational coordinates를 가지는 admissible certificate가 존재한다.

### 증명

먼저 `(F_D)`는 열린 조건이다. 실제로

\[
\mu_F(W)
:=
\min_{p\in\operatorname{Gr}(2,D)(\mathbb R)}
\sum_{j=1}^{M}|\ell_{w_j}^{(D-1)}(p)|^2
\]

라 두면 real Grassmannian의 compactness 때문에 최소가 존재하고,

\[
(F_D)\iff \mu_F(W)>0.
\]

따라서 충분히 작은 perturbation에서 `(F_D)`가 유지된다.

이제 `(P_D)`가 Zariski-open dense임을 보인다. `w=x+iy`라 쓰면

\[
\operatorname{Im}(w^r\bar w^s)
=
\frac{(x+iy)^r(x-iy)^s-(x-iy)^r(x+iy)^s}{2i}.
\]

이 함수들은 `0\le r<s\le q`에 대해 선형독립이다. 실제로

\[
X=x+iy,\qquad Y=x-iy
\]

로 바꾸면 각각 `X^rY^s-X^sY^r`가 되고, 서로 다른 pair는 서로 다른 monomial pair를 갖는다.

따라서 임의의 `0\ne p\in\operatorname{Gr}(2,q+1)_{\mathbb C}`에 대해

\[
L_p(x,y):=\ell_{x+iy}^{(q)}(p)
\]

는 영다항식이 아니다.

`m=D+q-3`개의 point를 택하는 incidence

\[
\mathcal I_{q,m}
=
\{(p,z_1,\ldots,z_m):L_p(z_j)=0\ \forall j\}
\]

를 복소화해서 보면, 고정된 `p`에서 각 `z_j\in\mathbb A^2`는 비영 다항식 하나를 만족하므로 fiber dimension은 최대 `m`이다. 따라서

\[
\dim_{\mathbb C}\mathcal I_{q,m}
\le (2q-2)+m.
\]

반면 point-configuration 공간의 차원은 `2m`이고

\[
m-(2q-2)=D-q-1>0.
\]

그러므로 bad configuration의 사영은 proper algebraic subset이다. `q`와 `J`의 경우가 유한개이므로 `(P_D)`는 Zariski-open dense다.

따라서 `(F_D)`가 유지되는 임의의 작은 실수 open ball은 `(P_D)` good locus와 만나고, rational point의 조밀성으로 rational admissible certificate를 포함한다. ∎

### 의미

all-even 정리가 주는 특수 two-line frame이 `(P_D)`를 처음부터 만족하는지 일일이 증명할 필요가 없다. 그 frame은 적어도 `(F_D)`를 만족하고, generic rational perturbation 한 번으로 `(P_D)`까지 자동 획득한다.

---

## 3. squaring-lift seed

`W=(w_1,\ldots,w_{2D-4})`가 dimension-`D` admissible certificate라고 하자. 먼저 arbitrarily small perturbation을 허용하여 다음을 가정할 수 있다.

1. `w_j\ne0`.
2. 각 `w_j`의 square root `z_j`를 하나씩 골랐을 때 `z_j\notin\mathbb R`.
3. `z_j,\bar z_j`가 모든 `j`에 걸쳐 pairwise distinct이다.

이제

\[
d:=2D-1
\]

로 놓고 서로 다른 양수

\[
s_1,\ldots,s_{2D-2}
\]

를 잡는다. dimension `d`의 추가 sample configuration을

\[
Z_0
:=
\{is_1,\ldots,is_{2D-2}\}
\cup
\{z_1,\ldots,z_{2D-4}\}
\tag{3.1}
\]

로 둔다.

점의 개수는

\[
(2D-2)+(2D-4)=4D-6=2d-4
\]

로 정확하다.

첫 block의 역할은 higher-dimensional real plane을 `t\mapsto t^2` factorization locus로 강제하는 것이고, 둘째 block은 lower-dimensional certificate를 그대로 읽는다.

---

## 4. imaginary-axis block의 정확한 강제

### Lemma 4.1 — parity factorization

실계수 다항식

\[
U,V\in\mathbb R[t],\qquad \deg U,\deg V\le2D-2
\]

가 독립이고

\[
\ell_{is_\nu}^{(2D-2)}(U\wedge V)=0,
\qquad \nu=1,\ldots,2D-2,
\]

를 만족한다고 하자. `s_\nu^2`가 서로 다르면

\[
U(t)=F(t)h(t^2),\qquad
V(t)=F(t)k(t^2)
\tag{4.1}
\]

인 실계수 다항식 `F,h,k`가 존재하며 `h,k`는 독립이다.

### 증명

`z=is`에서

\[
\ell_{is}(U\wedge V)
=
\operatorname{Im}\bigl(U(is)\overline{V(is)}\bigr).
\]

이것은 `s`의 홀수차항만 갖고,

\[
\frac{\ell_{is}(U\wedge V)}{s}
\]

는 `u=s^2`에 대한 차수 최대 `2D-3`의 다항식이다. `2D-2`개의 서로 다른 `u=s_\nu^2`에서 0이므로 항등적으로 0이다. 따라서

\[
U(t)V(-t)-U(-t)V(t)\equiv0.
\tag{4.2}
\]

`F=\gcd(U,V)`를 실계수로 잡고 `U=FA`, `V=FB`, `\gcd(A,B)=1`이라 하자. (4.2)는

\[
A(t)B(-t)=A(-t)B(t)
\]

를 준다. 서로소성으로부터 `A(-t)=cA(t)`, `B(-t)=cB(t)`이고 `c=\pm1`이다. `c=-1`이면 `A,B`가 모두 odd라서 공통인자 `t`를 가지므로 모순이다. 따라서 둘 다 even이고

\[
A(t)=h(t^2),\qquad B(t)=k(t^2).
\]

∎

---

## 5. square-root block은 lower certificate를 읽는다

(4.1) 아래에서 `w=z^2`이면

\[
\begin{aligned}
\ell_z(U\wedge V)
&=
\operatorname{Im}\bigl(U(z)\overline{V(z)}\bigr)\\
&=
|F(z)|^2
\operatorname{Im}\bigl(h(w)\overline{k(w)}\bigr)\\
&=
|F(z)|^2\ell_w(h\wedge k).
\end{aligned}
\tag{5.1}
\]

이 항등식이 lift의 중심이다.

---

## 6. 주정리: squaring lift

### Theorem 6.1 — admissible certificate의 doubling-minus-one lift

Dimension `D`에 admissible certificate가 존재하면 dimension

\[
d=2D-1
\]

에도 admissible certificate가 존재한다.

### 증명

먼저 (3.1)의 degenerate seed `Z_0`가 full-flip real point를 갖지 않음을 보인다.

그렇지 않다고 하고

\[
P=[U\wedge V]\in\operatorname{Gr}(2,2D-1)(\mathbb R)
\]

가 `Z_0`의 모든 hyperplane을 만족한다고 하자. Lemma 4.1로

\[
U=Fh(t^2),\qquad V=Fk(t^2)
\]

이다. 다음을 둔다.

\[
f:=\deg F,
\qquad
q:=\max(\deg h,\deg k),
\]

\[
A:=\{j:F(z_j)=0\},
\qquad r:=|A|.
\]

`F`는 실계수이고 `z_j,\bar z_j`가 모두 서로 다르므로, `F(z_j)=0`인 한 point마다 `z_j`와 `\bar z_j`라는 서로 다른 두 근을 소비한다. 따라서

\[
2r\le f.
\tag{6.1}
\]

한편 `U,V`의 차수 제한으로

\[
f+2q\le2D-2.
\tag{6.2}
\]

(6.1), (6.2)에서

\[
r+q\le D-1.
\tag{6.3}
\]

`j\notin A`에 대해서는 (5.1)에 의해

\[
\ell_{w_j}^{(q)}(h\wedge k)=0.
\]

남은 lower point의 개수는

\[
(2D-4)-r
\ge
(2D-4)-(D-1-q)
=
D+q-3.
\tag{6.4}
\]

이다.

- `q\le D-2`이면 남은 point 가운데 `D+q-3`개를 고를 수 있고, 이는 `(P_D)`와 모순이다.
- `q=D-1`이면 (6.3)에서 `r=0`, (6.2)에서 `f=0`이다. 따라서 모든 `2D-4`개 lower condition이 남고, `(F_D)`와 모순이다.

그러므로 `Z_0`는 `(F_{2D-1})`를 만족한다.

Lemma 2.1을 `Z_0`에 적용하면 그 임의의 작은 근방에 rational admissible certificate가 존재한다. ∎

---

## 7. 재귀가 만드는 정확한 차원 집합

부모 사상을

\[
\pi(d):=\frac{d+1}{2}
\qquad(d\text{ odd})
\]

로 둔다. Theorem 6.1은

\[
D\text{ admissible}
\Longrightarrow
2D-1\text{ admissible}
\]

이므로, odd `d`의 문제를 `\pi(d)`로 내린다.

`d-1=2^\nu m`, `m` odd라 하자.

- `m>1`이면 `\pi`를 `\nu`번 적용한 끝점은 `m+1`, 즉 `\ge4`인 짝수다.
- `m=1`이면 `d=2^\nu+1`이고 끝점은 `2`다.

따라서 모든 짝수 dimension이 admissible이라는 all-even 결과와 결합하면

\[
\boxed{
 d\ge4,\quad d\ne2^q+1
 \Longrightarrow
 d\text{ admissible}.
}
\tag{7.1}

예를 들면

\[
4\to7\to13\to25\to49\to\cdots,
\]

\[
6\to11\to21\to41\to\cdots,
\]

\[
8\to15\to29\to57\to\cdots.
\]

한편 임의의 odd nonblocked dimension도 그 역방향 chain을 따라 어느 짝수 base에 도달한다.

---

## 8. Catalan parity obstruction과 architecture의 필요충분 분류

Full flip은

\[
\operatorname{Gr}(2,d)_{\mathbb C}
\subset
\mathbb P^{\binom d2-1}
\]

의 `2d-4`개 실 hyperplane에 의한 complementary section이다. 그 복소 degree는

\[
C_{d-2}.
\]

이 수가 홀수인데 real section이 비었다고 가정하면, compactness에 의해 작은 generic real perturbation도 real point가 없다. 그러나 generic complex section은 중복도 포함 홀수개의 점을 가지며 nonreal point는 conjugate pair로 나타나므로 real point가 적어도 하나 있어야 한다. 모순이다.

Catalan parity는

\[
v_2(C_n)=s_2(n+1)-1
\]

이므로

\[
C_n\text{ odd}
\iff n+1\text{ is a power of }2.
\]

`n=d-2`를 대입하면 obstruction dimension은 정확히

\[
\boxed{d=2^q+1}.
\]

(7.1)과 합치면 이 architecture 안에서 필요충분 분류가 완성된다.

---

## 9. 전역 phase-retrieval 분류

### Theorem 9.1 — `4d-5` threshold의 필요충분 분류

프로젝트의 all-even 정리와 Theorem 6.1을 결합하면

\[
 d\ne2^q+1
 \Longrightarrow
 m_{\mathbb C}(d)\le4d-5.
\tag{9.1}
\]

반면 Conca–Edidin–Hering–Vinzant의 하한은

\[
 d=2^q+1
 \Longrightarrow
 m_{\mathbb C}(d)\ge4d-4.
\tag{9.2}
\]

generic `4d-4` 충분성과 합치면 이 경우에는 실제로

\[
 m_{\mathbb C}(d)=4d-4.
\tag{9.3}
\]

따라서

\[
\boxed{
 m_{\mathbb C}(d)\le4d-5
 \iff
 d\ne2^q+1.
}
\tag{9.4}
\]

이 명제는 `4d-5`가 항상 정확한 최소값이라는 뜻은 아니다. nonblocked dimension에서는 더 작은 frame이 존재할 가능성이 남아 있다. 분류된 것은 **`4d-5`라는 문턱을 넘을 수 있는 차원**이다.

### 종료 보장 exact construction

(9.1)은 단순한 비구성적 generic existence보다 강하다.

1. 부모 chain을 따라 even base까지 내려간다.
2. even base의 full-empty configuration을 generic rational perturb하여 admissible certificate로 만든다.
3. Theorem 6.1의 seed를 만든다.
4. seed 근방의 rational perturbation을 열거한다.
5. `(P)`는 exact linear algebra/Gröbner audit, `(F)`는 exact real-root certificate로 검사한다.
6. good locus가 nonempty open이므로 열거는 반드시 종료한다.

---

## 10. d=7 exact 결과의 구조적 해석

`d=7`은 `D=4`의 첫 lift다.

\[
2D-2=6,
\qquad
2D-4=4,
\qquad
6+4=10=2d-4.
\]

즉 `d=7`에서 필요한 10개의 추가 복소점은 구조적으로

- 6개: parity/base-locus를 강제하는 block,
- 4개: dimension 4 certificate를 읽는 square-root block

으로 분해된다.

프로젝트에서 exact 인증된 `d=7,m=23` arbitrary-complex-point frame은 이 lift가 예측하는 nonempty open chamber의 한 rational point로 해석할 수 있다. 따라서 `d=7`은 고립된 lucky hit가 아니라 재귀 계열의 첫 구성원이다.

---

## 11. 코드 감사

동봉한 `audit_squaring_lift.py`는 다음을 exact하게 검사한다.

1. 함수 `Im(z^r zbar^s)`의 coefficient span이 모든 skew coordinate를 생성함.
2. `d=2D-1`에서 imaginary-axis block의 coefficient rank가 정확히 `2D-2`임.
3. 식 (5.1)의 exact rational identity.
4. half-turn first-jet identity
   \[
   \partial_c\mathcal W_c\big|_{c=0}
   =-2tF(it)F(-it)\operatorname{Wr}(h,k)(-t^2)
   \]
   의 표본별 symbolic 검산.
5. `2r\le f`, `f+2q\le2D-2`에서 (6.4)가 나오는 모든 정수 case.
6. 부모 chain이 정확히 `d\ne2^q+1`을 분류함.

실행:

```bash
python audit_squaring_lift.py
```

현재 report는 모든 assertion을 통과한다.

---

## 12. 다음 진짜 frontier: deficit `2`

`4d-5` 가능/불가능 차원은 이제 분류가 끝났다. 따라서 `d=5,9,17,\ldots`에서 `4d-5`를 찾는 탐색은 중단해야 한다. 그 차원들은 전역적으로 `4d-4`가 최소다.

다음 공격 목표는 nonblocked dimension에서 한 개를 더 줄이는

\[
\boxed{m=4d-6}
\]

이다. 특히 binary weight `\alpha(d-1)=2`인 차원에서는 알려진 일반 하한이 정확히 `4d-6`까지 내려오므로, 다음 세 작은 사례가 가장 날카롭다.

\[
(d,m)=(6,18),\qquad(7,22),\qquad(10,34).
\]

이 가운데 하나라도 성공하면 해당 차원의 최소 측정수를 즉시 결정할 가능성이 크다. 반대로 `d=4,m=10`은 2026년의 새 위상적 하한으로 불가능하고 `m_{\mathbb C}(4)=11`이 확정되었으므로, deficit-2 계열의 base는 `d=4`에서 시작하지 않는다.

구조적으로도 이유가 보인다. extra complex point를 `2d-4`개에서 `2d-5`개로 하나 줄이면 generic partial-flip counting에서 오직 최고 partial layer 하나가 유한집합으로 되살아난다. 즉 다음 이론은 무제한 복잡도가 아니라

> full layer + 단 하나의 Catalan finite deletion layer

를 동시에 죽이는 **deficit-2 certificate**가 되어야 한다. 프로젝트의 `9+1 defect-one` 계산은 바로 이 다음 계층의 국소 모형이다.

Squaring lift는 측정 deficit

\[
\delta:=(4d-4)-m
\]

를 형식적으로 보존한다. 따라서 deficit-2 certificate에 맞는 robust deletion 조건을 정식화하면

\[
D\longmapsto2D-1
\]

재귀로 `4d-6` 성공을 무한 차원으로 전파할 수 있을 가능성이 있다. 이것이 다음 breakthrough의 정확한 형태다.
