# Deficit-2 certificate와 squaring lift

작성일: 2026-08-02  
상태: **신규 정리.** Seed의 존재는 아직 미확정이지만, certificate가 하나 존재할 때 `D -> 2D-1`로 전파되는 정리는 닫혀 있다.

---

## 0. 목적

`m=4d-5` 분류가 끝난 뒤의 다음 문턱은

\[
m=4d-6.
\]

`2d-1`개의 real polynomial anchor를 유지하면 추가 복소점은

\[
M=2d-5
\]

개다. `4d-5` 때보다 점 하나가 적기 때문에 generic dimension count에서 오직 최고 partial layer 하나가 되살아난다.

이 문서는 그 한 layer를 명시적으로 certificate에 넣고, 이 구조가 squaring lift 아래 보존됨을 증명한다.

---

## 1. deficit-2 admissible certificate

Dimension `D`에서

\[
W=(w_1,\ldots,w_M),\qquad M=2D-5
\]

를 서로 다른 복소점이라 하자. 다음 세 조건을 둔다.

### `(P_D^{<})` — 낮은 partial layer의 복소 공집합

각

\[
q=1,\ldots,D-3
\]

와 모든

\[
J\subseteq[M],\qquad |J|=D+q-4
\]

에 대해

\[
\operatorname{Gr}(2,q+1)(\mathbb C)
\cap
\bigcap_{j\in J}\{\ell_{w_j}^{(q)}=0\}
=\varnothing.
\tag{P_D^{<}}
\]

### `(E_D)` — 최고 partial deletion layer의 실점 공집합

각 `j=1,\ldots,M`에 대해

\[
\operatorname{Gr}(2,D-1)(\mathbb R)
\cap
\bigcap_{\substack{1\le \ell\le M\\ \ell\ne j}}
\{\ell_{w_\ell}^{(D-2)}=0\}
=\varnothing.
\tag{E_D}
\]

여기에는 정확히

\[
M-1=2D-6=\dim_{\mathbb C}\operatorname{Gr}(2,D-1)
\]

개의 hyperplane이 있다. 따라서 이것이 `4d-5` case에서 새로 생기는 유일한 complementary finite layer다.

### `(F_D)` — full layer의 실점 공집합

\[
\operatorname{Gr}(2,D)(\mathbb R)
\cap
\bigcap_{j=1}^{M}\{\ell_{w_j}^{(D-1)}=0\}
=\varnothing.
\tag{F_D}
\]

세 조건을 모두 만족하는 `W`를 **deficit-2 admissible certificate**라 부른다.

---

## 2. certificate가 phase retrieval을 주는 이유

`2D-1`개의 서로 다른 real anchor와 `M=2D-5`개의 extra point를 사용한다.

Zero-flip degree를 `q`라 하면 공통인자 `h`의 차수는 최대 `D-1-q`이고, 따라서 extra point 가운데 최대 `D-1-q`개를 직접 root로 흡수할 수 있다. 남는 hyperplane 조건은 적어도

\[
M-(D-1-q)
=(2D-5)-(D-1-q)
=D+q-4
\tag{2.1}
\]

개다.

- `q\le D-3`: `(P_D^{<})`가 배제한다.
- `q=D-2`: 남는 조건은 적어도 `2D-6=M-1`개다. 하나를 흡수했으면 해당 one-deletion system이고, 하나도 흡수하지 않았으면 임의의 one-deletion subset을 고른다. `(E_D)`가 배제한다.
- `q=D-1`: 공통인자가 상수이고 모든 `M`개 조건이 남는다. `(F_D)`가 배제한다.

따라서 deficit-2 admissible certificate는

\[
\boxed{m_{\mathbb C}(D)\le4D-6}
\]

을 준다.

---

## 3. generic completion

`(E_D)`와 `(F_D)`는 compact real Grassmannian 위의 공통영점 부재이므로 Euclidean-open 조건이다.

`(P_D^{<})`는 Zariski-open dense다. 실제로 필요한 hyperplane 수

\[
D+q-4
\]

와 Grassmannian 차원 `2q-2`의 차이는

\[
(D+q-4)-(2q-2)=D-q-2>0
\]

이다.

따라서 `(E_D),(F_D)`를 만족하는 configuration 하나가 있으면 그 임의의 작은 근방에 rational deficit-2 admissible certificate가 존재한다.

---

## 4. deficit-2 squaring seed

Dimension `D`의 deficit-2 admissible certificate

\[
W=(w_1,\ldots,w_{2D-5})
\]

가 있다고 하자. 작은 perturbation 후 square root `z_j^2=w_j`를 골라

- `z_j\notin\mathbb R`,
- 모든 `z_j,\bar z_j`가 pairwise distinct

라고 가정한다.

Dimension

\[
d=2D-1
\]

에서

\[
Z_0
=
\{is_1,\ldots,is_{2D-2}\}
\cup
\{z_1,\ldots,z_{2D-5}\}
\tag{4.1}
\]

를 잡는다. 총점은

\[
(2D-2)+(2D-5)=4D-7=2d-5
\]

이고 real anchor `2d-1`개와 합치면

\[
(2d-1)+(2d-5)=4d-6
\]

이다.

---

## 5. 주정리

### Theorem 5.1 — deficit-2 squaring lift

Dimension `D`에 deficit-2 admissible certificate가 존재하면 dimension

\[
d=2D-1
\]

에도 deficit-2 admissible certificate가 존재한다.

### 5.1 Higher full layer `(F_d)`

`Z_0`의 모든 hyperplane을 만족하는

\[
[U\wedge V]\in\operatorname{Gr}(2,2D-1)(\mathbb R)
\]

가 있다고 하자. Imaginary-axis block은

\[
U=Fh(t^2),\qquad V=Fk(t^2)
\]

를 강제한다.

\[
f=\deg F,
\qquad
q=\max(\deg h,\deg k),
\qquad
r=\#\{j:F(z_j)=0\}
\]

라 두면

\[
2r\le f,
\qquad
f+2q\le2D-2,
\]

따라서

\[
r+q\le D-1.
\tag{5.1}
\]

남는 lower condition은 적어도

\[
(2D-5)-r
\ge D+q-4
\tag{5.2}
\]

개다.

- `q\le D-3`: `(P_D^{<})`와 모순.
- `q=D-2`: `r\le1`. `r=1`이면 정확한 one-deletion subset이 남고, `r=0`이면 그 안에서 one-deletion subset을 고른다. `(E_D)`와 모순.
- `q=D-1`: `r=f=0`, 모든 lower condition이 남아 `(F_D)`와 모순.

따라서 higher `(F_d)`가 성립한다.

### 5.2 Higher edge layer `(E_d)`

이제 `Z_0`에서 점 하나를 삭제하고

\[
[U\wedge V]\in\operatorname{Gr}(2,d-1)(\mathbb R)
=
\operatorname{Gr}(2,2D-2)(\mathbb R)
\]

가 나머지 hyperplane을 모두 만족한다고 하자. 여기서는 `\deg U,\deg V\le2D-3`이다.

- 삭제점이 imaginary-axis block에 있어도 `2D-3`개의 서로 다른 `s_\nu^2`가 남는다.
- `\ell_{is}(U\wedge V)/s`는 `s^2`에 대한 차수 최대 `2D-4`의 다항식이다.

따라서 여전히 parity factorization

\[
U=Fh(t^2),\qquad V=Fk(t^2)
\]

가 강제된다.

이번에는

\[
2r\le f,
\qquad
f+2q\le2D-3,
\]

이므로 정수성까지 사용하면

\[
r+q\le D-2.
\tag{5.3}
\]

#### 삭제점이 imaginary-axis block에 있는 경우

모든 `2D-5`개 square-root point가 남는다. 따라서 lower condition은

\[
(2D-5)-r\ge D+q-3
\]

개다. 이는 필요한 threshold보다 하나 더 많다.

- `q\le D-3`: `(P_D^{<})` 적용.
- `q=D-2`: (5.3)에서 `r=0`; 모든 lower point가 남으므로 임의의 one-deletion subset에 `(E_D)` 적용.

#### 삭제점이 square-root block의 `z_j`인 경우

처음부터 lower point는 `W\setminus\{w_j\}`의 `2D-6`개다. 흡수 후 남는 수는

\[
(2D-6)-r\ge D+q-4.
\]

- `q\le D-3`: `(P_D^{<})` 적용.
- `q=D-2`: `r=0`; 정확히 lower one-deletion system이므로 `(E_D)` 적용.

모든 경우 모순이다. 따라서 higher `(E_d)`도 성립한다.

### 5.3 Rational perturbation

`(E_d),(F_d)`는 open이고 `(P_d^{<})`는 Zariski-open dense다. 따라서 `Z_0`의 임의의 작은 근방에 rational deficit-2 admissible certificate가 존재한다. ∎

---

## 6. parity obstruction

`(E_D)`의 각 fiber는

\[
\operatorname{Gr}(2,D-1)
\]

의 complementary real linear section이고 복소 degree는

\[
C_{D-3}.
\]

이 Catalan 수가 홀수이면 real-empty가 불가능하다. 따라서 이 architecture의 필요조건은

\[
C_{D-3}\text{ even}
\iff
D-2\text{ is not a power of }2.
\]

즉

\[
\boxed{D\ne2^a+2}
\tag{6.1}
\]

가 필요하다.

- `D=4`: blocked. 최근의 전역 하한 `m_{\mathbb C}(4)=11`과 일치.
- `D=6,10,18,\ldots`: 이 deficit-2 polynomial architecture에서는 blocked.
- `D=7`: 허용. 따라서 `(7,22)`가 가장 작은 고가치 exact-search target이다.

이 obstruction은 일반 frame의 `4D-6` 불가능성을 뜻하지 않는다. 오직 현재 real-anchor polynomial architecture의 edge layer가 막힌다는 뜻이다.

---

## 7. 연구상 의미

`(7,22)` certificate 하나를 찾으면

\[
7\to13\to25\to49\to\cdots
\]

전체 chain에 대해

\[
m_{\mathbb C}(d)\le4d-6
\]

이 전파된다. 이 chain에서는 `d-1`의 binary weight가 계속 2이므로 알려진 일반 하한과 맞닿는다.

따라서 다음 계산은 명확하다.

1. 기존 exact `d=7,m=23`의 10개 complex point에서 9-point subset들을 seed로 사용한다.
2. Full layer `Gr(2,7)`의 9-hyperplane real curve emptiness를 수치 screening한다.
3. 각 8-point deletion에 대한 `Gr(2,6)`의 14개 복소점이 전부 nonreal인지 검사한다.
4. 낮은 partial layer는 exact linear-kernel/Gröbner audit한다.
5. Positive-dimensional full complex section의 real emptiness는 critical-point system 또는 exact Positivstellensatz certificate로 닫는다.

`d=7,m=22`가 통과하면 단일 차원 개선이 아니라 deficit-2 무한계열의 seed가 된다.
