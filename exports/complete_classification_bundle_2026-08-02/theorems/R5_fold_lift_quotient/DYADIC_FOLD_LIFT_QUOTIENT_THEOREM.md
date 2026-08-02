# 2-adic 접힘–lift–2-quotient 합류 정리

> **상태:** 완결 증명 원고 + exact 독립 감사 동봉  
> **프로젝트 기준:** `CONVENTION_v2.5_snapshot.md`  
> **대상:** 논문 1(완전 분류), T6 공명 퇴화와 R3 separator lift의 구조적 합류  
> **핵심 판정:** half-turn은 Purbhoo의 원형(circular) tableaux 좌표화에서 **evacuation이 아니라 promotion의 반주기 거듭제곱**이다. Catalan 수는 전체 half-turn 고정점 수가 아니라, 공명 first-jet가 선택하는 **2-core (1)의 pure-even Richardson 성분**의 2-quotient이다.

---

## 0. 한 문장 결론

홀수 상위 차원

\[
d=2n+1
\]

에서 q-Wronski 공명 접힘

\[
d\longmapsto \frac{d+1}{2}=n+1
\]

과 separator의 차수 배가

\[
n\longmapsto 2n
\]

는 다음 하나의 half-turn 방정식

\[
U(t)V(-t)-U(-t)V(t)=0
\]

의 하행과 상행이다. 하행에서는 q-Wronski의 법선 first jet가 lower classical Wronski map을 꺼내고, 상행에서는 imaginary-axis block이 같은 방정식을 강제한 뒤 \(z\mapsto z^2\)로 lower secant 방정식을 끌어올린다. primitive 층에서는 두 과정이 서로 정확히 역이며, 비primitive 층의 유일한 차이는 공통인자 \(H\)이다.

조합론적으로 primitive pure-even 층은 Purbhoo의 \(2\)-core \((1)\) 성분이고,

\[
(2n-1,2n-2)/(1)
\quad\stackrel{2\text{-quotient}}{\longmapsto}\quad
(n-1,n-1),
\]

따라서 그 domino tableaux 수는

\[
f^{(n-1,n-1)}=C_{n-1}.
\]

반면 전체 직사각형 half-turn 고정점 수는

\[
\binom{2n-1}{n-1},
\]

이므로 **Catalan은 전체 고정층의 수가 아니다.**

---

## 1. 표기

특성 \(0\)인 체 \(K\)에 대해

\[
V_m(K):=K[t]_{\le m},
\qquad
X_m(K):=\operatorname{Gr}(2,V_m(K))
\]

라 둔다. 실수 논증에서는 \(K=\mathbb R\), Purbhoo/MTV의 대수기하적 진술에서는 \(K=\mathbb C\)를 쓴다.

평면 \(W\in X_m\)의 기저를 \(U,V\)라 하고

\[
U(t)=\sum_{a=0}^{m}u_at^a,
\qquad
V(t)=\sum_{a=0}^{m}v_at^a
\]

라 쓴다. 프로젝트의 1-based Plücker 좌표는

\[
p_{a+1,b+1}(W)=u_av_b-u_bv_a
\qquad(0\le a<b\le m)
\]

이다.

### 1.1 half-turn

\[
\tau_m:V_m\longrightarrow V_m,
\qquad
(\tau_m f)(t):=f(-t)
\]

를 half-turn이라 한다. 그 고유공간은

\[
V_{2n}^{+}=K[t^2]_{\le n},
\qquad
V_{2n}^{-}=tK[t^2]_{\le n-1}
\]

이고 각각 차원 \(n+1,n\)이다.

### 1.2 두 fold embedding

\[
F_n^+:X_n\longrightarrow X_{2n},
\qquad
\langle P,Q\rangle\longmapsto
\langle P(t^2),Q(t^2)\rangle,
\tag{1.1}
\]

\[
F_n^-:X_n\longrightarrow X_{2n},
\qquad
\langle P,Q\rangle\longmapsto
\langle P(-t^2),Q(-t^2)\rangle.
\tag{1.2}
\]

두 사상은 lower 변수의 자동사상 \(x\mapsto -x\)만큼 다르며, 둘 다 pure-even fixed component에 대한 동형이다.

### 1.3 classical Wronski와 secant form

\[
\operatorname{Wr}_x(P,Q):=P Q'-P'Q.
\tag{1.3}
\]

비실수점 \(z\)에 대해 프로젝트 R3의 정규화로

\[
\Delta_z(U,V)
:=\frac{1}{2i}
\bigl(U(z)V(\bar z)-U(\bar z)V(z)\bigr).
\tag{1.4}
\]

### 1.4 normalized q-Wronski

\(\zeta=e^{i\phi}\), \(c=\cos\phi\)라 하고 Chebyshev 제2종 다항식을 \(U_j(c)\)라 쓰면

\[
\widehat{\mathcal W}_c(W)(t)
=
\sum_{0\le a<b\le 2n}
U_{b-a-1}(c)\,
 p_{a+1,b+1}(W)t^{a+b}.
\tag{1.5}
\]

공명 법선 map을

\[
J_0(W):=
\left.\frac{\partial}{\partial c}
\widehat{\mathcal W}_c(W)\right|_{c=0}
\tag{1.6}
\]

라 둔다.

---

## 2. 주정리

## Theorem 2.1 — dyadic fold–lift–quotient 합류 정리

정수 \(n\ge2\)를 고정한다.

### (A) q 공명과 separator imaginary block의 공통 half-turn envelope

다음 집합을 둔다.

\[
\mathfrak B_{2n}
:=
\{W\in X_{2n}:\widehat{\mathcal W}_0(W)=0\}.
\tag{2.1}
\]

그러면 \(W\in\mathfrak B_{2n}\)인 것과, 어떤 다항식 \(H,P,Q\)에 대해

\[
U(t)=H(t)P(t^2),
\qquad
V(t)=H(t)Q(t^2),
\tag{2.2}
\]

로 쓸 수 있는 것은 동치다. 여기서 \(H=\gcd(U,V)\)로 잡으면 \(P,Q\)는 서로소이고 독립이며, lower plane \(\langle P,Q\rangle\)는 유일하다. \(h=\deg H\), \(k=\max(\deg P,\deg Q)\)라 하면

\[
h+2k\le2n.
\tag{2.3}
\]

또한 서로 다른 양수 \(r_1,\ldots,r_{2n}\)에 대해 실수 평면 \(W=\langle U,V\rangle\)에는 정확한 동치

\[
W\in\mathfrak B_{2n}(\mathbb R)
\quad\Longleftrightarrow\quad
\Delta_{ir_j}(U,V)=0
\quad(j=1,\ldots,2n)
\tag{2.4}
\]

가 성립한다. 즉 q-Wronski half-turn base locus와 separator lift의 imaginary-axis descent locus는 **동일한 공통인자 envelope**이다.

### (B) 하행 first jet와 상행 secant pullback의 쌍대 항등식

(2.2) 아래에서 다음 두 식이 정확히 성립한다.

\[
\boxed{
J_0(U,V)
=
2t^2H(it)H(-it)
\operatorname{Wr}_x(P,Q)(-t^2)
}
\tag{2.5}
\]

및

\[
\boxed{
\Delta_z(U,V)
=
H(z)H(\bar z)
\Delta_{z^2}(P,Q).
}
\tag{2.6}
\]

특히 primitive 층 \(H=1\)에서는

\[
\boxed{
\frac{1}{t}J_0\bigl(F_n^+(W)\bigr)
=
-\operatorname{Wr}_t\bigl(F_n^-(W)\bigr)
}
\tag{2.7}
\]

이고

\[
\boxed{
\Delta_z\bigl(F_n^+(W)\bigr)
=
\Delta_{z^2}(W).
}
\tag{2.8}
\]

따라서 q 공명의 법선 map과 separator squaring pullback은 같은 fold \(F_n^+\)의 두 함수적 그림자다.

### (C) 공명 real fiber는 primitive top stratum으로 정확히 접힌다

\(E\in\mathbb R[x]\)가 차수 \(2n-2\)이고 서로 다른 양의 근만 갖는다고 하자. projective resonant first-jet fiber를

\[
\mathcal R_n(E)
:=\left\{
W\in\mathfrak B_{2n}(\mathbb R):
[J_0(W)]=[t^2E(t^2)]
\right\}
\]

라 둔다. 즉 \(W\in\mathcal R_n(E)\)인 것은 어떤 비영 실수 \(\alpha\)에 대해

\[
W\in\mathfrak B_{2n}(\mathbb R),
\qquad
J_0(W)=\alpha t^2E(t^2)
\tag{2.9}
\]

가 성립하는 것과 동치다. 이러한 점에 대해서는 (2.2)의 공통인자 \(H\)가 상수이고 \(k=n\)이다. 따라서 모든 실점은 유일하게

\[
W=F_n^+\langle P,Q\rangle
\tag{2.10}
\]

꼴이며

\[
\operatorname{Wr}_x(P,Q)(x)
\sim E(-x).
\tag{2.11}
\]

역도 성립한다. lower classical Wronski fiber scheme을

\[
\mathcal L_n(E)
:=\operatorname{Wr}_x^{-1}([E(-x)])
\subset X_n(\mathbb C)
\]

라 두면 자연스러운 전단사

\[
\mathcal R_n(E)
\simeq
\mathcal L_n(E)(\mathbb R)
\tag{2.12}
\]

를 갖는다. Mukhin–Tarasov–Varchenko 정리에 의해 \(\mathcal L_n(E)\)는 reduced이고 모든 복소점이 실점이며,

\[
\boxed{
\#\mathcal R_n(E)=C_{n-1}.
}
\tag{2.13}
\]

신호 차원으로 쓰면 상위 \(d=2n+1\)에서 하위 \(n+1=(d+1)/2\)로의 접힘이다.

### (D) strong separator lift는 이 접힘의 역방향이다

\(Z_n=(w_1,\ldots,w_{2n-2})\)가 strong \(n\)-separator라고 하자. 서로 다른 양수 \(r_1,\ldots,r_{2n}\)와 \(z_\ell^2=w_\ell\)인 제곱근들을, 모든 켤레쌍이 서로 겹치지 않게 택한다. 그러면

\[
\widetilde Z_{2n}
=
\{ir_1,\ldots,ir_{2n}\}
\cup
\{z_1,\ldots,z_{2n-2}\}
\tag{2.14}
\]

은 \(2n\)-separator이다.

primitive 층에서는 (2.8)에 의해 이 lift가 fold의 정확한 역이다. 일반 층에서

\[
e:=\#\{\ell:H(z_\ell)H(\bar z_\ell)=0\}
\]

라 두면, 역성이 깨지는 유일한 원인은 이 \(e\)개의 lower 방정식이 공통인자에 흡수되는 현상이다. 각 흡수에는 서로 다른 켤레근 한 쌍이 필요하므로

\[
2e\le\deg H,
\tag{2.15}
\]

이고, strong 조건과 차수 예산이 이를 완전히 제거한다.

### (E) Purbhoo tableaux 사전: half-turn은 half-promotion이다

상위 classical Wronski map \(X_{2n}\to\mathbb P^{4n-2}\)의 전체 직사각형 tableaux shape은

\[
\square=(2n-1,2n-1),
\qquad
N=|\square|=4n-2.
\tag{2.16}
\]

Purbhoo의 unit-circle/circular trivialization에서 \(t\mapsto-t\)는 \(C_2\)의 생성자이고, tableaux 위에서는 정확히

\[
\boxed{
\tau\longleftrightarrow \operatorname{pr}^{N/2}
=
\operatorname{pr}^{2n-1}.
}
\tag{2.17}
\]

따라서 half-turn 자체에는 evacuation이 들어가지 않는다. 방향을 뒤집는 Möbius reflection \(\rho\)는

\[
\boxed{
\rho\longleftrightarrow
\operatorname{ev}\circ\operatorname{pr}^{k}
}
\tag{2.18}
\]

꼴이고, Purbhoo의 대칭 unit-circle 정규화에서 \(t\mapsto1/t\)는 정확히 \(\operatorname{ev}\)이다. 원 위의 cut 또는 root labeling을 바꾸면 \(k\)가 달라질 수 있으나, orientation-preserving half-turn이 promotion 반주기라는 사실은 변하지 않는다.

중요하게도 (2.17)은 **N개의 근이 원 위에서 자유롭게 순환하는 full rectangular classical Wronski fiber**의 원형 tableaux 대응에 대한 진술이다. 특별한 공명 target \(h_E=tE(t^2)\)는 \(0\)과 \(\infty\)를 고정근으로 갖는 degree-\((N-1)\), mindegree-\(1\) skew Richardson target이므로, (2.17)을 곧바로 \(\operatorname{SYT}(\lambda/\mu)\) 위의 작용식으로 읽어서는 안 된다. 그 target의 정확한 조합론은 아래 (F)의 core-\((1)\) fixed-component/ribbon 기술이다. 또한 q-Wronski 전역 fiber 전체에 별도의 tableaux monodromy가 이미 주어졌다는 뜻도 아니다. 이 프로젝트에서는 (2.7)로 얻은 classical normal model과 그 ambient circular model을 구분하여 사용한다.

### (F) Catalan은 core-\((1)\) fixed Richardson component의 2-quotient다

(2.9)의 primitive fiber를 (2.7)로 classical upper Wronski fiber로 옮기면 target은, 스칼라를 무시하고,

\[
h_E(t)=tE(t^2).
\tag{2.19}
\]

이 fiber에서 관련 Richardson interval은

\[
\mu=(1),
\qquad
\lambda=(2n-1,2n-2).
\tag{2.20}
\]

두 partition은 같은 2-core

\[
\kappa=(1)
\tag{2.21}
\]

을 가지며, runner 순서를 제외하면

\[
\operatorname{quot}_2(\mu)=(\varnothing,\varnothing),
\qquad
\operatorname{quot}_2(\lambda)=((n-1,n-1),\varnothing).
\tag{2.22}
\]

core-\((1)\) fixed component를

\[
X_{2n}^{\tau,(1)}
:=\operatorname{Gr}(2,V_{2n}^{+})
=F_n^+(X_n)=F_n^-(X_n)
\]

라 쓰고

\[
X_{\lambda/\mu}(h_E)
:=X_{\lambda/\mu}
\cap\operatorname{Wr}_t^{-1}([h_E])
\]

라 두자. 그러면 첫 번째 화살표는 선택이 전혀 없는 fiber scheme의 대수적 동형이고, 뒤의 tableaux 화살표들은 실근의 증가순서와 circular cut를 고정한 Purbhoo의 real-root chamber trivialization 아래의 유한집합 전단사다.

\[
\boxed{
\begin{aligned}
\mathcal L_n(E)
&\xrightarrow[\ F_n^-\ ]{\sim}
X_{2n}^{\tau,(1)}\cap X_{\lambda/\mu}(h_E),
\\[2mm]
\mathcal R_n(E)
&\xleftrightarrow[\text{real-root chamber label}]{\sim}
\operatorname{SYT}(n-1,n-1)
\xleftrightarrow[\text{one-runner }2\text{-quotient}]{\sim}
\operatorname{SRT}_2(\lambda/\mu).
\end{aligned}
}
\tag{2.23}
\]

(2.12)와 첫 줄을 합성하면 q-resonant real fiber에서 fixed Richardson fiber의 실점으로 가는 전단사는 정확히

\[
F_n^-\circ(F_n^+)^{-1}
\]

이다. 즉 q first-jet가 내린 lower plane을 같은 \(t\mapsto-t^2\) 부호 twist로 classical fixed component에 다시 올린다.

Zariski-generic \(C_2\)-fixed target에서는 마지막 ribbon-tableau 기술이 Purbhoo Theorem 1.7의 fixed-fiber 기술과 직접 일치한다. 임의의 서로 다른 양의 근을 갖는 현재의 \(E\)에 대해서는 첫 번째 동형이 직접 성립하고, MTV의 reduced-real fiber와 Purbhoo의 real-root monodromy 좌표화를 통해 두 번째 줄을 chamberwise 운반한다. 따라서 이 표지는 판별식 여집합의 각 실 chamber에서는 정준적이지만, 판별식을 가로질러 monodromy를 잊은 단일값 전역 표지는 아니다.

마지막 전단사는 한 runner에만 놓인 2-abacus bead slide와 box deletion의 대응이다. 따라서

\[
\#\operatorname{SRT}_2((2n-1,2n-2)/(1))
=f^{(n-1,n-1)}
=C_{n-1}.
\tag{2.24}
\]

그러나 전체 직사각형 \((2n-1,2n-1)\)은 2-core가 비고 2-quotient가

\[
((n),(n-1))
\tag{2.25}
\]

이므로

\[
\boxed{
\#\operatorname{Fix}
\bigl(\operatorname{pr}^{2n-1};
\operatorname{SYT}(2n-1,2n-1)\bigr)
=
\binom{2n-1}{n-1},
}
\tag{2.26}
\]

이며 이는 \(C_{n-1}\)가 아니다.

---

## 3. 증명

### 3.1 half-turn base locus의 factorization

\(c=0\), 즉 \(\phi=\pi/2\)에서는 프로젝트의 정규화에 의해

\[
\widehat{\mathcal W}_0(U,V)(t)
=
\frac{i}{2}
\bigl(U(it)V(-it)-U(-it)V(it)\bigr).
\tag{3.1}
\]

따라서 \(\widehat{\mathcal W}_0(U,V)=0\)은 변수 \(s=it\)를 쓰면

\[
U(s)V(-s)=U(-s)V(s)
\tag{3.2}
\]

와 동치다.

\(H=\gcd(U,V)\)를 떼어

\[
U=HA,
\qquad
V=HB,
\qquad
\gcd(A,B)=1
\]

라 하자. (3.2)는

\[
A(s)B(-s)=A(-s)B(s)
\tag{3.3}
\]

를 준다. \(A(s)\)와 \(B(s)\)가 서로소이므로 \(A(s)\mid A(-s)\)이다. 양변의 차수가 같으므로 어떤 \(\varepsilon\in K^\times\)에 대해

\[
A(-s)=\varepsilon A(s).
\]

다시 \(s\mapsto-s\)를 적용하면 \(\varepsilon^2=1\), 즉 \(\varepsilon=\pm1\)이다. (3.3)으로부터 \(B(-s)=\varepsilon B(s)\)도 얻는다.

\(\varepsilon=-1\)이면 \(A,B\)가 모두 odd이므로 둘 다 \(s\)로 나누어져 서로소성과 모순이다. 따라서 \(\varepsilon=1\)이고 \(A,B\)는 둘 다 even이다. 즉

\[
A(t)=P(t^2),
\qquad
B(t)=Q(t^2).
\]

이로써 (2.2)를 얻는다. 역은 대입하면 즉시 확인된다. gcd를 고정했으므로 lower 기약분수 \(P/Q\in K(t^2)\)와 lower plane은 유일하다. 차수에서 (2.3)이 나온다.

이 증명은 사실 고정체 항등식

\[
K(t)^{\langle t\mapsto-t\rangle}=K(t^2)
\]

의 다항식 버전이다.

### 3.2 imaginary-axis block도 같은 envelope를 강제한다

실수계수 \(U,V\in\mathbb R[t]_{\le2n}\)에 대해

\[
D(s):=U(is)V(-is)-U(-is)V(is)
\tag{3.4}
\]

라 둔다. \(D(-s)=-D(s)\)이고 \(\deg D\le4n-1\)이므로

\[
D(s)=sL(s^2),
\qquad
\deg L\le2n-1.
\tag{3.5}
\]

\(\Delta_{ir_j}=0\)이면 \(D(r_j)=0\)이다. 서로 다른 \(2n\)개의 수 \(r_j^2\)가 \(L\)의 근인데 \(\deg L\le2n-1\)이므로 \(L=0\), 따라서 \(D=0\)이다. 변수 \(s\mapsto-is\)를 되돌리면 (3.2)를 얻고, §3.1에 의해 (2.2)가 성립한다. 역으로 \(W\in\mathfrak B_{2n}(\mathbb R)\)이면 (3.2)가 항등적으로 성립하므로 모든 \(r>0\)에 대해 \(\Delta_{ir}(U,V)=0\)이다. 따라서 (2.4)는 동치다.

이것으로 Theorem 2.1(A)가 증명되었다.

### 3.3 fixed locus의 세 성분

\(\tau_{2n}\)는 특성 \(0\)에서 반단순이고

\[
V_{2n}=V_{2n}^+\oplus V_{2n}^-.
\]

\(\tau\)-불변 2-plane \(W\)는 고유공간 사영에 대해 닫혀 있으므로

\[
W=(W\cap V^+)\oplus(W\cap V^-).
\]

가능한 spectrum은 \((2,0),(1,1),(0,2)\)뿐이다. 따라서

\[
X_{2n}^{\tau}
=
X_{++}\sqcup X_{+-}\sqcup X_{--},
\tag{3.6}
\]

\[
X_{++}\simeq\operatorname{Gr}(2,n+1),
\tag{3.7}
\]

\[
X_{+-}\simeq\mathbb P^n\times\mathbb P^{n-1},
\tag{3.8}
\]

\[
X_{--}\simeq\operatorname{Gr}(2,n).
\tag{3.9}
\]

\(F_n^+\)와 \(F_n^-\)는 모두 (3.7)의 동형이다.

주의할 점은 \(\mathfrak B_{2n}\)가 fixed locus 자체보다 크다는 것이다. 임의의 \(H\)를 허용하는 (2.2)는 일반적으로 plane 자체를 \(\tau\)-불변으로 만들지 않는다. q 공명과 separator lift가 먼저 만나는 곳은 fixed locus가 아니라 이 **common-factor envelope**이며, primitive화한 뒤에야 pure-even fixed component가 나온다.

### 3.4 first-jet factorization

\(\zeta=e^{i\phi}\)와

\[
z_+=e^{i\phi}t,
\qquad
z_-=e^{-i\phi}t
\]

를 둔다. raw multiplicative Wronski bracket는

\[
\mathcal W_\zeta(U,V)
=
\frac{i}{2}
\bigl(U(z_+)V(z_-)-U(z_-)V(z_+)\bigr).
\tag{3.10}
\]

(2.2)를 대입하면 bracket 안은

\[
H(z_+)H(z_-)
\bigl(P(z_+^2)Q(z_-^2)-P(z_-^2)Q(z_+^2)\bigr).
\tag{3.11}
\]

\(\phi=\pi/2\)에서 \(z_+^2=z_-^2=-t^2\)이므로 괄호의 0차항은 0이다. 따라서 미분할 때 \(H(z_+)H(z_-)\)의 미분항은 사라진다.

\[
a(\phi)=z_+^2=e^{2i\phi}t^2,
\qquad
b(\phi)=z_-^2=e^{-2i\phi}t^2
\]

라 하면 \(\phi=\pi/2\)에서

\[
a=b=-t^2,
\qquad
a'=-2it^2,
\qquad b'=2it^2.
\]

따라서

\[
\begin{aligned}
\frac{d}{d\phi}
\bigl(P(a)Q(b)-P(b)Q(a)\bigr)
\Big|_{\phi=\pi/2}
&=
4it^2\operatorname{Wr}_x(P,Q)(-t^2).
\end{aligned}
\tag{3.12}
\]

(3.10)의 \(i/2\)를 곱하면 \(\phi\)-미분은

\[
-2t^2H(it)H(-it)\operatorname{Wr}_x(P,Q)(-t^2).
\]

한편 \(dc/d\phi=-1\) at \(\phi=\pi/2\)이고, 0차 bracket가 0이므로 \(1/\sin\phi\)의 미분은 기여하지 않는다. 따라서 \(c\)-미분은 부호가 한 번 더 바뀌어 (2.5)를 얻는다.

### 3.5 secant pullback

(2.2)를 (1.4)에 대입하면

\[
\begin{aligned}
2i\Delta_z(U,V)
&=
H(z)P(z^2)H(\bar z)Q(\bar z^2)
\\
&\quad-
H(\bar z)P(\bar z^2)H(z)Q(z^2)
\\
&=
H(z)H(\bar z)
\,2i\Delta_{z^2}(P,Q).
\end{aligned}
\]

따라서 (2.6)이 성립한다.

또 직접 미분하면

\[
\operatorname{Wr}_t(P(-t^2),Q(-t^2))
=
-2t\operatorname{Wr}_x(P,Q)(-t^2).
\tag{3.13}
\]

(2.5)에서 \(H=1\)로 놓고 (3.13)과 비교하면 (2.7), (2.6)에서 \(H=1\)로 놓으면 (2.8)을 얻는다. Theorem 2.1(B)가 증명되었다.

### 3.6 positive squarefree target가 공통인자를 죽인다

(2.9)를 만족하는 실점에 (2.2)를 적용한다. \(H\in\mathbb R[t]\)에 대해

\[
H(it)H(-it)=N_H(t^2)
\tag{3.14}
\]

인 유일한 \(N_H\in\mathbb R[x]\)가 존재한다. \(x\ge0\)에서

\[
N_H(x)=H(i\sqrt x)H(-i\sqrt x)
=|H(i\sqrt x)|^2\ge0.
\tag{3.15}
\]

(2.5)와 (2.9)를 비교하고 \(x=t^2\)를 쓰면

\[
N_H(x)\operatorname{Wr}_x(P,Q)(-x)
=
\frac{\alpha}{2}E(x).
\tag{3.16}
\]

\(P,Q\)가 독립이고 특성이 \(0\)이므로 Wronskian은 비영이다. \(h=\deg H\), \(k=\max(\deg P,\deg Q)\)라 하면

\[
\deg N_H=h,
\qquad
\deg\operatorname{Wr}(P,Q)\le2k-2.
\]

(3.16)의 양변 차수를 비교하면

\[
2n-2
=h+\deg\operatorname{Wr}(P,Q)
\le h+2k-2
\le2n-2.
\tag{3.17}
\]

따라서 모두 등호이고

\[
h+2k=2n.
\tag{3.18}
\]

(3.16)에 의해 \(N_H\mid E\)이다. \(E\)의 모든 근은 양의 단순근이다. 그러나 비음수 다항식 \(N_H\)의 양의 실근은 짝수 중복도를 가져야 한다. 따라서 \(N_H\)는 비상수일 수 없고

\[
h=0.
\]

(3.18)로부터 \(k=n\)이고, (3.16)은 정확히 (2.11)이 된다. 역은 (2.5)에 직접 대입하면 된다.

이제 \(E(-x)\)는 서로 다른 실근만 갖는 차수 \(2n-2\) 다항식이다. MTV reality theorem에 의해 classical lower fiber는 reduced이고 모든 점이 실수다. Wronski map의 차수는 \((n-1,n-1)\) 직사각형의 표준 Young tableaux 수이며 hook-length formula로

\[
\deg\operatorname{Wr}_{X_n}
=f^{(n-1,n-1)}
=
\frac{(2n-2)!}{n!(n-1)!}
=C_{n-1}.
\tag{3.19}
\]

따라서 (2.12), (2.13)이 성립한다. Theorem 2.1(C)가 증명되었다.

### 3.7 strong separator lift

상위 실수 평면 \(W=\langle U,V\rangle\in X_{2n}(\mathbb R)\)가 (2.14)의 모든 secant 방정식을 만족한다고 가정한다. imaginary block에 §3.2를 적용하면

\[
U=HA(t^2),
\qquad
V=HB(t^2),
\tag{3.20}
\]

이며 \(A,B\)는 독립이다. \(h=\deg H\), \(k=\max(\deg A,\deg B)\)라 하면

\[
h+2k\le2n.
\tag{3.21}
\]

lifted point \(z_\ell\)에서는 (2.6)에 의해

\[
0=
H(z_\ell)H(\bar z_\ell)
\Delta_{w_\ell}(A,B).
\tag{3.22}
\]

공통인자가 방정식을 흡수한 index 수를

\[
e:=\#\{\ell:H(z_\ell)H(\bar z_\ell)=0\}
\]

라 하자. \(H\)는 실수계수이고 켤레쌍들이 서로 겹치지 않으므로 흡수된 index 하나마다 \(H\)의 서로 다른 두 근 \(z_\ell,\bar z_\ell\)가 필요하다. 따라서

\[
2e\le h.
\tag{3.23}
\]

- \(k=n\)이면 (3.21)로 \(h=0\), 따라서 \(e=0\)이다. lower plane \(\langle A,B\rangle\)가 \(Z_n\)의 모든 방정식을 만족하여 \(n\)-separator 성질과 모순이다.

- \(k<n\)이면 (3.21), (3.23)으로
  \[
  e\le n-k.
  \]
  따라서 살아남는 lower 방정식 수는
  \[
  (2n-2)-e
  \ge n+k-2
  \ge2k-1,
  \tag{3.24}
  \]
  마지막 부등식은 \(k\le n-1\)에서 나온다. 그중 임의의 \(2k-1\)개를 택하면 strong lower-degree 조건에 의해 \(X_k(\mathbb C)\)에서 공통해가 없어야 하므로 모순이다.

모든 경우가 모순이므로 \(\widetilde Z_{2n}\)은 separator다. Theorem 2.1(D)가 증명되었다.

### 3.8 Purbhoo에서 half-turn의 정확한 tableau word

Purbhoo는 full rectangular Wronski fiber의 roots를 원 위에 놓고 cyclic order로 tableau를 trivialize한다. 그의 Lemma 2.7에서

\[
\gamma=
\begin{bmatrix}
 e^{-\pi i/N}&0\\
 0&e^{\pi i/N}
\end{bmatrix}
\in\operatorname{PGL}_2
\]

가 원 위의 한 칸 회전이며 tableaux에는 promotion \(\operatorname{pr}\)로 작용한다. 그런데

\[
\gamma^{N/2}
=
\left[
\begin{matrix}-i&0\\0&i\end{matrix}
\right]
=
\left[
\begin{matrix}-1&0\\0&1\end{matrix}
\right]
\in\operatorname{PGL}_2,
\]

이고 마지막 원소의 Möbius 작용은 정확히 \(t\mapsto-t\)다. 따라서 half-turn은 \(\operatorname{pr}^{N/2}\)로 작용한다. 이는 Theorem 1.8의 \(C_r\) 생성자 공식 \(\operatorname{pr}^{N/r}\)에 \(r=2\), \(N=4n-2\)를 넣은 것과도 같다. 이로써 (2.17)을 얻는다.

같은 논문의 Lemma 2.6은 orientation-preserving 원소가 \(\operatorname{pr}^k\), orientation-reversing 원소가 \(\operatorname{ev}\circ\operatorname{pr}^k\)로 작용함을 준다. Lemma 2.7의 대칭 정규화에서는 inversion이 evacuation 자체다. 따라서 half-turn에 evacuation을 붙이는 식별은 잘못이고, reflection을 함께 합성할 때에만 evacuation이 나타난다.

이로써 Theorem 2.1(E)가 증명되었다.

### 3.9 core \((1)\), 2-quotient, Catalan

Purbhoo의 \(d=2\) Plücker/partition convention에서 monomial column \(0\le a<b\le2n\)에 대응하는 partition은

\[
\nu(a,b)=(b-1,a),
\tag{3.25}
\]

그 beta-set은

\[
J(\nu)=\{a,b\}.
\tag{3.26}
\]

pure-even component에서는 \(a,b\)가 모두 even이다. 따라서 두 bead가 모두 2-abacus의 같은 runner에 있고 모든 nonzero Plücker coordinate의 2-core는 \((1)\)이다. 이는 Purbhoo Theorem 4.8의 component criterion과 정확히 일치한다.

lower Wronskian target \(E(-x)\)는 상수항과 최고차항이 비영이다. 따라서 upper classical target

\[
h_E(t)=tE(t^2)
\]

의 compatible Richardson endpoints는 even column의 최소쌍 \(\{0,2\}\)와 최대쌍 \(\{2n-2,2n\}\)에 대응한다. (3.25)로

\[
\mu=(1),
\qquad
\lambda=(2n-1,2n-2).
\]

2-abacus를 직접 계산하자.

- \(\mu=(1)\)의 beta-set은 \(\{0,2\}\)이다. runner level은 \(\{0,1\}\)이고 이미 위로 정렬되어 있으므로 core는 \((1)\), quotient는 \((\varnothing,\varnothing)\)이다.

- \(\lambda=(2n-1,2n-2)\)의 beta-set은 \(\{2n-2,2n\}\)이다. 같은 runner의 level은 \(\{n-1,n\}\)이다. 두 bead beta-set \(\{n-1,n\}\)이 나타내는 partition은 \((n-1,n-1)\)이다. 다른 runner는 비어 있다.

따라서 (2.22)가 성립한다. Purbhoo Lemma 4.12에 의해 이 fixed Richardson component는 quotient Grassmannian \(X_n\)과 동일시된다. 이 추상적 quotient 동형은 여기서는 다음 명시적 사상과 같다.

\[
F_n^-:\langle P,Q\rangle
\longmapsto
\langle P(-t^2),Q(-t^2)\rangle.
\]

실제로

\[
\operatorname{Wr}_t\bigl(F_n^-\langle P,Q\rangle\bigr)
=-2t\,\operatorname{Wr}_x(P,Q)(-t^2),
\tag{3.27}
\]

이므로 다음 사각형은 projective scalar를 무시하고 가환한다.

\[
\begin{array}{ccc}
X_n & \xrightarrow{\ F_n^-\ } & X_{2n}^{\tau,(1)}\cap X_{\lambda/\mu} \\[1mm]
\scriptstyle \operatorname{Wr}_x\downarrow &&
\downarrow\scriptstyle \operatorname{Wr}_t \\[1mm]
\mathbb P(\mathbb C[x]_{\le 2n-2})
& \xrightarrow{\ [G(x)]\mapsto[tG(-t^2)]\ }
& \mathbb P\bigl(t\mathbb C[t^2]_{\le 2n-2}\bigr).
\end{array}
\tag{3.28}
\]

따라서 \(G=E(-x)\)를 넣으면, **모든** 현재의 squarefree-positive-root \(E\)에 대해 fiber scheme의 동형

\[
\mathcal L_n(E)
\xrightarrow{\sim}
X_{2n}^{\tau,(1)}\cap X_{\lambda/\mu}(h_E)
\]

이 직접 성립한다; 여기에는 genericity가 필요 없다. MTV에 의해 양쪽의 모든 복소점이 실점이므로 이 동형은 (2.23)의 첫 유한집합 전단사도 유도한다.

한편 lower target \(E(-x)\)의 근들은 서로 다른 실수다. MTV로 fiber는 reduced-real이고, 실근의 증가순서와 cut를 고정하면 Purbhoo의 real-root Wronski 좌표화가 이 fiber를 \(\operatorname{SYT}(n-1,n-1)\)로 표지한다. 2-abacus에서 bead를 한 칸 올리는 것은 quotient partition에서 box 하나를 지우는 것과 같다. 다른 runner가 비어 있으므로 label interleaving 선택도 없고

\[
\operatorname{SRT}_2(\lambda/\mu)
\simeq
\operatorname{SYT}(n-1,n-1).
\tag{3.29}
\]

Zariski-generic \(C_2\)-fixed target에 대해서는 Purbhoo Theorem 1.7이 왼쪽 fixed fiber를 바로 standard domino tableaux로 기술한다. 임의의 현재 \(E\)에서는 위의 직접 가환사각형과 real-root chamber labeling으로 같은 전단사를 운반한다. 즉 (2.23)은 chamberwise 정준적이며, 판별식을 가로질러 monodromy를 무시한 전역 정준표지라는 뜻은 아니다. 이로써 (2.23), (2.24)가 증명된다.

마지막으로 full rectangle \(\square=(2n-1,2n-1)\)의 beta-set은

\[
\{2n-1,2n\}
\]

이다. bead가 각 runner에 하나씩 놓이며 core는 비고 quotient는 runner 순서를 제외하고

\[
((n),(n-1)).
\]

두 quotient shape은 한 행이므로 각각의 standard tableau 수는 \(1\)이다. 총 \(2n-1\)개의 domino label 중 \(n\)개를 첫 runner에 배정하는 선택만 남아

\[
\#\operatorname{SRT}_2(2n-1,2n-1)
=
\binom{2n-1}{n}
=
\binom{2n-1}{n-1}.
\tag{3.30}
\]

Purbhoo Theorems 1.7–1.8로 이는 \(\operatorname{pr}^{2n-1}\)의 fixed count와 같다. (2.26)이 증명되고 Theorem 2.1 전체가 끝난다. \(\square\)

---

## 4. 2-adic 골격으로서의 정확한 의미

lower 신호 차원을 \(e=n+1\)라 쓰면 separator lift는

\[
e\longmapsto 2e-1,
\tag{4.1}
\]

q 공명 fold는 odd 상위 차원에서

\[
d\longmapsto\frac{d+1}{2}.
\tag{4.2}
\]

따라서

\[
\frac{(2e-1)+1}{2}=e,
\qquad
2\frac{d+1}{2}-1=d
\quad(d\text{ odd}).
\tag{4.3}
\]

다항식 차수에서는 더 단순히

\[
n\longleftrightarrow2n.
\]

이다.

다만 “서로 역”이라는 문장은 층별로 읽어야 한다.

1. **primitive top stratum \(H=1,k=n\):** exact inverse. q first jet는 lower Wronski를 내리고, secant lift는 \(z^2\) pullback으로 되올린다.
2. **common-factor stratum \(H\ne1\):** fold된 lower plane 앞에 \(H\)가 남는다. q real resonance는 positivity/squarefree target로 \(H\)를 죽이고, separator lift는 strong condition과 degree budget으로 \(H\)가 흡수한 방정식을 보상한다.
3. **조합론:** primitive top stratum은 2-core \((1)\)의 한-runner quotient다. 한 번의 fold는 domino layer를 한 번 벗겨 lower rectangle으로 내리는 연산이다.

따라서 T6의 공명 접힘과 R3의 squaring lift는 단순히 비슷한 아이디어가 아니라, **같은 half-turn descent algebra를 서로 반대 방향으로 사용하는 두 정리**다.

---

## 5. 세 가지 과장 금지선

### 5.1 “half-turn = evacuation”은 거짓

Purbhoo의 circular trivialization에서

\[
\text{half-turn}=\operatorname{pr}^{N/2}.
\]

Evacuation은 reflection 쪽이다. reflection을 어느 cut에서 쓰는지에 따라 \(\operatorname{ev}\circ\operatorname{pr}^k\)의 \(k\)가 달라진다.

### 5.2 “Catalan = 전체 half-turn fixed count”도 거짓

관련 수는

\[
C_{n-1}
=
\#\operatorname{SRT}_2((2n-1,2n-2)/(1)),
\]

즉 core-\((1)\) Richardson component의 수다. 전체 rectangle에서는

\[
\binom{2n-1}{n-1}
\]

이다.

작은 차원에서 이미 차이가 선명하다.

| 상위 신호 \(d=2n+1\) | folded Catalan \(C_{n-1}\) | full half-turn fixed count \(\binom{2n-1}{n-1}\) |
|---:|---:|---:|
| 5 | 1 | 3 |
| 7 | 2 | 10 |
| 9 | 5 | 35 |
| 11 | 14 | 126 |
| 13 | 42 | 462 |

### 5.3 q-Wronski 전역 monodromy를 classical tableaux와 동일시하지 않는다

여기서 사용한 Purbhoo 대응은 (2.7)로 얻은 **classical Wronski normal model**과 fixed Richardson component에 대한 것이다. full rectangle의 half-promotion 식은 자유로운 circular root orbit의 ambient 사전이고, \(h_E\) 자체에는 고정근 \(0,\infty\)가 있으므로 그 skew fiber의 작용식을 같은 문장으로 대체하지 않는다. q-Wronski의 모든 비공명 fiber에 전역 tableaux trivialization이 이미 존재한다는 명제도 이 정리의 내용이 아니다.

또한 임의 cycle type에 대한 character formula 확장은 사용하지 않는다. 본 증명에 필요한 외부 결과는 \(C_2\)/domino와 rectangular promotion, 그리고 distinct-real-root MTV theorem뿐이다.

---

## 6. exact 독립 감사

동봉 파일:

- `verify_dyadic_fold_lift_tableaux.py`
- `dyadic_fold_lift_tableaux_check.json`

실행:

```bash
python verify_dyadic_fold_lift_tableaux.py \
  --out dyadic_fold_lift_tableaux_check.json
```

성공 marker:

```text
DYADIC_FOLD_LIFT_TABLEAUX_ALL_CHECKS_PASSED
```

### 6.1 서로 독립인 대수 경로

1. **SymPy/QQ 경로**  
   Chebyshev 계수 정의에서 \(J_0\)를 직접 전개하고 (2.5)와 비교한다.

2. **순수 Python `Fraction` 경로**  
   SymPy를 전혀 쓰지 않는 별도 다항식 엔진으로 같은 first-jet 항등식을 검사한다. 동시에
   \[
   t^{-1}J_0(F_n^+)=-\operatorname{Wr}_t(F_n^-)
   \]
   를 검사한다.

3. **exact Gaussian-rational secant 경로**  
   임의의 정확한 Gaussian rational \(z\)에 대해 (2.6)을 성분 단위로 검사한다.

4. **imaginary-block Vandermonde 경로**  
   \(D(s)=sL(s^2)\), \(\deg L\le2n-1\)에서 \(r_j=1,\ldots,2n\)을 택해
   
   \[
   \det[r_j^{2k+1}]_{j=1,\ldots,2n;\ k=0,\ldots,2n-1}
   =\Bigl(\prod_jr_j\Bigr)
    \Bigl(\prod_{i<j}(r_j^2-r_i^2)\Bigr)
   \]
   의 exact determinant를 순수 `Fraction` 소거로 계산하고, 닫힌 Vandermonde 곱과 일치하며 비영임을 \(n=2,\ldots,9\)에서 검사한다.

5. **strong-lift 정수 차수 예산**  
   \(h+2k\le2n\), \(2e\le h\)가
   \[
   (2n-2)-e\ge2k-1
   \]
   을 강제하는 모든 정수 경우를 \(n=2,\ldots,9\)에서 전수검사한다.

기본 seed `20260802`에서 32개 exact 무작위 trial을 수행한다.

### 6.2 서로 독립인 조합론 경로

1. 모든 monomial Plücker coordinate를 parity로 분류하여 2-core를 직접 계산한다.
   - mixed: \(\varnothing\)
   - even-even: \((1)\)
   - odd-odd: \((2,1)\)

2. core-\((1)\) skew shape의 domino tableaux를 **rim-domino 직접 제거 재귀**로 센다.

3. 같은 수를 quotient rectangle의 **hook-length formula**로 다시 센다.

4. full rectangle의 domino 수를 별도로 계산하여 Catalan과 다름을 확인한다.

5. \((m,m)\) SYT를 직접 열거하고 promotion/evacuation을 구현하여
   \[
   \operatorname{pr}^{2m}=1,
   \quad
   \operatorname{ev}^2=1,
   \quad
   \operatorname{ev}\operatorname{pr}\operatorname{ev}
   =\operatorname{pr}^{-1}
   \]
   및
   \[
   \#\operatorname{Fix}(\operatorname{pr}^{m})
   =\#\operatorname{SRT}_2(m,m)
   \]
   을 직접 확인한다.

기본 범위는 \(n=2,\ldots,9\), promotion shape은 \(m=1,\ldots,9\)이다.

### 6.3 현재 감사 해시

```text
verify_dyadic_fold_lift_tableaux.py
SHA-256 1f6428c4686fbdd5b3a5afc86f8015ac62e97d78f1f5e19d0eb42b6a657fe72c

dyadic_fold_lift_tableaux_check.json
SHA-256 4eeb693513e8c948e90b0ab319c319236802a481c7c687791f1a877aa3d89491
```

스크립트는 Purbhoo 또는 MTV의 깊은 외부 정리 자체를 machine-prove한다고 주장하지 않는다. 대신 이 원고가 그 정리들에 넘기는 입력—first-jet 식, fixed component, 2-core/quotient, domino count, promotion word의 유한 사례 및 모든 내부 대수 항등식—을 exact arithmetic으로 독립 재검증한다.

---

## 7. 논문용 압축 서술

본문에는 다음 형태로 넣을 수 있다.

> At the half-turn resonance, both the q-Wronski degeneration and the separator doubling construction meet the same descent locus
> \[
> U(t)V(-t)=U(-t)V(t),
> \]
> whose primitive part is the even fixed component \(F_n\operatorname{Gr}(2,n+1)\subset\operatorname{Gr}(2,2n+1)\). The normal derivative of the q-Wronski map and the pullback of the secant forms factor respectively as
> \[
> J_0=2t^2H(it)H(-it)\operatorname{Wr}(P,Q)(-t^2),
> \qquad
> \Delta_z=H(z)H(\bar z)\Delta_{z^2}.
> \]
> Thus folding and squaring are inverse on the primitive stratum; the common factor \(H\) is the sole excess datum. Under Purbhoo’s correspondence, the ambient half-turn is the half-power of promotion, whereas reflections involve evacuation. The resonant primitive component has 2-core \((1)\) and 2-quotient \(((n-1,n-1),\varnothing)\), so its domino tableaux are precisely the standard tableaux of shape \((n-1,n-1)\), giving the Catalan number \(C_{n-1}\). This Catalan number belongs to the core-\((1)\) Richardson component, not to the full half-turn fixed locus.

---

## 8. 문헌 및 내부 의존성

### 외부 정리

1. **K. Purbhoo**, *Wronskians, cyclic group actions, and ribbon tableaux*, Transactions of the American Mathematical Society **365** (2013), 1977–2030; arXiv:1104.0870.  
   사용 범위: Theorems 1.7–1.8, Lemmas 2.6–2.7, Lemma 4.5, Theorem 4.8, Lemma 4.12.

2. **K. Purbhoo**, *Jeu de taquin and a monodromy problem for Wronskians of polynomials*, Advances in Mathematics **224** (2010), 827–862; arXiv:0902.1321.  
   사용 범위: distinct-real-root Wronski fiber의 chamberwise tableaux 좌표화와 그 monodromy가 jeu de taquin으로 기술된다는 진술.

3. **E. Mukhin, V. Tarasov, A. Varchenko**, Shapiro–Shapiro/real Wronski theorem.  
   사용 범위: distinct real roots를 갖는 classical Wronski fiber가 reduced이고 전부 real이라는 진술. Purbhoo의 Theorem 1.2에 같은 형태로 정리되어 있다.

### 프로젝트 내부

4. `theorems/T6_even_resonance/ALL_EVEN_RESONANT_THEOREM.md`  
   사용 범위: normalized q-Wronski convention, resonant compactification, first-jet target와 positivity argument.

5. `theorems/R3_T8_dyadic_separator/DYADIC_SEPARATOR_THEOREM.md`  
   사용 범위: separator/strong separator 정의, imaginary block, degree-doubling construction.

---

## 9. 등재 제안

이 정리는 T8의 새로운 논리적 필요조건이 아니라, 이미 등재된 T6와 R3가 왜 같은 2-adic 골격을 공유하는지 밝히는 **구조 정리**다. 논문 1에서는 다음 이름이 가장 정확하다.

\[
\boxed{
\textbf{Dyadic Fold–Lift–Quotient Theorem}
}
\]

등재 문구는 다음처럼 압축할 수 있다.

> Half-turn q-Wronski degeneration and separator squaring lift have the same common-factor descent locus. Their primitive parts are inverse under \(t\mapsto t^2\); the q-normal map is the lower classical Wronski map and the lifted secant forms are its square pullbacks. In Purbhoo’s correspondence the half-turn is half-promotion, and the resonant Catalan count is the 2-quotient of the core-\((1)\) fixed Richardson component.
