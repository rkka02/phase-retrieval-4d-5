# 짝수차원 공명-탈출 정리: 모든 짝수 \(d\ge4\)에서 \(\mathrm{PR}(d)\)

**기준일:** 2026-08-02  
**표기:** 프로젝트 `CONVENTION.md` v2.0  
**지위:** 새 정리의 완전한 증명 초안. 핵심 항등식은 동봉 스크립트로 exact symbolic
검사했다. theorem registry 등재 전 독립 손검증을 한 번 더 권장한다.

---

## 1. 결론

프로젝트의 표준 명제

\[
\mathrm{PR}(d):\quad
\mathbb C^d\text{에서 }4d-5\text{개의 측정벡터로 uniform phase retrieval이 가능하다}
\]

에 대해 다음이 성립한다.

### Theorem E — even-dimensional resonance escape

\[
\boxed{\mathrm{PR}(d)\text{는 모든 짝수 }d\ge4\text{에서 참이다.}}
\]

더 강하게, 서로 다른 두 정수

\[
a,b\in\{1,\ldots,d-1\},\qquad a<b
\]

를 고르고

\[
R_d=\{-(d-1),\ldots,d-1\},
\]

\[
S_{d;a,b}
=\{-(d-1),\ldots,-1\}
\cup
\bigl(\{1,\ldots,d-1\}\setminus\{a,b\}\bigr)
\tag{1.1}
\]

로 둔다. 그러면 어떤 \(\varepsilon_{d;a,b}>0\)가 존재하여

\[
0<|\Re\zeta|<\varepsilon_{d;a,b},\qquad
|\zeta|=1,\qquad \Im\zeta>0,
\tag{1.2}
\]

이고

\[
\sin(k\arg\zeta)\ne0\qquad(k=1,\ldots,d-1)
\tag{1.3}
\]

이면 two-line 프레임

\[
A_{d;a,b}(\zeta)
=
\bigl[a(r):r\in R_d\bigr]
\cup
\bigl[a(\zeta s):s\in S_{d;a,b}\bigr]
\tag{1.4}
\]

은 phase retrievable이다. 즉 \(\zeta=i\)의 공명점 바로 양쪽에 **punctured good
chamber**가 존재한다.

이 정리는 단일 후보의 우연이 아니다. 현재 exact로 확인된

\[
d=6,8,10,\qquad
\zeta=\frac{-13+84i}{85}
\]

은 아래의 보장된 유리 공명-접근 수열에서 정확히 \(N=6\)인 한 항이다.

---

## 2. 보장된 피타고라스 수열

\(N\ge1\)에 대해

\[
\boxed{
\zeta_N
=
\frac{-(2N+1)+2N(N+1)i}{2N^2+2N+1}
}
\tag{2.1}
\]

로 둔다. 그러면

\[
|\zeta_N|=1,
\qquad
\Re\zeta_N=-\frac{2N+1}{2N^2+2N+1}\longrightarrow0^{-},
\qquad
\Im\zeta_N\longrightarrow1.
\]

또 \(N\ge2\)이면 \(2\Re\zeta_N\)은 정수가 아닌 유리수다. 만약 \(\zeta_N\)이
root of unity라면 \(\zeta_N+\zeta_N^{-1}=2\Re\zeta_N\)은 유리 대수적 정수이므로
정수여야 하며 모순이다. 따라서 \(\zeta_N\)은 무한 위수이고 (1.3)을 자동으로
만족한다.

Theorem E에 의해, 각 짝수 \(d\)와 hole pair \((a,b)\)에 대해 어떤 \(N_0\)가 존재하여

\[
N\ge N_0\Longrightarrow A_{d;a,b}(\zeta_N)\text{가 phase retrievable}
\tag{2.2}
\]

이다. 따라서 다음 exact-search 프로그램은 **종료가 증명된다**.

1. \(N=2,3,4,\ldots\) 순으로 \(\zeta_N\)을 만든다.
2. 표준 시스템을 exact 유리수 계수로 방출한다.
3. msolve RUR + 실근격리로 실해 수를 센다.
4. 실해 0이 나온 첫 \(N\)의 Gaussian-integer frame과 해시를 저장한다.

즉 이 결과는 비구성적 존재만이 아니라, 모든 짝수 차원에서 명시적 인증 프레임을
반드시 산출하는 **종료 보장 code-to-certificate 절차**를 준다.

초기 항은

\[
\zeta_2=\frac{-5+12i}{13},\quad
\zeta_3=\frac{-7+24i}{25},\quad
\zeta_4=\frac{-9+40i}{41},\quad
\zeta_5=\frac{-11+60i}{61},\quad
\zeta_6=\frac{-13+84i}{85}.
\]

특히 기존 \(d=8\) fold 관측에서 \(N=4\)가 경계의 실해-2 쪽, \(N=5,6\)이 실해-0
쪽이었던 현상이 이 공명-탈출 구조와 정확히 정합한다.

---

## 3. q-Wronski 선형사상

실수 다항식

\[
U(z)=\sum_{j=1}^d u_jz^{j-1},
\qquad
V(z)=\sum_{j=1}^d v_jz^{j-1}
\]

과 Plücker 점 \(p=U\wedge V\in\operatorname{Gr}(2,d)(\mathbb R)\)를 잡는다.
\(\zeta=e^{i\phi}\)에 대해

\[
\mathcal W_\zeta(U\wedge V)(t)
:=
\frac{V(\zeta t)U(\bar\zeta t)-U(\zeta t)V(\bar\zeta t)}{2i}.
\tag{3.1}
\]

직접 전개하면 프로젝트 §15.4의 계수와 일치한다.

\[
\mathcal W_\zeta(p)(t)
=
\sum_{n=1}^{2d-3}
\left(
\sum_{\substack{1\le r<s\le d\\r+s=n+2}}
\sin((s-r)\phi)p_{rs}
\right)t^n.
\tag{3.2}
\]

회전선 집합 (1.1)의 다항식은

\[
g_{d;a,b}(t)
=
\prod_{s\in S_{d;a,b}}(t-s)
=(t+a)(t+b)H_{d;a,b}(t^2),
\tag{3.3}
\]

\[
H_{d;a,b}(x)
:=
\prod_{\substack{1\le j\le d-1\\j\ne a,b}}(x-j^2),
\qquad
\deg H_{d;a,b}=d-3.
\tag{3.4}
\]

일반 two-line 환원 정리에 의해 비자명 모호성이 존재하는 것과 어떤 실 Plücker 점
\(p\)와 \(\lambda\ne0\)가

\[
\mathcal W_\zeta(p)=\lambda T_{d;a,b},
\qquad
T_{d;a,b}(t):=t g_{d;a,b}(t)
\tag{3.5}
\]

를 만족하는 것은 동치다.

표적의 짝·홀 부분은

\[
\boxed{
T_{d;a,b}^{\mathrm{even}}(t)
=(a+b)t^2H_{d;a,b}(t^2)
}
\tag{3.6}
\]

및

\[
T_{d;a,b}^{\mathrm{odd}}(t)
=t(t^2+ab)H_{d;a,b}(t^2)
\tag{3.7}
\]

이다. 두 부분 모두 0이 아니다.

---

## 4. 공명점 \(\zeta=i\)에서의 parity 분해

\[
c:=\cos\phi,
\qquad
s:=\sin\phi=\sqrt{1-c^2}>0.
\]

Chebyshev 제2종 다항식으로

\[
\sin(k\phi)=s\,U_{k-1}(c).
\tag{4.1}
\]

- \(k\)가 홀수이면 \(U_{k-1}(c)\)는 \(c\)의 짝함수다.
- \(k\)가 짝수이면 \(U_{k-1}(c)\)는 \(c\)로 나누어지는 홀함수다.
- \(s-r\)와 지수 \(r+s-2\)는 같은 parity를 갖는다.

따라서 (3.2)는 정확히

\[
\mathcal W_c(p)
=
\mathcal O_c(p)+c\,\mathcal E_c(p)
\tag{4.2}
\]

로 분해된다. 여기서

- \(\mathcal O_c(p)\)는 \(t\)의 홀다항식이고 \(c\)에 연속;
- \(\mathcal E_c(p)\)는 \(t\)의 짝다항식이고 \(c\)에 연속;
- \(\mathcal O_0=\mathcal W_i\);
- \(\mathcal E_0=\partial_c\mathcal W_c|_{c=0}\).

이 exact parity 분해가 핵심이다. 해의 좌표를 미분하거나 smooth branch를 가정할
필요가 없다.

---

## 5. 공명 base locus의 완전한 분류

### Lemma 5.1

\(p=U\wedge V\in\operatorname{Gr}(2,d)(\mathbb R)\)에 대해

\[
\mathcal W_i(p)=0
\tag{5.1}
\]

이면 어떤 비영 실수다항식 \(h\)와 서로 독립인 \(E,F\in\mathbb R[x]\)가 존재하여

\[
\boxed{
U(z)=h(z)E(z^2),
\qquad
V(z)=h(z)F(z^2).
}
\tag{5.2}
\]

#### 증명

(5.1)은

\[
U(z)V(-z)-V(z)U(-z)=0
\tag{5.3}
\]

과 동치다. \(h=\gcd(U,V)\)를 빼고 \(U=hU_0,V=hV_0\),
\(\gcd(U_0,V_0)=1\)로 둔다. 그러면

\[
U_0(z)V_0(-z)=V_0(z)U_0(-z).
\]

따라서 \(U_0(z)\mid U_0(-z)\). 차수가 같으므로

\[
U_0(-z)=\epsilon U_0(z),\qquad \epsilon\in\{\pm1\}.
\]

동일한 \(\epsilon\)에 대해 \(V_0(-z)=\epsilon V_0(z)\)다. \(\epsilon=-1\)이면
\(U_0,V_0\)가 모두 홀수여서 둘 다 \(z\)로 나뉘며 coprime에 모순이다. 따라서
둘 다 짝수이고 (5.2)를 얻는다. ∎

---

## 6. 첫 짝수 jet

(5.2)를 (3.1)에 넣는다. \(q_c:=\zeta_c^2\)라 하면

\[
q_0=-1,
\qquad
q'_0=2i.
\]

공통인자 부분은 0차 bracket가 0이므로 미분에 기여하지 않는다. 직접 미분하면

\[
\boxed{
\mathcal E_0(U\wedge V)(t)
=
2t^2h(it)h(-it)
\bigl(EF'-E'F\bigr)(-t^2).
}
\tag{6.1}
\]

부호나 전체 상수는 (3.1)의 convention을 바꾸면 달라질 수 있지만, 이하의
비례·차수 논증에는 영향이 없다.

\(E,F\)가 독립이므로 characteristic zero에서 classical Wronskian
\(EF'-E'F\)는 0이 아니다. 따라서

\[
\boxed{
\mathcal W_i(p)=0,
\quad p\in\operatorname{Gr}(2,d)(\mathbb R)
\Longrightarrow
\mathcal E_0(p)\ne0.
}
\tag{6.2}
\]

---

## 7. 짝수차원에서 first-jet target은 불가능하다

이제 \(d=2m\)이라 하자. 다음 비례식이 가능하지 않음을 보인다.

\[
\mathcal E_0(p)=\mu T_{d;a,b}^{\mathrm{even}},
\qquad
\mu\ne0,
\qquad
\mathcal W_i(p)=0.
\tag{7.1}
\]

Lemma 5.1과 (6.1), (3.6)을 사용하고 \(x=t^2\)를 두면

\[
2K_h(x)\,R_{E,F}(-x)
=
\mu(a+b)H_{d;a,b}(x),
\tag{7.2}
\]

여기서

\[
K_h(x):=h(i\sqrt x)h(-i\sqrt x)\in\mathbb R[x],
\qquad
R_{E,F}:=EF'-E'F.
\]

\(h(z)=h_{\rm e}(z^2)+z h_{\rm o}(z^2)\)로 쓰면

\[
\boxed{
K_h(x)=h_{\rm e}(-x)^2+xh_{\rm o}(-x)^2\ge0
\quad(x\ge0).
}
\tag{7.3}
\]

따라서 \(K_h\)의 양의 실근은 모두 짝수 중복도를 갖는다. 반면
\(H_{d;a,b}\)의 모든 근은 서로 다른 양수 \(j^2\)다. (7.2)에서 \(K_h\mid H_{d;a,b}\)
이므로 \(K_h\)는 상수여야 한다. 따라서 \(h\)도 상수다.

이제

\[
\deg E,\deg F\le m-1.
\]

두 차수가 다르면

\[
\deg(EF'-E'F)=\deg E+\deg F-1\le2m-4=d-4,
\]

같으면 최고차항이 상쇄되어 역시

\[
\deg(EF'-E'F)\le2m-4=d-4.
\]

하지만

\[
\deg H_{d;a,b}=d-3.
\]

따라서 (7.2)는 불가능하다.

\[
\boxed{d-4<d-3}
\]

라는 한 칸의 degree gap이 짝수차원 전체를 연다. ∎

---

## 8. punctured good chamber의 증명

반대로 (1.2)의 결론이 거짓이라고 하자. 그러면

\[
c_\nu\to0,
\qquad
c_\nu\ne0
\]

인 수열과 실 Plücker 점 \(p_\nu\), 실수 \(\lambda_\nu\ne0\)가 존재하여

\[
\mathcal W_{c_\nu}(p_\nu)=\lambda_\nu T_{d;a,b}
\tag{8.1}
\]

이다. Plücker 대표를 \(\|p_\nu\|_2=1\)로 정규화한다. 실 Grassmannian은 compact이므로
부분수열을 취해

\[
p_\nu\to p_0\in\operatorname{Gr}(2,d)(\mathbb R)
\]

라 할 수 있다.

(4.2)의 짝수 부분을 취하면

\[
c_\nu\mathcal E_{c_\nu}(p_\nu)
=
\lambda_\nu T_{d;a,b}^{\mathrm{even}}.
\tag{8.2}
\]

좌변의 \(\mathcal E\)가 compact set에서 bounded이므로

\[
\lambda_\nu=O(c_\nu).
\tag{8.3}
\]

홀수 부분을 극한으로 보내면

\[
\mathcal W_i(p_0)=0.
\tag{8.4}
\]

다시 (8.2)를 \(c_\nu\)로 나누고 부분수열을 취하면

\[
\frac{\lambda_\nu}{c_\nu}\to\mu,
\qquad
\mathcal E_0(p_0)=\mu T_{d;a,b}^{\mathrm{even}}.
\tag{8.5}
\]

(6.2)에 의해 \(\mathcal E_0(p_0)\ne0\)이므로 \(\mu\ne0\)이다. 그러나 §7이
(8.5)를 금지한다. 모순.

따라서 어떤 \(\varepsilon_{d;a,b}>0\)가 존재하여 그 punctured neighborhood에서
실 q-Wronski fiber는 비어 있다. 충분히 작은 nonzero \(c\)에서는 유한 개의 공명벽
\(\sin(k\phi)=0\), \(1\le k\le d-1\), 중 \(c=0\) 이외의 벽도 없다. 일반 two-line
환원 정리를 적용하면 (1.4)가 phase retrievable이다. Theorem E가 증명됐다. ∎

---

## 9. 기존 exact 결과와의 결합

### 9.1 동일한 \(N=6\) 항

\[
\zeta_6=\frac{-13+84i}{85}
\]

이다. positive holes \((a,b)=(2,5)\)를 쓰면 기존 fixed-hole family와 정확히 같다.

- \(d=6,m=19\): exact 실해 0.
- \(d=8,m=27\): exact 실해 0.
- \(d=10,m=35\): exact 실해 0.

따라서 이 세 결과는 이제 단순한 연속 성공이 아니라, \(\zeta=i\)에서 빠져나오는
차원 일반의 good chamber를 \(N=6\)이 이미 세 차원에서 포착한 것으로 해석된다.

### 9.2 \(d=12\) ghost minima의 해석

\(d=12,N=6\) 수치계에서 잔차가 작지만 Jacobian이 거의 특이한 유령 최소들이
관측됐다. Theorem E는 더 작은 \(|c_N|\), 즉 충분히 큰 \(N\)에서는 실제 실근이
반드시 사라진다고 보장한다. 공명 base locus가 \(c\to0\)에서 악조건 valley를 만들기
때문에, 잔차만으로 root/non-root를 가르는 전략이 특히 위험해지는 것도 설명한다.

따라서 \(d=12\) exact 계산은 한 후보에 25분 이상을 쓰는 무작위 탐색이 아니라

\[
N=7,8,9,\ldots
\]

의 보장된 수열을 따라가면 된다. 언젠가 반드시 real-0 certificate가 나온다.

---

## 10. 코드로 검증되는 부분

동봉 `verify_even_resonance_escape.py`는 다음을 exact symbolic arithmetic으로 확인한다.

1. \(\sin(k\phi)=\sin\phi\,U_{k-1}(c)\)의 parity 분해;
2. 임의로 생성한 \(h,E,F\)에 대해 (6.1)의 first-jet 항등식;
3. 표적 (3.6)–(3.7)의 parity 분해;
4. 모든 짝수 \(4\le d\le200\)와 가능한 \(\deg h\)에서 degree bound;
5. \(\zeta_N\) 피타고라스 항등식과 \(c_N\to0\);
6. \(d=4,(a,b)=(1,2)\)에서 \(N=1\)은 실해 2, \(N=2,\ldots,8\)은 exact
   Gröbner + Sturm 실해 0이라는 작은 회귀 실험.

`even_certifying_search.py`는 msolve가 있는 환경에서 모든 짝수 \(d\)에 대해
종료가 증명된 exact-certificate search를 실행한다.

---

## 11. 명제 규율

이 노트가 주는 차원 일반의 결론은 **존재 정리**다. 특정 \(d\)의 특정 \(N\)을
EXACT-CERTIFIED 프레임으로 등재하려면 여전히 그 `.ms`와 msolve output, exact lifted
rank, 독립 재구축 hash를 묶어야 한다.

그러나 상한 자체는 특정 \(N_0\)의 수치값을 몰라도 성립한다.

\[
\boxed{
\text{모든 짝수 }d\ge4\text{에 대해 }m_{\mathbb C}(d)\le4d-5.
}
\]

그리고 생성 알고리즘은 정확 인증 프레임을 유한 시간 안에 반드시 반환한다.
