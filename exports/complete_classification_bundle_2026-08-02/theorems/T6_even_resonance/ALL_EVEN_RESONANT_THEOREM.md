# 공명 패리티 정리와 모든 짝수 차원의 `4d-5` 상한

작성일: 2026-08-02  
상태: **THEOREM — self-contained algebraic proof**, 단 `GENERAL_TWO_LINE_REDUCTION.md`의 주정리를 입력으로 사용한다.  
표기: 프로젝트 `CONVENTION.md` §15를 따른다.

---

## 0. 결론

다음 명제가 성립한다.

> **Theorem E — all-even `4d-5` theorem.**  
> 모든 짝수 `d>=4`에 대하여
> 
> \[
> \boxed{\mathrm{PR}(d)}
> \qquad\text{and hence}\qquad
> \boxed{m_{\mathbb C}(d)\le 4d-5}.
> \]

증명은 각 차원마다 CAS로 한 점을 찾는 방식이 아니다. 정수점으로 이루어진 하나의
회전선 패턴과 유리 피타고라스 각도열

\[
\boxed{
\zeta_N=
\frac{-(2N+1)+2N(N+1)\,\mathrm i}{2N^2+2N+1}
}
\longrightarrow \mathrm i
\qquad(N\to\infty)
\tag{0.1}
\]

을 주고, **각 고정 짝수 차원에서 충분히 큰 모든 `N`이 통과함**을 보인다.

더 정확히는 공명점 `zeta=i`를 blow-up한 first-jet fiber가 다음 패리티 법칙을 가진다.

\[
\boxed{
\#\bigl(\text{resonant real fiber}\bigr)=
\begin{cases}
0, & d\text{ even},\\[2mm]
C_{(d-3)/2}, & d\text{ odd},
\end{cases}}
\tag{0.2}
\]

홀수 줄의 두 번째 등식은 고전 Wronski 사상의 real-root theorem
(Mukhin--Tarasov--Varchenko)을 사용한다. 짝수 줄과 Theorem E는 그 깊은 정리를
사용하지 않고 아래의 초등적인 인수분해ㆍ차수ㆍ부호 논증만으로 증명된다.

이 정리는 기존 exact 결과와 정합한다.

- `d=6`: `N=6`, 즉 `zeta=(-13+84i)/85`, 기존 `m=19` 정리.
- `d=8`: 같은 `N=6`, 기존 `m=27` exact 인증.
- `d=10`: 같은 `N=6`, 기존 `m=35` exact 인증.
- 일반 정리는 특정 finite `N`의 최소값을 주지는 않지만, 각 짝수 `d`마다 어떤
  `N_0(d)`가 존재하여 모든 `N>=N_0(d)`가 성공함을 증명한다.

---

## 1. 측정점 가족

`d>=4`이고

\[
D:=d-1
\]

이라 하자. 서로 다른 양의 유리수

\[
0<\lambda_1<\cdots<\lambda_D
\]

와 서로 다른 두 인덱스 `a,b in {1,...,D}`를 고른다. 회전선의 실 매개변수 집합을

\[
S_{D;a,b}
:=
\{-\lambda_1,\ldots,-\lambda_D\}
\cup
\{\lambda_j:j\notin\{a,b\}\}
\tag{1.1}
\]

로 둔다. 그 크기는

\[
D+(D-2)=2d-4
\]

이다. 대응하는 root polynomial은

\[
\begin{aligned}
g(t)
&:=\prod_{s\in S_{D;a,b}}(t-s)\\
&=(t+\lambda_a)(t+\lambda_b)E(t^2),
\end{aligned}
\tag{1.2}
\]

\[
E(x):=\prod_{j\notin\{a,b\}}(x-\lambda_j^2).
\tag{1.3}
\]

따라서 `E`는 차수 `D-2`이고, 서로 다른 **양의 단순근**만 갖는다. 또한

\[
[tg(t)]_{\mathrm{even}}
=(\lambda_a+\lambda_b)t^2E(t^2),
\tag{1.4}
\]

\[
g_1=(\lambda_a+\lambda_b)E(0)\ne0.
\tag{1.5}
\]

실선에는 임의의 서로 다른 유리수 `2d-1`개를 둔다. 예를 들어

\[
R=\{-D,-D+1,\ldots,D\}.
\tag{1.6}
\]

실제 프로젝트의 정수 가족은 다음이다.

- `d=4`: `lambda_j=j`, omit `{2,3}`.
- 모든 짝수 `d>=6`: `lambda_j=j`, omit `{2,5}`.

후자의 회전선 집합은 정확히

\[
\{-D,\ldots,-1\}
\cup
\bigl(\{1,\ldots,D\}\setminus\{2,5\}\bigr)
\tag{1.7}
\]

이다.

---

## 2. `zeta=i`에서 표준 fiber를 잃지 않고 확대한다

`zeta=e^{i phi}`이고

\[
c:=\cos\phi,
\qquad \sin\phi>0
\]

라 하자. Chebyshev 제2종 다항식을 `U_k`라 쓰면

\[
\frac{\sin(k\phi)}{\sin\phi}=U_{k-1}(c).
\tag{2.1}
\]

따라서 normalized multiplicative Wronskian을

\[
\widehat{\mathcal W}_c(p)(t)
:=\frac{\mathcal W_\zeta(p)(t)}{\sin\phi}
=\sum_{n=1}^{2d-3}\widehat d_n(c,p)t^n
\tag{2.2}
\]

로 두면

\[
\widehat d_n(c,p)
=
\sum_{\substack{r<s\\r+s=n+2}}
U_{s-r-1}(c)p_{rs}.
\tag{2.3}
\]

표준 fiber 조건은 어떤 `mu`에 대해

\[
\widehat{\mathcal W}_c(p)=\mu\,t g(t)
\tag{2.4}
\]

이다. `t,t^2` 계수를 비교하면

\[
p_{12}=\mu g_0,
\qquad
2c\,p_{13}=\mu g_1,
\tag{2.5}
\]

따라서

\[
\boxed{p_{12}=\frac{2g_0}{g_1}c\,p_{13}.}
\tag{2.6}
\]

`n>=3`에서 다음처럼 식을 재규격화한다.

- `n`이 홀수이면
  \[
  F_n(c,p):=
  \widehat d_n(c,p)
  -\frac{2g_{n-1}}{g_1}c\,p_{13}.
  \tag{2.7}
  \]
- `n`이 짝수이면 `U_{s-r-1}(c)`의 인덱스가 홀수이므로
  `widehat d_n(c,p)`는 `c`로 나누어떨어진다. 따라서
  \[
  F_n(c,p):=
  \frac{\widehat d_n(c,p)}{c}
  -\frac{2g_{n-1}}{g_1}p_{13}
  \tag{2.8}
  \]
  는 `c=0`에서도 잘 정의되는 다항식이다.

식 (2.6), (2.7), (2.8)은 `c!=0`에서 원래 표준 fiber와 정확히 동치이고,
`c=0`까지 다항식적으로 연장된다. 따라서 작은 `c`에서 해가 도망가는 chart 문제를
없앤 **compact projective degeneration**이다.

`c=0`에서 얻는 조건은

\[
p_{12}=0,
\qquad
\widehat{\mathcal W}_0(p)=0,
\tag{2.9}
\]

\[
\left.\frac{\partial}{\partial c}
\widehat{\mathcal W}_c(p)\right|_{c=0}
=
\frac{2p_{13}}{g_1}[tg(t)]_{\mathrm{even}}.
\tag{2.10}
\]

(1.4), (1.5)를 대입하면

\[
\left.\partial_c\widehat{\mathcal W}_c(p)\right|_{0}
=
\frac{2p_{13}}{E(0)}t^2E(t^2).
\tag{2.11}
\]

---

## 3. resonant first-jet map

Schubert divisor를

\[
\Sigma_d:=\operatorname{Gr}(2,d)\cap\{p_{12}=0\}
\tag{3.1}
\]

이라 하자. 다음 `2d-4`개의 Pluecker 선형형식을 취한다.

1. `p13`;
2. `n=3,5,...,2d-3`에서 `widehat d_n(0,p)`;
3. `n=4,6,...,2d-4`에서
   \[
   \left.\widehat d_n(c,p)/c\right|_{c=0}.
   \]

이들은 사상

\[
\Psi_d:\Sigma_d\longrightarrow\mathbb P^{2d-5}
\tag{3.2}
\]

을 정의한다.

### Proposition 3.1 — `Psi_d`는 base-point-free이다

복소수 위에서도 공통 영점이 없다.

**증명.** 공통 영점 `p=U wedge V`가 있다고 하자. `p12=p13=0`이고

\[
\widehat{\mathcal W}_0(U,V)=0,
\qquad
\left.\partial_c\widehat{\mathcal W}_c(U,V)\right|_0=0.
\tag{3.3}
\]

첫 식은 유리함수 `U/V`가 `t -> -t`에 불변임을 뜻한다. 따라서 어떤 다항식
`H,P,Q`에 대해

\[
U(t)=H(t)P(t^2),
\qquad
V(t)=H(t)Q(t^2),
\tag{3.4}
\]

로 쓸 수 있고 `P,Q`는 독립이다. §4의 exact identity에 의해 둘째 식은

\[
2t^2H(it)H(-it)\operatorname{Wr}(P,Q)(-t^2)=0.
\]

따라서 `Wr(P,Q)=0`, 즉 `P,Q`가 선형종속이다. 모순. `QED`

`O_{Sigma_d}(1)`은 ample이고 `Psi_d`는 그 base-point-free 선형부분계이므로
양차원 fiber가 있을 수 없다. 따라서 `Psi_d`는 finite이고, 차원 일치로 surjective이다.
그 일반 fiber 차수는

\[
\deg\Psi_d
=
\int_{\Sigma_d}H^{2d-5}
=
\int_{\operatorname{Gr}(2,d)}H^{2d-4}
=C_{d-2}.
\tag{3.5}
\]

Schubert variety가 Cohen--Macaulay임을 사용하면 miracle flatness로 finite flat까지
얻는다. 이 구조는 계산에서 보이던 Catalan 차수가 공명극한에서도 사라지지 않는 이유다.

---

## 4. 핵심 factorization identity

이 절이 증명의 심장이다.

### Lemma 4.1 — parity factorization

먼저 대수적 진술은 `C` 위에서 성립한다. `U,V in C[t]_{<=D}`가 독립이고

\[
\widehat{\mathcal W}_0(U,V)=0
\tag{4.1}
\]

이라고 하자. 그러면 복소 다항식 `H,P,Q`가 존재하여

\[
U(t)=H(t)P(t^2),
\qquad
V(t)=H(t)Q(t^2),
\tag{4.2}
\]

이고 `P,Q`는 서로소이며 독립이다.

**이유.** (4.1)은 `U(t)/V(t)`가 `t -> -t`에 불변임을 뜻하므로
`C(t^2)`에 속한다. `H=gcd(U,V)`를 떼고 `A=U/H`, `B=V/H`라 하자.
기약분수의 유일성으로 `A(-t)=epsilon A(t)`, `B(-t)=epsilon B(t)`이며
`epsilon in {+1,-1}`이다. `epsilon=-1`이면 서로소인 `A,B`가 둘 다 `t`로
나누어져 모순이므로 `epsilon=+1`; 따라서 `A=P(t^2)`, `B=Q(t^2)`다.
`U,V`가 실수계수이면 gcd와 기약분수를 실수 위에서 택하여 `H,P,Q in R[t]`로
잡을 수 있다. 이 마지막 real form만 §5의 부호 논증에서 사용한다.

### Lemma 4.2 — first-jet Wronski factorization

(4.2) 아래에서 (계수체는 `C`여도 된다)

\[
\boxed{
\left.\partial_c\widehat{\mathcal W}_c(U,V)\right|_{c=0}
=2t^2H(it)H(-it)\operatorname{Wr}(P,Q)(-t^2),
}
\tag{4.3}
\]

여기서

\[
\operatorname{Wr}(P,Q):=PQ'-P'Q.
\]

**직접 계산.** `z_+=e^{i phi}t`, `z_-=e^{-i phi}t`라 하면

\[
\mathcal W_\zeta(U,V)
=\frac{i}{2}\bigl(U(z_+)V(z_-)-U(z_-)V(z_+)\bigr).
\]

`phi=pi/2`에서 `z_+^2=z_-^2=-t^2`이므로 bracket의 0차항은 0이다.
`phi`로 미분한 뒤 `dc/dphi=-1`을 사용하면 정확히 (4.3)을 얻는다.

동봉 코드 `verify_resonant_factorization.py`는 임의 정수계수 `H,P,Q`에 대해
Chebyshev 계수식과 (4.3)이 **QQ에서 항등적으로 일치함**을 반복 검증한다.

---

## 5. 짝수 차원에서 resonant real fiber가 비는 이유

이제 `p`가 (2.9), (2.11)을 만족하는 **실수** Grassmannian 점이라고 가정한다.
실수 기저 `U,V`를 택하고 Lemma 4.1의 real form으로 `H,P,Q in R[t]`가 되게
(4.2)를 쓴 뒤

\[
N_H(x):=H(i\sqrt x)H(-i\sqrt x)\in\mathbb R[x]
\tag{5.1}
\]

라 하자. 실수 `x>=0`에서

\[
N_H(x)=|H(i\sqrt x)|^2\ge0.
\tag{5.2}
\]

(2.11)과 (4.3)을 비교하고 `x=t^2`를 쓰면

\[
\boxed{
N_H(x)\operatorname{Wr}(P,Q)(-x)
=\frac{p_{13}}{E(0)}E(x).
}
\tag{5.3}
\]

먼저 `p13=0`이면 좌변의 Wronskian이 0이 되어 `P,Q`가 종속이므로 불가능하다.
따라서 우변은 비영이다.

다음을 두자.

\[
h:=\deg H,
\qquad
r:=\max(\deg P,\deg Q).
\]

`deg U,deg V<=D`이므로

\[
h+2r\le D.
\tag{5.4}
\]

한편

\[
\deg N_H=h,
\qquad
\deg\operatorname{Wr}(P,Q)\le2r-2.
\]

(5.3)의 우변 차수가 `D-2`이므로

\[
D-2
=h+\deg\operatorname{Wr}(P,Q)
\le h+2r-2
\le D-2.
\tag{5.5}
\]

모든 부등식이 등호이고

\[
h+2r=D.
\tag{5.6}
\]

또 (5.3)에서 `N_H`는 squarefree 다항식 `E`의 약수다. 그러나 `E`의 모든 근은
양의 단순근이고, (5.2)에 의해 `N_H`의 양의 실근은 반드시 짝수 중복도를 갖는다.
따라서 `N_H`는 비상수일 수 없다. 즉

\[
h=0.
\tag{5.7}
\]

(5.6)은 이제

\[
2r=D.
\tag{5.8}
\]

를 준다.

그런데 `d`가 짝수이면 `D=d-1`은 홀수다. (5.8)은 불가능하다. 따라서

\[
\boxed{
\Psi_d^{-1}(\tau_E)(\mathbb R)=\varnothing
\quad(d\text{ even}).
}
\tag{5.9}
\]

이것이 parity miracle이다. Catalan 차수의 복소 fiber는 그대로 남지만, 그 real locus만
완전히 사라진다.

---

## 6. 공명극한에서 실제 유리 각도로 돌아오기

§2의 rescaled fiber equations는 `c`와 Pluecker 좌표에 대한 실수 다항식이고,
`Gr(2,d)(R)`는 compact이다.

만약 `c_n -> 0`, `c_n !=0`인 실수열과 real fiber point `p_n`이 존재한다면,
부분수열을 취해

\[
p_n\to p_0\in\operatorname{Gr}(2,d)(\mathbb R)
\]

라 할 수 있다. 연속성을 쓰면 `p_0`는 resonant real fiber에 속한다. 이는 (5.9)와
모순이다. 따라서 어떤 `epsilon_d>0`가 존재하여

\[
0<|c|<\epsilon_d
\Longrightarrow
W_\zeta^{-1}([tg])(\mathbb R)=\varnothing.
\tag{6.1}
\]

이제 (0.1)의 실수부를

\[
c_N=-\frac{2N+1}{2N^2+2N+1}
\longrightarrow0^-
\tag{6.2}
\]

라 하자. 따라서 충분히 큰 모든 `N`에서 (6.1)이 성립한다.

또 `zeta_N`은 root of unity가 아니다. 실제로 root of unity라면

\[
\zeta_N+\zeta_N^{-1}=2c_N\in\mathbb Q
\]

는 유리수 algebraic integer이므로 정수여야 한다. 그러나 `N>=1`이면 `-2<2c_N<0`이고 `2c_N=-1`도 정수방정식
`2N^2-2N-1=0`을 요구하므로 불가능하다. 따라서 (6.2)는 정수가 아니다.
따라서 모든 `d`에 대해 `(NR_d)`가 성립한다.

`GENERAL_TWO_LINE_REDUCTION.md` 주정리에 의해 real fiber의 부재는 해당
`4d-5` 프레임의 phase retrievability와 동치다. 이로써 Theorem E가 증명된다.

---

## 7. 홀수 차원: 동일 계산이 Catalan 바닥을 복원한다

`d`가 홀수이면 `D=2r`이다. §5의 논증은 여전히 `H`가 상수임을 강제하고,
(5.8)은 이제 가능하다. 모든 real resonant point는 정확히

\[
U(t)=P(t^2),
\qquad
V(t)=Q(t^2),
\qquad
\deg P,\deg Q\le r
\tag{7.1}
\]

형태이며

\[
\operatorname{Wr}(P,Q)(-x)\propto E(x).
\tag{7.2}
\]

즉 `Gr(2,r+1)`의 **고전 Wronski fiber**이고, target Wronskian의 근은

\[
-\lambda_j^2\qquad(j\notin\{a,b\})
\]

라는 서로 다른 실수들이다. Mukhin--Tarasov--Varchenko의 Shapiro theorem에 의해
이 fiber의 모든 점은 real이고, 그 scheme length는

\[
\deg\operatorname{Gr}(2,r+1)=C_{r-1}=C_{(d-3)/2}.
\tag{7.3}
\]

따라서 resonant first-jet fiber의 real count는 정확히

\[
\boxed{C_{(d-3)/2}.}
\tag{7.4}
\]

이는 프로젝트에서 관측ㆍ예측한

\[
d=5\mapsto1,
\qquad
d=7\mapsto2,
\qquad
d=9\mapsto5
\]

와 정확히 일치한다. 이 절은 single-line odd-dimensional sign floor가 왜 classical
Wronski degree로 나타나는지 구조적으로 설명한다.

주의: (7.4)는 우선 resonant first-jet fiber에 대한 정리다. distinct-root
transversality를 함께 사용하면 충분히 작은 비영 `c`에서도 이 real count가 안정적으로
유지된다. 모든 각도ㆍ모든 target에 대한 전역 하한은 별도의 orientation theorem이다.

---

## 8. 계산 및 인증에 대한 의미

### 8.1 `d=12`의 double-precision 유령 최소

resonant system의 최소 residual은 차원이 커질수록 매우 빠르게 작아진다.
현재 variable-projection 실험에서는 동일 `{2,5}` 가족에 대해 대략

- `d=6`: `~7e-3`,
- `d=8`: `~1e-6`,
- `d=10`: `~1e-10`,
- `d=12`: double precision에서 `1e-13` 이하

까지 내려간다. 그러나 Theorem E의 factorization은 짝수 `d`에서 exact real root가
없음을 보인다. 따라서 `d=12`에서 root threshold만으로 세던 값은 실제 근이 아니라
ill-conditioned ghost minimum일 수 있다. 이 현상은 `d=10`에서 이미 msolve exact
실해 0과 수치 residual `~1e-9`가 공존한 것과 같은 종류다.

### 8.2 finite `N`과 일반 정리를 구분한다

- Theorem E: 각 짝수 `d`에서 충분히 큰 `N`의 성공을 **증명**한다.
- 특정 `N`, 예컨대 `d=12,N=20`의 성공 여부: 별도 exact real-root 판정 전에는
  `CANDIDATE`다.

동봉 `generate_all_even_family.py`는 임의의 `(d,N)`에 대해

1. 표준 msolve 입력,
2. Gaussian-integer frame,
3. exact modular full-row-rank certificate

를 생성한다.

### 8.3 `N_0(d)`를 코드로 뽑는 방법

§2의 식은 `c`와 Pluecker 좌표에 대한 유리계수 다항식이다. bad-angle 집합

\[
\mathcal B_d
:=\{c\in\mathbb R:\exists p\in\operatorname{Gr}(2,d)(\mathbb R),\ F(c,p)=0\}
\]

은 semialgebraic이고 `0 notin B_d`다. 따라서 quantifier elimination, CAD,
또는 discriminant/resultant + interval isolation으로 `0` 주위의 exact rational gap을
계산할 수 있다. 그 gap이 나오면 명시적인 `N_0(d)`도 즉시 얻어진다.

즉 일반 증명은 비계산적 존재론에 머무르지 않는다. finite-dimensional exact
elimination 문제로 threshold를 추출할 수 있다.

---

## 9. 독립 검증 파일

- `verify_resonant_factorization.py`  
  Chebyshev coefficient derivative와 closed factorization (4.3)을 임의 정수 다항식
  24세트에서 exact `QQ` 항등식으로 검증한다. target factorization (1.2)--(1.5)도
  `D=3,5,7,9,11,13`에서 exact 검증한다.
- `resonant_factorization_check.json`  
  위 실행 기록.
- `audit_all_even_theorem.py` / `all_even_theorem_audit.json`  
  factorizationㆍtargetㆍ피타고라스 항등식뿐 아니라, `d=8,N=6,omit={2,5}`에서
  새 일반 생성기의 표준 다항식들이 독립 `d=8` 재구축과 primitive support까지
  완전히 일치함을 exact 확인한다.
- `resonant_first_jet.py`  
  first-jet chart의 numerical diagnostic. **absence certificate는 아니며**, ghost-minimum
  분석용이다.
- `generate_all_even_family.py`  
  임의 짝수 `d`와 `N`에서 standard `.ms`, Gaussian-integer frame, modular exact rank
  certificate를 생성한다.
- `all_even_candidates/d12_N20_omit2_5.ms`  
  다음 exact queue용 `d=12,m=43,N=20` 입력. Theorem E와 별개로 이 finite `N`은 아직
  exact real-root 판정 전의 candidate이다.

---

## 10. 명제 규율

1. **확정:** 모든 짝수 `d>=4`에서 `PR(d)`와 `m_C(d)<=4d-5`.
2. **확정:** resonant first-jet map `Psi_d`의 base-point-freeness와 Catalan degree.
3. **확정:** 지정 squarefree-positive-root target의 resonant real fiber는 짝수 `d`에서 empty.
4. **문헌 정리 사용:** 홀수 `d`에서 real count `C_{(d-3)/2}`는 classical Wronski
   fiber 식별 + Mukhin--Tarasov--Varchenko theorem을 사용한다.
5. **미확정:** `d=12,N=20`처럼 특정 finite `N`의 exact real-root count.
6. **미완료:** 일반식으로 쓴 정량적 `N_0(d)` bound. 존재와 exact 계산 가능성은
   증명되었지만 닫힌형식 상한은 아직 없다.
