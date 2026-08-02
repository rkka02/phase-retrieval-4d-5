# Character-zero lifting theorem
## 정확한 split–Wronski 사전, binary character-zero 실현, root-budget 경계 인증에 의한 유리각 lift

- **프로젝트:** `phase-retrieval-formulation`
- **작성일:** 2026-08-02
- **기준 규약:** `CONVENTION_v2.5_snapshot.md`
- **대상:** 논문 1(완전 분류)의 홀수차원 half-turn degeneration 원고·형식검증
- **증명 상태:** 아래 Theorem A, B, C는 명시된 가정 아래 완결. exact 계산은 본 디렉터리의 두 독립 검증기가 재현한다.

---

## 0. 판정 요약

요청된 원래 문장에는 서로 다른 세 명제가 한데 묶여 있었다.

1. half-turn top initial scheme이 더 작은 Grassmannian의 Wronski–Schubert 문제라는 명제;
2. 그 실 signed degree가 symmetric-group character라는 명제;
3. character가 0이고 경계가 사라지면 실제 유리각에서 ambiguity가 없다는 lifting 명제.

정확히 조사하면 다음 수정이 필수다.

> **수정 1 — \(\mu\)는 line-block 크기가 아니다.**  
> split 배치 \((s_\nu,\rho_\nu)\)가 만드는 1차 보간행렬의 1차원 kernel에서 다항식 \(E_B\)를 계산한 뒤, \(E_B\)의 실근과 비실 켤레근쌍을 세어
> \[
> \mu_B=(2^q,1^r)
> \]
> 를 정한다. 같은 직선 위에 몇 점을 두었는지만으로 \(\mu\)는 결정되지 않는다.

> **수정 2 — ordinary real Wronski degree에 쓰이는 \(\mu\)는 binary root-orbit label이다.**  
> Levinson–Purbhoo의 real-root chamber는 part가 \(1\) 또는 \(2\)인
> \(\mu=(2^q,1^r)\)만을 다룬다. 이는 \(N\)개의 simple Schubert divisor를
> real roots와 non-real conjugate pairs로 묶은 orbit label이지, codimension
> \(\mu_j\)의 Schubert conditions 목록이 아니다. \((3,1^7)\) 같은 part \(3\)은
> 이 real-root degree theorem의 cycle type이 아니며 별도의 cyclic/confluent 이론이 필요하다.

> **수정 3 — \(\chi=0\)은 주어진 target의 실점 부재를 뜻하지 않는다.**  
> signed degree가 0이라는 뜻일 뿐이다. 실제로 본 문서 §8은 같은 \(\mu=(2,1,1)\), 같은 \(\chi=0\)인데 lower real fiber가 2개인 exact 예와 0개인 exact 예를 함께 제시한다.

다만 두 행 직사각형 \(\lambda=(n,n)\)에는 더 강한 올바른 명제가 성립한다.

> **Binary character-zero top realization.**  
> \(\mu=(2^q,1^r)\vdash 2n\)에 대해
> \[
> \chi^{(n,n)}(\mu)=0
> \]
> 이라는 조건은 “그 root chamber 안에서 real Wronski fiber가 빈 **어떤 유리 target을 선택할 수 있다**”와 동치다.

따라서 character는 임의의 배치를 자동 인증하는 판정기가 아니라, **빈 top target을 설계할 수 있는 chamber를 고르는 완전한 선택 규칙**이다. 실제 split architecture가 그 target을 실현하는지는 아래의 보간행렬로 exact하게 확인해야 한다.

본 문서가 확정하는 정리는 다음 세 개다.

- **Theorem A:** half-turn split의 top initial scheme에 대한 exact interpolation/Wronski 사전.
- **Theorem B:** binary \(\mu\)에 대한 character-zero top realization의 필요충분성.
- **Theorem C:** 완전한 root-budget boundary certificate가 주어졌을 때 rational-angle lift.

이 셋을 결합하면 사용자가 요청한 “top character 0 + 경계 소거 \(\Rightarrow\) 유리각 lift”가 정확한 형태로 성립한다.

---

## 1. 표기와 half-turn 유리각 가족

홀수
\[
d=2e-1\ge5
\]
를 고정하고
\[
n:=e-2=\frac{d-3}{2},
\qquad
N:=2n=d-3,
\qquad
M:=2d-4=2N+2
\]
라 둔다. lower Grassmannian은
\[
Y_d:=\operatorname{Gr}\!\left(2,e\right)
=\operatorname{Gr}\!\left(2,\frac{d+1}{2}\right),
\]
그 Wronski target의 차수는 \(N\), 직사각형 표현은 \(S^{(n,n)}\)이다.

고차원 다항식 공간을
\[
V_d:=\mathbb R[t]_{\le d-1}
\]
라 하고, 계수 \(u_j,v_j\)를
\[
U(t)=\sum_{j=0}^{d-1}u_jt^j,
\qquad
V(t)=\sum_{j=0}^{d-1}v_jt^j
\]
로 쓴다.

### 1.1 normalized multiplicative Wronskian

\(\zeta=e^{\mathrm i\varphi}\), \(c=\cos\varphi\), \(\sin\varphi>0\)라 하자. Chebyshev 제2종 다항식을 \(\mathsf U_k\)라 쓰면 프로젝트 T6의 normalized q-Wronskian은 0-based index로
\[
\widehat{\mathcal W}_c(U,V)(t)
=
\sum_{0\le i<j\le d-1}
\mathsf U_{j-i-1}(c)
\bigl(u_iv_j-u_jv_i\bigr)t^{i+j}.
\tag{1.1}
\]
이는 `CONVENTION`의 1-based 식과 같은 식이다.

### 1.2 split datum

half-turn에서 합쳐질 회전선 배치를
\[
B=\bigl((s_\nu,\rho_\nu)\bigr)_{\nu=1}^{M},
\qquad
s_\nu\in\mathbb Q^\times,
\quad
\rho_\nu\in\mathbb Q^\times
\tag{1.2}
\]
로 쓴다. \(s_\nu\)는 선 위의 실수 매개변수, \(\rho_\nu\)는 그 선이 \(\zeta=\mathrm i\)에서 벗어나는 1차 속도다. 같은 \(\rho\)를 갖는 점들은 같은 moving line에 놓인다.

각 \(\rho\)에 대해
\[
u=\frac{\rho\varepsilon}{2},
\qquad
\boxed{
\zeta_\rho(\varepsilon)
=
\frac{2u+\mathrm i(1-u^2)}{1+u^2}
}
\tag{1.3}
\]
라 둔다. 그러면
\[
|\zeta_\rho(\varepsilon)|=1,
\qquad
\zeta_\rho(0)=\mathrm i,
\qquad
\left.\frac{d}{d\varepsilon}\Re\zeta_\rho(\varepsilon)\right|_{0}=\rho.
\tag{1.4}
\]
또 \(\rho,\varepsilon\in\mathbb Q\)이면 \(\zeta_\rho(\varepsilon)\in\mathbb Q(\mathrm i)\)이다.

full-flip incidence의 각 식은
\[
\widehat{\mathcal W}_{c_\nu(\varepsilon)}(U,V)(s_\nu)=0,
\qquad
c_\nu(\varepsilon):=\Re\zeta_{\rho_\nu}(\varepsilon).
\tag{1.5}
\]

---

## 2. base forcing과 top parity stratum

\(c=0\)에서는 \(\mathsf U_k(0)=0\)가 \(k\) 홀수일 때 성립하므로 (1.1)은 홀수다항식이다.

\[
\widehat{\mathcal W}_0(U,V)(t)=tR(t^2),
\qquad
\deg R\le d-2.
\tag{2.1}
\]

다음 행렬을 정의한다.

\[
\mathcal O_B
:=
\bigl[s_\nu(s_\nu^2)^k\bigr]_{
1\le\nu\le M,\ 0\le k\le d-2}
\in\mathbb Q^{M\times(d-1)}.
\tag{2.2}
\]

### Definition 2.1 — base-forcing 조건

\[
\boxed{\operatorname{rank}\mathcal O_B=d-1.}
\tag{BF}
\]

(BF)이면 (1.5)의 special fiber는 \(R=0\), 즉
\[
\widehat{\mathcal W}_0(U,V)\equiv0
\tag{2.3}
\]
를 강제한다.

프로젝트 T6의 parity factorization lemma에 따라, 독립인 \(U,V\)가 (2.3)을 만족하면
\[
U(t)=H(t)P(t^2),
\qquad
V(t)=H(t)Q(t^2)
\tag{2.4}
\]
로 쓸 수 있다. \(P,Q\)는 서로소이고 선형독립이다.

- \(H\)가 상수인 성분을 **top parity stratum**이라 부른다.
- \(\deg H>0\), 또는 원래 zero-flip 분해에서 차수가 떨어지는 성분은 **proper boundary strata**로 보낸다.

Top에서는
\[
U=P(t^2),
\qquad
V=Q(t^2),
\qquad
P,Q\in\mathbb R[x]_{\le e-1},
\tag{2.5}
\]
이므로 정확히 \(Y_d=\operatorname{Gr}(2,e)\)를 얻는다.

---

## 3. split geometry의 정확한 first-jet 식

Top point \(L=\langle P,Q\rangle\in Y_d\) 근방에서 odd normal deformation을
\[
\begin{aligned}
U_\varepsilon(t)
&=P(t^2)+\varepsilon tA(t^2)+O(\varepsilon^2),\\
V_\varepsilon(t)
&=Q(t^2)+\varepsilon tB(t^2)+O(\varepsilon^2),
\end{aligned}
\tag{3.1}
\]
로 쓴다. 여기서
\[
A,B\in\mathbb R[x]_{\le e-2}.
\]

다음 두 다항식을 둔다.

\[
\boxed{
C_{L,A,B}(x)
:=P(-x)B(-x)-A(-x)Q(-x),
}
\tag{3.2}
\]

\[
\boxed{
E_L(x)
:=\operatorname{Wr}(P,Q)(-x),
\qquad
\operatorname{Wr}(P,Q):=PQ'-P'Q.
}
\tag{3.3}
\]

차수는
\[
\deg C_{L,A,B}\le d-2=N+1,
\qquad
\deg E_L\le d-3=N.
\tag{3.4}
\]

### Lemma 3.1 — combined first-jet identity

각 \((s_\nu,\rho_\nu)\)에 대해
\[
\boxed{
\widehat{\mathcal W}_{c_\nu(\varepsilon)}
(U_\varepsilon,V_\varepsilon)(s_\nu)
=
\varepsilon
\left[
 s_\nu C_{L,A,B}(s_\nu^2)
 +2\rho_\nu s_\nu^2E_L(s_\nu^2)
\right]
+O(\varepsilon^2).
}
\tag{3.5}
\]

따라서 \(s_\nu\ne0\)로 나누면 top initial equation은
\[
\boxed{
C_{L,A,B}(s_\nu^2)
+2\rho_\nu s_\nu E_L(s_\nu^2)=0.
}
\tag{3.6}
\]

#### 증명

먼저 angle을 고정해 \(c=0\), 즉 \(\zeta=\mathrm i\)에서 odd normal variation만 본다. \(x=t^2\)라 쓰면
\[
\begin{aligned}
U_\varepsilon(\mathrm it)
 &=P(-x)+\varepsilon\mathrm i tA(-x)+O(\varepsilon^2),\\
U_\varepsilon(-\mathrm it)
 &=P(-x)-\varepsilon\mathrm i tA(-x)+O(\varepsilon^2),
\end{aligned}
\]
이고 \(V\)에도 같은 식이 성립한다. multiplicative Wronskian의 정의에 직접 대입하면
\[
\left.\partial_\varepsilon
\widehat{\mathcal W}_{0}(U_\varepsilon,V_\varepsilon)(t)
\right|_{\varepsilon=0}
=
t\bigl(P(-x)B(-x)-A(-x)Q(-x)\bigr)
=tC_{L,A,B}(x).
\tag{3.7}
\]

한편 T6의 first-jet factorization에 \(H=1\)을 넣으면
\[
\left.\partial_c\widehat{\mathcal W}_{c}(P(t^2),Q(t^2))(t)
\right|_{c=0}
=2t^2\operatorname{Wr}(P,Q)(-t^2)
=2t^2E_L(t^2).
\tag{3.8}
\]

(1.4)에서 \(c_\nu(\varepsilon)=\rho_\nu\varepsilon+O(\varepsilon^2)\)이므로 (3.7), (3.8)을 합치면 (3.5)가 나온다. ∎

### Lemma 3.2 — basis invariance와 odd normal bundle

Even/odd subspaces를
\[
\mathcal E=\mathbb R[t^2]_{\le e-1},
\qquad
\mathcal O=t\mathbb R[t^2]_{\le e-2}
\]
라 하면 \(V_d=\mathcal E\oplus\mathcal O\)이고
\[
N_{Y_d/\operatorname{Gr}(2,V_d),L}
\cong\operatorname{Hom}(L,\mathcal O).
\tag{3.9}
\]
따라서 \((A,B)\)는 basis를 고른 표현일 뿐, odd normal vector 자체는 intrinsic하다.

실제로 \(g\in\operatorname{GL}_2\)로
\[
(\widetilde P,\widetilde Q)=(P,Q)g,
\qquad
(\widetilde A,\widetilde B)=(A,B)g
\tag{3.10}
\]
라 바꾸면 determinant의 alternating 성질로
\[
\widetilde C=(\det g)C,
\qquad
\widetilde E=(\det g)E.
\tag{3.11}
\]
따라서 projective kernel relation \([C:E]=[C_B:E_B]\), Wronski target \([E]\),
그리고 그 위의 odd normal vector는 basis choice와 무관하다. ∎

---

## 4. 보간행렬과 top initial scheme

\(x_\nu:=s_\nu^2\)라 두고, 미지수 coefficient vector를
\[
(C_0,\ldots,C_{N+1},E_0,\ldots,E_N)
\tag{4.1}
\]
로 배열한다. Lemma 3.1의 전 식을 모은 행렬은
\[
\boxed{
\mathcal M_B
=
\left[
\begin{array}{cccc|cccc}
1&x_\nu&\cdots&x_\nu^{N+1}
&2\rho_\nu s_\nu&2\rho_\nu s_\nu x_\nu&\cdots&2\rho_\nu s_\nu x_\nu^N
\end{array}
\right]_{\nu=1}^{M}.
}
\tag{4.2}
\]

크기는
\[
M\times(M+1)=(2N+2)\times(2N+3)
\]
이다.

### Definition 4.1 — interpolation-kernel 조건

\[
\boxed{
\operatorname{rank}\mathcal M_B=M,
\quad
\ker\mathcal M_B=\mathbb Q(C_B,E_B),
\quad
\deg E_B=N.
}
\tag{IK}
\]

필요하면 \(E_B\)를 monic으로 정규화한다.

### Definition 4.2 — top initial scheme의 의미

여기서 **top initial scheme**은 raw special fiber
\(\varepsilon=0\) 자체가 아니다. Raw fiber의 top support는 excess-dimensional한
\(Y_d\) 전체다. 우리가 쓰는 것은 다음과 같은 deformation-to-normal-cone의 top chart다.

1. ambient incidence family를 center \(Y_d\times\{0\}\)을 따라 blow up한다.
2. proper parity/root-loss boundary ideal을 saturation한다.
3. \(\varepsilon\)-chart에서 normal coordinate를 \(z=\varepsilon\eta\)로 쓰고 strict transform을 취한다.
4. 그 strict transform의 \(\varepsilon=0\) fiber에서 \(Y_d\) 위에 놓인 성분을
   \(\operatorname{Init}^{\mathrm{top}}_B\)라 한다.

동치적으로, affine chart에서는 normal displacement를
\(\varepsilon(A,B)\)로 쓰고 원래 식을 \(\varepsilon\)로 나눈 뒤
\(\varepsilon=0\)을 대입하여 얻는 first-normal-cone scheme이다. Lemma 3.1의
식 (3.6)이 바로 이 scheme의 방정식이다. 이 정의를 써야 raw fiber의
\(Y_d(\mathbb R)\neq\varnothing\)와 top obstruction을 혼동하지 않는다.

### Lemma 4.3 — normal map은 동형이다

\(L=\langle P,Q\rangle\in Y_d\)가

1. \(P,Q\) 서로소,
2. \(\max(\deg P,\deg Q)=e-1\)

을 만족하면
\[
\Theta_L:
\mathbb R[x]_{\le e-2}^{\oplus2}
\longrightarrow
\mathbb R[x]_{\le d-2},
\qquad
(A,B)\longmapsto P(-x)B(-x)-A(-x)Q(-x)
\tag{4.3}
\]
는 선형동형이다.

#### 증명

kernel에서 \(PB=AQ\)라 하자. \(\gcd(P,Q)=1\)이므로
\[
A=PR,
\qquad
B=QR
\]
인 다항식 \(R\)가 존재한다. \(P\) 또는 \(Q\)의 차수가 \(e-1\)이고 \(A,B\)의 차수는 \(e-2\) 이하이므로 \(R=0\)이다. 따라서 \(\Theta_L\)는 injective다. 양변의 차원은 모두
\[
2(e-1)=2e-2=d-1
\]
이므로 동형이다. ∎

### Definition 4.4 — Wronski regularity

고전적 Wronski map을
\[
\operatorname{Wr}:\operatorname{Gr}(2,e)_{\mathbb C}
\longrightarrow \mathbb P^N_{\mathbb C}
\tag{4.4a}
\]
라 하자. 다음 조건을 \((REG)_B\)라 쓴다.

\[
\boxed{
E_B\text{가 squarefree이고, }
[E_B(-\,\cdot)]\text{가 }\operatorname{Wr}\text{의 complex regular value이다.}
}
\tag{REG}
\]

동치적으로 Wronski fiber는 Catalan 길이
\(C_n=\frac1{n+1}\binom{2n}{n}\)의 reduced finite scheme이다.
(REG)는 first-normal scheme을 계산하는 데 필수는 아니지만, 그것을 strict transform의
횡단적인 top special component로 식별하고 nearby branch를 Jacobian criterion으로
추적할 때 쓰는 안전한 genericity 조건이다.

### Theorem A — exact split–Wronski dictionary

다음을 가정하자.

1. \(d=2e-1\ge5\);
2. split datum \(B\)가 (BF), (IK)를 만족한다;
3. \(E_B\)가 squarefree이다.

그러면 Definition 4.2의 **top initial scheme**은
\[
\boxed{
\operatorname{Init}^{\mathrm{top}}_B
\cong
\left\{
L=\langle P,Q\rangle\in\operatorname{Gr}(2,e):
\operatorname{Wr}(P,Q)(-x)\propto E_B(x)
\right\}.
}
\tag{4.4}
\]
즉 \(\operatorname{Gr}(2,e)\)의 classical Wronski fiber와 scheme-isomorphic하다.
각 lower point 위의 odd normal direction은 scheme-theoretically 유일하다.

추가로 \((REG)_B\)가 성립하면 이 top initial scheme은 reduced이고, incidence family의
normal-cone strict transform은 각 top point에서 \(\varepsilon\)-축에 대해 étale하다.
따라서 이 경우 (4.4)는 단순한 set-theoretic first-order 필요조건이 아니라, 실제 strict
transform의 횡단적 top special component다.

#### 증명

(BF)는 raw special top support를 \(Y_d\)에 넣는다. Lemma 3.1에 의해
Definition 4.2의 normal-cone equation은
\[
\mathcal M_B(C_{L,A,B},E_L)=0.
\tag{4.5}
\]
(IK)로부터
\[
(C_{L,A,B},E_L)=\lambda(C_B,E_B)
\tag{4.6}
\]
인 \(\lambda\)가 존재한다. \(P,Q\)는 독립이므로 characteristic zero에서
\(\operatorname{Wr}(P,Q)\not\equiv0\), 즉 \(E_L\ne0\)다. 따라서
\(\lambda\ne0\)이고
\[
E_L\propto E_B.
\tag{4.7}
\]
특히 \(E_L\)의 차수는 \(N\)이다.

이 fiber의 closed point에서 \(P,Q\)가 공통인수 \(R\)를 가지면
\(\operatorname{Wr}(P,Q)\)는 \(R^2\)로 나누어져 squarefree target을 만들 수 없다.
따라서 모든 closed point에서 \(P,Q\)는 서로소다. 또 Wronskian 차수가
\(N=2e-4\)이므로 \(P,Q\) 중 하나는 차수 \(e-1\)이다. Lemma 4.3에 의해
normal map \(\Theta_L\)는 각 closed point에서 가역이다.

이 가역성은 fiber의 유한 coordinate ring에서도 유지된다. 실제로
\(\det\Theta\)는 fiber의 모든 maximal ideal에서 0이 아니므로 그 Artinian ring에서
unit이다. 따라서 (4.6)은 normal variables \((A,B)\)를 lower variables의 함수로
유일하게 소거하며, top normal-cone coordinate ring은 lower Wronski-fiber coordinate
ring과 동일하다. 즉 projection은 scheme-isomorphism이고 (4.4)가 성립한다.

마지막으로 (REG)를 가정하자. \(Y_d\)의 국소좌표를 \(y\), normal 좌표를
\(z\)라 하자. (BF)와 Lemma 4.3을 합치면 \(D_zF(y,0,0)\)의 rank가 normal dimension
\(N+2=d-1\)임을 뜻한다. 따라서 row operation과 implicit-function theorem으로
\(N+2\)개 식을 풀어 \(z=\varepsilon\Psi(y,\varepsilon)\)로 쓸 수 있다.
나머지 \(N\)개 strict-transform 식을 \(\varepsilon\)로 나눈 special value는
(4.5)--(4.7), 즉 local Wronski target equation이다. (REG)는 이 식들의
\(y\)-Jacobian rank가 \(N\)임을 뜻한다. Jacobian criterion을 적용하면 strict
transform은 top point에서 매끄럽고 parameter projection은 étale하다. ∎

### 4.1 이 정리가 주는 정확한 “split \(\leftrightarrow\) target” 사전

\[
\boxed{
B=((s_\nu,\rho_\nu))
\longmapsto
\ker\mathcal M_B=\mathbb Q(C_B,E_B)
\longmapsto
[E_B]
\longmapsto
\text{lower Wronski/Schubert problem}.
}
\tag{4.8}
\]

이것이 요청된 정확한 사전이다. line 수, 각 line의 점 수, “합류 블록 크기”만으로 \(\mu\)를 읽는 더 짧은 사전은 일반적으로 존재하지 않는다.

---

## 5. Wronski fiber와 Schubert problem, 그리고 \(\mu\)

\(E_B\)의 복소근을 \(\alpha_1,\ldots,\alpha_N\)라 하자. (4.4)의 식은
\[
\operatorname{Wr}(P,Q)(-\alpha_j)=0
\tag{5.1}
\]
를 뜻한다.

한 점 \(y\in\mathbb C\)에 대해
\[
\operatorname{Wr}(P,Q)(y)=0
\]
이면
\[
\det
\begin{pmatrix}
P(y)&Q(y)\\
P'(y)&Q'(y)
\end{pmatrix}=0.
\]
따라서 어떤 \((a,b)\ne(0,0)\)에 대해
\[
f=aP+bQ,
\qquad
f(y)=f'(y)=0
\]
가 된다. 이는 \(L=\langle P,Q\rangle\)가 \(y\)에서의 osculating Schubert divisor \(X_{\square}(y)\)에 속한다는 뜻이다. 역도 즉시 성립한다.

따라서 복소 scheme으로
\[
\boxed{
\operatorname{Wr}^{-1}([E_B(-\,\cdot)])
=
\bigcap_{j=1}^{N}X_{\square}(-\alpha_j).
}
\tag{5.2}
\]

\(E_B\)의 차수가 정확히 \(N\)이므로 target은 infinity에 root를 갖지 않고,
해당 fiber는 Levinson--Purbhoo의 rectangular cell \(X^{(n,n)}\) 안에 놓인다.

중요하게도 복소 Schubert problem은 항상 \(N\)개의 simple osculating divisor
\(X_{\square}\)의 교차다. \(\mu_j\) 크기의 Schubert condition
\(X_{(\mu_j)}\)들을 교차하는 문제가 아니다. 따라서 “\(\mu\)-Schubert problem”이라는
말은 오직
\[
\text{the }X_{\square}^{N}\text{ problem over the real root chamber }P_N(\mu)
\tag{5.2a}
\]
의 약칭으로만 사용해야 한다. 여기서 \(\mu\)는 Schubert codimension 묶음이 아니라,
**real target의 root-orbit type**이다.

### Definition 5.1 — binary root-orbit type

\(E_B\in\mathbb R[x]\)가 squarefree이고

- 서로 다른 실근이 \(r\)개,
- 비실 켤레근쌍이 \(q\)개

이면
\[
\boxed{
\mu_B:=(2^q,1^r)\vdash N,
\qquad
2q+r=N.
}
\tag{5.3}
\]

각 part \(1\)은 실근 하나, part \(2\)는 비실 켤레쌍 하나다.

Levinson–Purbhoo의 character orientation을 쓰면 이 real-root chamber에서 restricted Wronski map의 signed degree는
\[
\boxed{
\deg_{\mathbb R}^{\mathrm{char}}\operatorname{Wr}
=
\chi^{(n,n)}(\mu_B).
}
\tag{5.4}
\]

### Lemma 5.2 — two-row character 공식

임의의 partition \(\mu=(\mu_1,\ldots,\mu_k)\vdash2n\)에 대해
\[
\boxed{
\chi^{(n,n)}(\mu)
=
[x^n]\prod_{j=1}^{k}(1+x^{\mu_j})
-
[x^{n-1}]\prod_{j=1}^{k}(1+x^{\mu_j}).
}
\tag{5.5}
\]

#### 증명

\(S_{2n}\)가 \(k\)-원소 부분집합에 작용하는 permutation character를 \(\pi_k\)라 하자. cycle type이 \(\mu\)인 permutation이 고정하는 \(k\)-부분집합은 각 cycle을 통째로 포함하거나 버려서 얻으므로
\[
\pi_k(\mu)=[x^k]\prod_j(1+x^{\mu_j}).
\tag{5.6}
\]
Young rule에 의해
\[
\pi_n=\sum_{j=0}^{n}\chi^{(2n-j,j)},
\qquad
\pi_{n-1}=\sum_{j=0}^{n-1}\chi^{(2n-j,j)}.
\]
차를 취하면 \(\pi_n-\pi_{n-1}=\chi^{(n,n)}\)이고 (5.5)가 나온다. ∎

---

## 6. line 배치, matching pair, 합류 블록의 정확한 해석

### 6.1 같은 line

같은 \(\rho\)를 가진 여러 \(s\)는 같은 \(\zeta_\rho(\varepsilon)\)-line 위에 있다. 그러나 그 line의 점 개수는 \(E_B\)의 root type을 직접 정하지 않는다. 모든 행을 모아 \(\ker\mathcal M_B\)를 계산해야 한다.

### 6.2 matching-pair lemma

\(+s\)와 \(-s\)가 각각 slope \(\rho_+\), \(\rho_-\)인 line에 놓였다고 하자. (3.6)은
\[
C(s^2)+2\rho_+sE(s^2)=0,
\tag{6.1}
\]
\[
C(s^2)-2\rho_-sE(s^2)=0.
\tag{6.2}
\]
두 식의 차를 취하면
\[
2s(\rho_++\rho_-)E(s^2)=0.
\tag{6.3}
\]
따라서
\[
\boxed{
\rho_++\rho_-\ne0
\quad\Longrightarrow\quad
E(s^2)=C(s^2)=0.
}
\tag{6.4}
\]

즉 같은 방향 또는 일반적인 서로 다른 방향으로 움직이는 \(\pm s\) pair는 lower target에 **실근 \(s^2\)**를 강제한다. 반대로 \(\rho_-=-\rho_+\)이면 두 행이 같아질 수 있으며, 이는 “part \(2\)”를 만드는 것이 아니라 rank 손실을 일으킨다.

### 6.3 합류(confluent) 블록

같은 slope \(\rho\)에서 \(m\)개의 sample이 \(s\)로 합류하는 flat limit을 취하면
\[
F_\rho(t):=tC(t^2)+2\rho t^2E(t^2)
\tag{6.5}
\]
에 대한 Hermite 조건
\[
F_\rho^{(j)}(s)=0,
\qquad
j=0,\ldots,m-1
\tag{6.6}
\]
이 생긴다. 이것은 보간행렬의 confluent row block이다.

중요하게도
\[
\boxed{
\text{합류 블록 크기 }m
\not\equiv
\text{LP cycle part }m.
}
\tag{6.7}
\]
\(\mu_B\)는 여전히 최종 kernel polynomial \(E_B\)의 실근/켤레근쌍으로 계산한다.

### 6.4 inverse dictionary — 임의의 유리 target을 split으로 실현

다음은 exact한 역방향 사전이다.

### Proposition 6.1 — rational target realization

\(N=d-3\)라 하고
\[
E\in\mathbb Q[x],\quad \deg E=N,
\qquad
C\in\mathbb Q[x],\quad \deg C\le N+1,
\qquad
\gcd(C,E)=1
\tag{6.8}
\]
라 하자. \(C(s_i^2)E(s_i^2)\ne0\)인 서로 다른 양의 유리수
\[
s_1,\ldots,s_{2N+2}
\]
를 택하고
\[
\boxed{
\rho_i:=-\frac{C(s_i^2)}{2s_iE(s_i^2)}\in\mathbb Q^\times
}
\tag{6.9}
\]
라 두면, 이 split datum은 (BF), (IK)를 만족하고
\[
\ker\mathcal M_B=\mathbb Q(C,E).
\tag{6.10}
\]

#### 증명

(6.9)에 의해 \((C,E)\)는 모든 row equation을 만족한다. 다른 kernel vector \((C',E')\)가 있으면
\[
C'(s_i^2)E(s_i^2)-C(s_i^2)E'(s_i^2)=0
\]
이다. 다항식
\[
D(x):=C'(x)E(x)-C(x)E'(x)
\]
의 차수는 \(2N+1\) 이하인데 서로 다른 \(2N+2\)개의 \(s_i^2\)에서 0이므로 \(D\equiv0\)이다. \(\gcd(C,E)=1\)와 차수 제한으로 \(E'=\lambda E\), \(C'=\lambda C\)가 된다. 따라서 kernel은 1차원이다.

한편 positive distinct \(s_i\)에서는 \(x_i=s_i^2\)가 서로 다르고, \(\mathcal O_B\)는 nonzero row scaling을 한 Vandermonde 행렬이므로 rank \(d-1=N+2\)다. ∎

따라서 line 수를 제한하지 않으면 모든 유리 Wronski target을 split first jet으로 실현할 수 있다. 반면 “두 line”, “defect-1”, “defect-3” 같은 제한된 architecture에서는 (4.2)가 강한 추가 제약을 주므로, 그때는 kernel을 실제 계산해야 한다.

---

## 7. Binary character-zero top realization theorem

이 절은 character-zero가 정확히 무엇을 보장하는지 완전히 정리한다.

### Theorem B — binary character-zero의 필요충분성

\(n\ge1\), \(N=2n\), \(\mu=(2^q,1^r)\vdash N\)라 하자. 다음은 동치다.

1. \(\chi^{(n,n)}(\mu)=0\).
2. root-orbit type이 \(\mu\)인 \(E\in\mathbb Q[x]\), \(\deg E=N\)가 존재하여
   \(E\)가 squarefree이고 \([E]\)가 complex Wronski regular value이며,
   \[
   \operatorname{Wr}^{-1}([E])\bigl(\mathbb R\bigr)=\varnothing
   \quad\text{in }\operatorname{Gr}(2,n+2).
   \tag{7.1}
   \]
3. 어떤 rational split datum \(B\)가 (BF), (IK), (REG)를 만족하고
   \(\mu_B=\mu\)이며, 그 top initial scheme의 real locus가 비어 있다.

여기서 Theorem A의 sign convention 때문에 split kernel polynomial은 필요하면
\(E(-x)\)로 취한다. \(x\mapsto-x\)는 root-orbit type과 real-fiber emptiness를
바꾸지 않는다.

#### 증명

**(2) \(\Rightarrow\) (1).**  
Levinson--Purbhoo의 degree theorem과 lower bound는 root chamber \(\mu\)의 모든
squarefree target에 대해, algebraic multiplicity를 포함하여
\[
|\chi^{(n,n)}(\mu)|
\le
\#\operatorname{Wr}^{-1}([E])(\mathbb R)
\tag{7.2}
\]
를 준다. 우변이 0이면 character도 0이다.

**(1) \(\Rightarrow\) (2).**  
Levinson--Purbhoo Theorem 5.1과 Example 5.2(iv)는 \(\lambda\)가 두 part를 가지면
모든 binary \(\mu\)에서 lower bound가 sharp임을 준다. 따라서 root type
\(\mu\)인 어떤 \(E_0\in\mathbb R[x]\)에 대해
\[
\#\operatorname{Wr}^{-1}([E_0])(\mathbb R)
=
|\chi^{(n,n)}(\mu)|=0
\tag{7.3}
\]
이다. 논문의 \(P_N(\mu)\) 정의상 \(E_0\)는 이미 squarefree다.

이제 monic affine chart에서 계수공간을 본다. 실 Grassmannian은 compact이고
projective Wronski map은 proper이므로
\(\operatorname{Wr}(\operatorname{Gr}(2,n+2)(\mathbb R))\)는 closed다.
따라서 real-preimage-free target들의 집합 \(U_{\mathrm{empty}}\)는 open이고
\([E_0]\in U_{\mathrm{empty}}\)다. Root type \(\mu\)도 discriminant를 피하는
open condition이다.

한편 characteristic zero의 Wronski map은 finite하고 generically étale이므로 complex
critical values의 branch locus는 proper algebraic closed subset이다. 따라서 regular
values는 Euclidean dense open이다. 그러므로 \(E_0\)의 임의로 작은 이웃 안에서
동시에

- 같은 binary root type \(\mu\),
- empty real fiber,
- complex regular value

를 만족하는 실 target을 고를 수 있다. 유리 coefficient points는 이 affine
coefficient space에서 조밀하고 branch locus는 proper algebraic subset이므로, 같은
open set 안에서 \(E\in\mathbb Q[x]\)를 고를 수 있다. 이것이 (2)다.

**(2) \(\Rightarrow\) (3).**  
Proposition 6.1에서 \(C=1\)을 택하고 적절한 유리 sample을 고르면
\(E(-x)\)를 kernel target으로 갖는 rational split datum을 얻는다. (BF), (IK)는
Proposition 6.1이 주고, (REG)는 (2)에서 왔다. Theorem A가 top initial scheme을 그
Wronski fiber와 scheme-isomorphic하게 식별하므로 real locus가 비어 있다.

**(3) \(\Rightarrow\) (2).**  
Theorem A를 적용하고 \(x\mapsto-x\)를 되돌리면 된다. (REG)가 squarefreeness와
complex regularity를 함께 준다. ∎

### 7.1 정확한 의미

Theorem B가 주는 것은
\[
\boxed{
\chi=0
\iff
\text{그 binary chamber 안에서 빈 top target을 설계할 수 있음}
}
\tag{7.4}
\]
이다.

다음은 거짓이다.
\[
\boxed{
\chi=0
\centernot\Longrightarrow
\text{그 chamber의 모든 target이 빈 fiber를 가짐}.
}
\tag{7.5}
\]

따라서 실제 architecture의 인증 순서는 반드시
\[
B
\to
\mathcal M_B
\to
E_B
\to
\mu_B
\to
\text{real-fiber certificate}
\tag{7.6}
\]
여야 한다.

---

## 8. \(d=7\) exact 판별: 같은 \(\chi=0\), 서로 다른 real fiber

여기서는 \(d=7\), \(e=4\), \(n=2\), \(N=4\)다. lower problem은 \(\operatorname{Gr}(2,4)\)이고 복소 fiber 길이는 \(C_2=2\)다.

### 8.1 \(\operatorname{Gr}(2,4)\)의 exact fiber discriminant

\[
E(x)=e_0+e_1x+e_2x^2+e_3x^3+e_4x^4
\tag{8.1}
\]
라 하자. Plücker coordinates를 \(p_{ij}\), \(0\le i<j\le3\)로 쓰면
\[
p_{01}=e_0,
\quad
2p_{02}=e_1,
\quad
3p_{03}+p_{12}=e_2,
\quad
2p_{13}=e_3,
\quad
p_{23}=e_4.
\tag{8.2}
\]
\(z=p_{03}\)로 두고 Plücker relation
\[
p_{01}p_{23}-p_{02}p_{13}+p_{03}p_{12}=0
\]
을 쓰면 fiber는
\[
-3z^2+e_2z+e_0e_4-\frac{e_1e_3}{4}=0
\tag{8.3}
\]
이고 discriminant는
\[
\boxed{
\Delta_W(E)
=e_2^2+12e_0e_4-3e_1e_3.
}
\tag{8.4}
\]
따라서
\[
\Delta_W<0\Rightarrow0\text{ real points},
\qquad
\Delta_W>0\Rightarrow2\text{ reduced real points}.
\tag{8.5}
\]

### 8.2 세 exact split

모든 예에서 line slopes는 \(\rho_1=1\), \(\rho_2=2\)이고, 첫 line에 9점, 둘째 line에 1점을 둔다.

| 예 | 첫 line samples | 둘째 line | \(E_B(x)\) | \(\mu_B\) | \(\chi^{(2,2)}\) | \(\Delta_W\) | real lower fiber |
|---|---|---:|---|---:|---:|---:|---:|
| 등록 d7 sample partition의 자연 half-turn path | \(-6,-5,-4,-3,-2,-1,1,3,4\) | \(2\) | \((x-1)(x-4)(x-9)(x-16)\) | \(1^4\) | 2 | 7641 | 2 |
| character-zero, nonempty | \(7,-4,8,-1,-2,6,-5,1,-3\) | \(3\) | \(\frac15(x-1)(x-9)(5x^2-256x+3464)\) | \((2,1,1)\) | 0 | \(4788729/25\) | 2 |
| character-zero, empty | \(-1,7,3,-8,1,-7,5,-2,-6\) | \(4\) | \((x-1)(x-49)(x^2-45x+884)\) | \((2,1,1)\) | 0 | \(-2574144\) | 0 |

세 target 모두 \(\Delta_W\ne0\)이므로 degree-two Wronski fiber가 reduced이며,
따라서 (REG)를 만족한다. 둘째와 셋째 예는 같은 **binary root-type chamber**에 있지만
Wronski branch hypersurface \(\Delta_W=0\)가 그 chamber를 다시 나눈 서로 다른
regular-value components에 놓인다. 즉 \(\mu\)는 이 finer chamber 정보를 담지 못한다.

첫 예에서는 matching pairs
\[
\pm1,\ \pm2,\ \pm3,\ \pm4
\]
가 (6.4)에 의해 네 실근을 모두 강제한다. 따라서 이 sample partition의 자연 half-turn target은 \((2,1,1)\)이 아니라 \(1^4\)다.

둘째와 셋째 예는 다음을 exact하게 반증한다.
\[
\chi^{(2,2)}(2,1,1)=0
\quad\not\Rightarrow\quad
\text{주어진 target의 real fiber가 비어 있음}.
\tag{8.6}
\]

동시에 셋째 예는 defect-1형 9+1 split 안에서도 실제 top-empty character-zero target이 존재함을 보인다.

---

## 9. root-budget boundary recursion의 정확한 상태 변수

프로젝트 R2의 일반 defect \(r\) root-budget을 사용한다. zero-flip 분해에서
\[
n_F:=\deg F,
\qquad
k:=\deg u,
\]
\[
a:=(d-1)-n_F\ge0,
\qquad
b:=n_F-k=\deg h\ge0
\tag{9.1}
\]
라 두면
\[
\boxed{2a+b\le r.}
\tag{9.2}
\]

해당 reduced polynomial pair의 차수는 \(k\)이므로 child dimension은
\[
\boxed{
d'=k+1=d-a-b.
}
\tag{9.3}
\]
proper boundary에서는 \(a+b>0\)이고 따라서 \(d'<d\)다. 이 부등식은 재귀의 종료를 보장한다.

그러나 root-budget만으로 child의 \(\mu'\)는 결정되지 않는다. child가 홀수이고 다시 half-turn top으로 내려갈 때 target 차수는
\[
N'=d'-3=N-(a+b)
\tag{9.4}
\]
이지만, 그 \(N'\)개 근 중 몇 개가 실근이고 몇 개가 켤레쌍인지는 **induced child split datum의 보간행렬을 다시 계산**해야 한다.

따라서 올바른 귀납 상태는 단순한 \((d,\mu)\)도 충분하지 않다. 같은 \((d,\mu)\)에서 real fiber count가 달라질 수 있기 때문이다. 형식검증용 상태는 최소한
\[
\boxed{
(d;B;C_B,E_B;\mathcal C)
}
\tag{9.5}
\]
여야 한다. 여기서 \(\mathcal C\)는 해당 target이 속한 Wronski regular-value chamber 또는 그 real-emptiness certificate다. \(\mu\)는 이 상태의 요약 라벨이지 완전한 상태가 아니다.

---

## 10. 완전한 boundary certificate tree

이 절에서는 “경계가 더 작은 문제로 내려간다”를 compactness proof에 실제로 쓸 수
있는 exact certificate 형식으로 고정한다. 핵심은 parent boundary를 child와 막연히
동일시하는 것이 아니라, 각 real boundary stratum에서 **이미 real-empty로 인증된
child conclusion scheme으로 가는 실 morphism**을 제시하는 것이다.

### Definition 10.1 — certified child conclusion scheme

차원 \(d_w\)의 **child conclusion scheme** \(Z_w\)는 고정된 rational frame/split
configuration의 projective real ambiguity scheme이다. 다음 두 방식 중 하나로
\(Z_w(\mathbb R)=\varnothing\)가 인증된다.

1. exact elimination, Sturm/real-radical certificate, 기존 등재 정리 등으로 직접 인증;
2. 더 작은 차원의 certificate node를 아래의 lifting 절차로 먼저 완료하고, 그 node에서
   선택한 rational nonzero fiber를 \(Z_w\)로 사용.

따라서 tree는 leaf에서 root 방향으로 parameter를 선택한다. Child는 parent의
\(\varepsilon=0\) fiber라는 뜻이 아니라, parent boundary reduction이 귀착되는
**이미 고정·인증된 실제 작은 문제**다.

### Definition 10.2 — root-budget certificate node

내부 노드 \(v\)는 다음 exact 데이터를 가진다.

1. 차원 \(d_v\), rational split family \(B_v(\varepsilon)\), 그리고 generic fiber가
   원래 ambiguity problem과 동치인 normalized incidence의
   deformation-to-normal-cone compactification
   \[
   \pi_v:\widetilde{\mathscr X}_v\longrightarrow\mathbb A^1_{\mathbb R}.
   \tag{10.1}
   \]
   \(\pi_v\)는 proper이다.
2. (BF), (IK), (REG)를 만족하는 top datum과 Theorem A의 top scheme
   \(T_v=\operatorname{Init}^{\mathrm{top}}_{B_v}\), 그리고
   \[
   T_v(\mathbb R)=\varnothing
   \tag{10.2}
   \]
   의 exact certificate.
3. special fiber의 proper boundary를 덮는 유한한 real algebraic strata
   \(S_{vw}\subset\widetilde{\mathscr X}_{v,0}\). 각 edge \(v\to w\)에는
   \[
   (a_{vw},b_{vw}),\qquad
   2a_{vw}+b_{vw}\le r_v,\qquad
   d_w=d_v-a_{vw}-b_{vw}<d_v
   \tag{10.3}
   \]
   와, Definition 10.1의 certified child conclusion scheme으로 가는 everywhere-defined
   real scheme morphism
   \[
   \phi_{vw}:S_{vw}\longrightarrow Z_w
   \tag{10.4}
   \]
   이 붙는다.
4. special real fiber의 완전 피복
   \[
   \boxed{
   \widetilde{\mathscr X}_{v,0}(\mathbb R)
   =T_v(\mathbb R)\cup\bigcup_{v\to w}S_{vw}(\mathbb R).
   }
   \tag{10.5}
   \]
5. generic fiber가 의도한 frame problem과 정확히 같아지기 위해 피해야 하는 wall들의
   유한 목록
   \[
   g_{v,1}(\varepsilon),\ldots,g_{v,m_v}(\varepsilon)
   \in\mathbb Q[\varepsilon]\setminus\{0\}.
   \tag{10.6}
   \]
   분모, line collision, root-of-unity/resultant, reduction-theorem nonresonance 조건을
   모두 여기에 넣고 각 다항식이 identically zero가 아님을 exact하게 확인한다.

(10.5)는 다음 중 하나로 인증할 수 있다.

- Rees/initial ideal의 exact primary decomposition;
- boundary ideal saturation들의 projective chart cover;
- real radical containment을 주는 Gröbner/Positivstellensatz certificate;
- 이미 증명된 reduction theorem의 완전한 stratum classification.

단순한 차원세기, root-budget 부등식, 또는 “예상되는 boundary” 목록은 (10.5)의
certificate가 아니다. Root-budget은 가능한 child dimension을 제한하지만 cover의
완전성은 별도로 증명해야 한다.

### Definition 10.3 — complete certificate tree

유한 rooted tree가 complete라는 것은 다음을 뜻한다.

- 각 leaf는 Definition 10.1의 직접 real-emptiness certificate를 가진다.
- 각 internal node는 Definition 10.2를 만족한다.
- edge의 child conclusion scheme \(Z_w\)는 postorder에서 이미 선택·인증된다.
- 모든 edge에서 \(d_w<d_v\)다.

마지막 조건 때문에 무한 하강은 불가능하다. 다만 tree의 **유한 branching과 boundary
cover 완전성**은 root-budget만으로 자동으로 나오지 않고, 각 architecture에서 exact하게
제공해야 한다.

---

## 11. rational-angle lifting theorem

### Theorem C — boundary-certified character-zero lift

complete root-budget certificate tree가 주어졌다고 하자. 그러면 leaf에서 root로
올라가며 각 internal node \(v\)에 대해 충분히 작은
\(\varepsilon_v\in\mathbb Q^\times\)를 선택할 수 있고, 그렇게 얻은 child/root
conclusion schemes는 모두 real-empty다. 특히 root에서 Gaussian-rational,
nonresonant split angles를 갖는 실제 frame의 real ambiguity scheme이 비어 있다.

더 구체적으로, 한 internal node에서 child schemes \(Z_w\)가 이미 real-empty로
고정되었다면 어떤 \(\delta_v>0\)가 존재하여
\[
0<|\varepsilon|<\delta_v,
\qquad
\prod_j g_{v,j}(\varepsilon)\ne0
\quad\Longrightarrow\quad
\widetilde{\mathscr X}_{v,\varepsilon}(\mathbb R)=\varnothing.
\tag{11.1}
\]

#### 증명

Tree를 postorder로 처리한다. Leaf의 conclusion scheme은 정의상 real-empty다.
Internal node \(v\)의 모든 child conclusion schemes \(Z_w\)가 이미 real-empty라고
가정하자. 만약 \(x\in S_{vw}(\mathbb R)\)가 존재하면 real morphism (10.4)에 의해
\(\phi_{vw}(x)\in Z_w(\mathbb R)\)가 생겨 모순이다. 따라서 모든
\(S_{vw}(\mathbb R)\)가 비어 있다. Top도 (10.2)로 비어 있으므로 complete cover
(10.5)에서
\[
\widetilde{\mathscr X}_{v,0}(\mathbb R)=\varnothing.
\tag{11.2}
\]

이제 \(\pi_v\)의 properness를 쓴다. (11.1)의 emptiness 부분이 거짓이면
\(\varepsilon_j\to0\), \(\varepsilon_j\ne0\)와
\[
x_j\in\widetilde{\mathscr X}_{v,\varepsilon_j}(\mathbb R)
\]
가 존재한다. Properness와 실 projective compactness로 부분수열은
\[
x_j\longrightarrow x_0\in
\widetilde{\mathscr X}_{v,0}(\mathbb R)
\]
로 수렴한다. 이는 (11.2)와 모순이다. 따라서 어떤 punctured interval에서는 real
fiber가 모두 비어 있다.

각 \(g_{v,j}\)는 nonzero polynomial이므로 그 interval에서 제외하는 실수는 유한하다.
유리수의 조밀성으로 모든 wall을 피하는
\(\varepsilon_v\in\mathbb Q^\times\)를 고른다. 이 fiber를 \(Z_v\)로 정의하면
\(Z_v(\mathbb R)=\varnothing\)이고, 다음 parent의 certified child로 사용할 수 있다.
유한 tree에서 이 과정을 root까지 반복한다.

마지막으로 (1.3)에 의해 rational \(\rho,\varepsilon\)에 대해
\(\zeta_\rho(\varepsilon)\in\mathbb Q(\mathrm i)\)다. \(\rho\ne0\)이고
\(|\varepsilon|\)를 충분히 작게 잡으면
\[
0<|2\Re\zeta_\rho(\varepsilon)|<1.
\tag{11.3}
\]
만약 \(\zeta_\rho(\varepsilon)\)가 root of unity이면
\(\zeta+\zeta^{-1}=2\Re\zeta\)는 rational algebraic integer이므로 정수여야 한다.
이는 (11.3)과 모순이다. 따라서 각 angle은 비원근이다. 나머지 finite
noncollision/resultant 조건은 이미 (10.6)의 wall 목록으로 피했다. ∎

### Corollary 11.1 — corrected Character-zero lifting theorem

홀수 \(d=2e-1\)와 binary \(\mu\vdash d-3\)에 대해
\[
\chi^{(e-2,e-2)}(\mu)=0
\tag{11.4}
\]
라 하자. Theorem B로 squarefree regular top-empty rational target을 선택하고,
Proposition 6.1 또는 제한 architecture의 exact interpolation 계산으로 이를 실현하자.
또 모든 proper zero-flip boundary에 대해 Definition 10.3의 complete root-budget
certificate tree를 제공하자.

그러면 sufficiently small rational nonresonant angles에서 real ambiguity가 없고,
해당 reduction theorem 아래 실제 \(4d-5\) phase-retrievable frame이 존재한다.

즉 증명 가능한 정확한 논리식은
\[
\boxed{
\begin{gathered}
\chi^{(n,n)}(\mu)=0
+\text{ rational regular empty-target selection}
+\text{ exact split realization}\\
+\text{ complete boundary cover into certified smaller real-empty schemes}
\\[2mm]
\Longrightarrow
\text{rational-angle real-empty lift}
\end{gathered}}
\tag{11.5}
\]
이다. Character zero만, 또는 root-budget 부등식만으로는 결론이 나오지 않는다.

---

## 12. \(d=11\) 결함-1 실험에 대한 즉시 판정 규칙

\(d=11\)이면
\[
e=6,
\qquad
n=4,
\qquad
N=8,
\qquad
\lambda=(4,4).
\]

### 12.1 character 값

\[
\chi^{(4,4)}(2,1^6)
=[x^4](1+x^2)(1+x)^6-[x^3](1+x^2)(1+x)^6
=30-26=4.
\tag{12.1}
\]

따라서 **실제 계산된** \(E_B\)의 root type이 \((2,1^6)\)이면 top real fiber는 적어도 4점을 가지므로 top-empty lift는 불가능하다.

반면
\[
\chi^{(4,4)}(2^3,1^2)=0.
\tag{12.2}
\]
Theorem B는 이 binary chamber 안에 rational top-empty target이 존재함을 보장한다. 다만 특정 “3-block” architecture가 그 target을 실현하는지는 \(\mathcal M_B\)를 계산해야 한다.

### 12.2 defect-1이라는 이름만으로 \((2,1^6)\)은 나오지 않는다

matching-pair lemma에 의해 \(\pm s\)를 slopes \(\rho_+,\rho_-\)로 배치하고 \(\rho_++\rho_-\ne0\)이면 \(E_B(s^2)=0\)이 강제된다. 따라서 많은 \(\pm\)-pair를 보존한 자연스러운 defect-1 path는 오히려
\[
\mu_B=1^8,
\qquad
\chi^{(4,4)}(1^8)=C_4=14
\tag{12.3}
\]
를 만들 수 있다.

그러므로 가동 중인 d=11 실험이 “character 4 예측”을 시험하려면 완료 후 반드시 다음을 보고해야 한다.

1. 사용한 half-turn path의 정확한 slopes \(\rho_j\);
2. \(18\times19\) 보간행렬 \(\mathcal M_B\)의 exact rank;
3. monic kernel target \(E_B\in\mathbb Q[x]\);
4. squarefree 판정과 exact real-root count;
5. 그 결과로 얻은 \(\mu_B\).

본 패키지의 verifier는 이 다섯 항목을 한 번에 계산한다.

```bash
python3 verify_character_zero_lifting.py \
  --config examples/your_d11_split.json \
  --out d11_split_audit.json
```

config 형식은

```json
{
  "name": "d11_candidate",
  "d": 11,
  "blocks": [
    {"rho": "1", "samples": ["..."]},
    {"rho": "2", "samples": ["..."]}
  ]
}
```

이다. 전체 sample 수는 \(2d-4=18\)이어야 한다.

---

## 13. \(d=13\)과 part \(3\)에 대한 경고

\(d=13\)의 lower rectangle은 \(\lambda=(5,5)\), target degree는 10이다. binary types \((2^q,1^{10-2q})\)의 character 값은
\[
42,\ 14,\ 6,\ 2,\ 2,\ -10
\qquad(q=0,1,2,3,4,5)
\tag{13.1}
\]
로, 0이 하나도 없다. 따라서 ordinary real-root chamber 안에서는 top-empty Wronski target이 존재하지 않는다.

프로젝트 handoff의
\[
\chi^{(5,5)}(3,1^7)=0
\tag{13.2}
\]
은 symmetric-group character 계산으로는 맞지만, \((3,1^7)\)은 Levinson–Purbhoo의 real-root chamber type이 아니다. Purbhoo의 cyclic-group 정리는 일반 \(r\)에서 \(C_r\)-fixed **complex** points를 \(r\)-ribbon tableaux로 세며, \(r=2\)에서만 특정 real-point 해석이 나온다.

따라서 d=13의 ternary/confluent 프로그램은 별도의 정리가 필요하다.

- 3-fold collision의 Rees initial scheme이 무엇인지;
- 그것이 \(C_3\)-fixed Wronski locus인지, higher Schubert condition인지;
- 어떤 real structure와 orientation이 signed count를 주는지;
- 그 signed count가 정말 \(\chi^{(5,5)}(3,1^7)\)인지

를 먼저 증명해야 한다. 현재 Theorem A–C에 part \(3\)을 그대로 넣는 것은 허용되지 않는다.

---

## 14. 형식검증 산출물

### 14.1 주 검증기

`verify_character_zero_lifting.py`는 SymPy exact arithmetic과 별도의 `fractions.Fraction` RREF를 함께 사용한다.

검증 항목:

1. rational half-turn parametrization의 단위원 항등식과 tangent slope;
2. combined first-jet identity (3.5), \(e=3,\ldots,7\) exact coefficient comparison;
3. Lemma 3.2의 \(\operatorname{GL}_2\) basis covariance \(C,E\mapsto(\det g)(C,E)\);
4. (BF) odd-evaluation rank;
5. \(\mathcal M_B\) rank와 1차원 kernel — SymPy와 Fraction 소거의 일치;
6. \(E_B\) squarefree 및 exact real-root count;
7. character 공식과 Murnaghan–Nakayama의 독립 일치 — \(n\le7\)의 모든 partition 294개;
8. \(\operatorname{Gr}(2,4)\) Plücker quadratic, fiber discriminant, complex regular-value 판정;
9. matching-pair lemma;
10. Proposition 6.1 inverse dictionary;
11. root-budget 상태;
12. d=11, d=13 binary character 표.

실행:

```bash
python3 verify_character_zero_lifting.py \
  --out verification_output.json
```

성공 표지:

```text
CHARACTER_ZERO_LIFTING_ALL_EXACT_CHECKS_PASSED
```

### 14.2 완전 독립 표준라이브러리 감사

`audit_character_zero_lifting_stdlib.py`는 주 검증기를 import하지 않고, SymPy/NumPy/Sage도 사용하지 않는다. Python 표준라이브러리 `fractions.Fraction`만으로 다음을 재구현한다.

- RREF와 kernel;
- polynomial Euclidean algorithm;
- Sturm sequence real-root count;
- two-variable Frobenius coefficient character;
- q-Wronski first jets와 basis covariance;
- Plücker discriminant와 degree-two regular-value 판정;
- inverse dictionary와 root budget.

실행:

```bash
python3 audit_character_zero_lifting_stdlib.py \
  --out independent_audit_output.json
```

성공 표지:

```text
CHARACTER_ZERO_LIFTING_INDEPENDENT_STDLIB_AUDIT_PASSED
```

### 14.3 두 독립 출력의 exact 합치 감사

`compare_audit_outputs.py`는 두 검증기가 독립적으로 만든 JSON을 읽고 다음 공통 필드를
성분별로 비교한다.

- 세 d=7 예의 (BF)/(IK) rank, \(C_B,E_B\), squarefree, Sturm root count, \(\mu\), character;
- Plücker discriminant, regular-value 판정, real fiber count;
- first-jet 및 basis-covariance check count;
- d=11 character 두 값과 d=13 binary table.

실행:

```bash
python3 compare_audit_outputs.py \
  --out cross_audit_consistency.json
```

성공 표지:

```text
CHARACTER_ZERO_LIFTING_CROSS_AUDIT_CONSISTENCY_PASSED
```

---

## 15. 등재 권고

### 즉시 등재 가능한 구조 정리

| 후보 번호 | 명제 | 상태 | 독립 재검증 |
|---|---|---|---|
| R5a | **Exact split–Wronski first-normal dictionary** — (BF)+(IK), squarefree target 아래 DNC top initial scheme이 \(\operatorname{Gr}(2,(d+1)/2)\)의 \(E_B\)-Wronski fiber | 완결 | SymPy q-Wronski jet + stdlib coefficient audit; dual RREF |
| R5b | **Binary character-zero regular realization** — \(\chi^{(n,n)}(2^q1^r)=0\) iff 그 chamber에 rational regular real-empty Wronski target이 존재 | 완결, LP theorem을 문헌 입력으로 사용 | character 두 엔진 + exact d7 positive/negative regular controls |
| R5c | **Boundary-certified rational lifting theorem** — proper DNC family, complete special-fiber cover, certified child morphisms가 주어지면 nearby rational-angle fiber도 real-empty | 조건부 구조정리로 완결; concrete architecture에는 tree certificate 필요 | properness/sequence proof; rational unit-circle identity exact audit |

### 아직 등재하면 안 되는 문장

1. “\(\chi=0\)이면 주어진 split의 top fiber가 비어 있다.” — §8의 exact 반례로 거짓.
2. “line 또는 confluent block 크기가 곧 \(\mu\)의 part다.” — 거짓; \(\mu\)는 \(E_B\)에서 계산한다.
3. “임의의 partition \(\mu\), 특히 part \(3\),에 대해 real signed degree가 \(\chi^{(n,n)}(\mu)\)다.” — 현재 증명 없음.
4. “\((a,b)\)가 child \(\mu'\)를 결정한다.” — 거짓; child interpolation target을 다시 계산해야 한다.
5. “root-budget 부등식만으로 boundary cover가 완전하다.” — 거짓; Rees/saturation 또는 reduction theorem의 완전 피복 증명이 별도로 필요.

따라서 이 패키지는 논문 1의 **lifting 논리와 top geometry를 정식화**하지만, 새 차원별 존재 정리를 자동으로 추가하지는 않는다. 새 T-등재에는 각 architecture의 complete boundary tree가 추가되어야 한다.

---

## 16. 논문용 압축 정리문

아래 문장은 본문의 주정리로 그대로 사용할 수 있다.

> **Character-zero lifting theorem, binary boundary-certified form.**  
> Let \(d=2e-1\ge5\), \(n=e-2\), and let a rational split family of
> \(2d-4\) moving-line samples approach the half-turn. Suppose its odd half-turn
> evaluation matrix has rank \(d-1\), and its first-jet interpolation matrix has full
> row rank with kernel generated by \((C_B,E_B)\), where \(E_B\) is squarefree of
> degree \(d-3\). Then the deformation-to-normal-cone top full-flip initial scheme is
> scheme-isomorphic to
> \[
> \{L\in\operatorname{Gr}(2,e):\operatorname{Wr}(L)(-x)\propto E_B(x)\}.
> \]
> If \([E_B(-\cdot)]\) is a complex regular value, this top scheme is reduced and is
> the transverse top component of the strict transform. If \(E_B\) has \(r\) real
> roots and \(q\) non-real conjugate pairs, its character-oriented real degree is
> \(\chi^{(n,n)}(2^q,1^r)\). For the two-row rectangle this character vanishes if
> and only if that binary root chamber contains a squarefree **rational regular** target
> with empty real Wronski fibre. Choose and exactly realize such a target. Assume further
> that a proper deformation-to-normal-cone compactification has special real fibre
> completely covered by this empty top component and finitely many root-budget boundary
> strata \(S_{vw}\), with \(2a+b\le r_{\mathrm{def}}\),
> \(d_w=d-a-b<d\), and real morphisms \(S_{vw}\to Z_w\) to already certified
> real-empty child ambiguity schemes. Then properness excludes real points in every
> sufficiently small nonzero fibre. Avoiding the finite exact wall set, one may choose a
> small rational parameter, giving Gaussian-rational nonresonant angles and, under the
> corresponding phase-retrieval reduction theorem, a \((4d-5)\)-measurement
> phase-retrievable frame.

---

## 참고문헌

- J. Levinson and K. Purbhoo, **A topological proof of the Shapiro–Shapiro conjecture**, arXiv:1907.11924. 특히 Theorem 1.3, Corollary 1.4, Theorem 5.1, Example 5.2(iv).
- K. Purbhoo, **Wronskians, cyclic group actions, and ribbon tableaux**, arXiv:1104.0870.
- 프로젝트 내부 `theorems/T6_even_resonance/ALL_EVEN_RESONANT_THEOREM.md`, §§2–7.
- 프로젝트 내부 `theorems/R1_R2_reduction/NINE_PLUS_ONE_RECURSIVE_BRIDGE.md`, §2.
