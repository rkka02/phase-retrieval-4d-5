# 행렬식 패리티 하한: d = 2^q+1 이면 m_ℂ(d) ≥ 4d−4

- 작성일: 2026-08-02
- 작성: claude-code (증명 골격: 005 approach_2 handoff §3의 스케치를 완전 서술로 재유도.
  Lemma C의 카탈랑 인수분해와 Lemma D의 초과교차 처리(극한 논증)는 본 문서에서 추가)
- 표기: CONVENTION v2.2. 지위: **THEOREM (완전 증명)** — 결과 자체는 문헌 기지(§6).

---

## 0. 결론

> **Theorem P (determinantal parity lower bound).**
> \(q\ge1\), \(d=2^q+1\)이면, \(m\le4d-5\)인 **모든** 프레임 \(A\in\mathbb C^{d\times m}\)은
> phase retrievable하지 않다. 따라서
> \[
> \boxed{m_{\mathbb C}(2^q+1)\ \ge\ 4(2^q+1)-4.}
> \]

CEHV(2015)의 generic 상한 \(m_{\mathbb C}(d)\le4d-4\)와 결합하면 등호
\(m_{\mathbb C}(2^q+1)=4d-4\)가 성립한다. 특히 프로젝트 표준 명제에 대해

\[
\boxed{\mathrm{PR}(5),\ \mathrm{PR}(9),\ \mathrm{PR}(17),\ldots\ \text{은 거짓이다.}}
\]

이는 특정 구성(two-line, 결함-1, generic Gaussian 등)에 무관한 **전역 불가능성**이다.
d=5의 L1(two-line 패리티 벽)과 d=9의 결함-1 패리티 예상은 이 정리의 그림자였다.

---

## 1. Lemma A — 판정 기준 (프로젝트 표준)

\(A\)가 phase retrievable \(\iff\) \(\ker\mathcal L_A\cap\{Q\in\mathrm{Herm}(d):
\operatorname{rank}Q\le2\}=\{0\}\).

CONVENTION §1의 표준 기준이다. 한 방향: \(x\not\sim y\)이면
\(Q=xx^\dagger-yy^\dagger\ne0\)는 rank ≤ 2 Hermitian kernel 원소. 역방향: kernel의
비영 rank ≤ 2 Hermitian \(Q\)는 부호수가 \((1,1)\), \((1,0)\), \((0,1)\) 중 하나이거나
정부호 rank 2인데, 정부호(또는 반정부호) \(Q\ne0\)는 \(a_j^\dagger Qa_j=0\ \forall j\)에서
\(\operatorname{ran}Q\perp\{a_j\}\)를 강제하므로 \(\{a_j\}\)가 \(\mathbb C^d\)를 생성하면
불가능하다(생성하지 못하면 \(A\)는 자명하게 PR 아님). 부호수 \((1,1)/(1,0)/(0,1)\)이면
\(Q=xx^\dagger-yy^\dagger\) 꼴로 쓸 수 있어 \(x\not\sim y\) 모호성을 준다. ∎

## 2. Lemma B — rank ≤ 2 행렬식 다양체의 차원과 차수

\[
X_{d,2}:=\{[Q]\in\mathbb P(M_d(\mathbb C)):\operatorname{rank}Q\le2\},
\qquad
\dim_{\mathbb C}X_{d,2}=4d-5,
\qquad
\deg X_{d,2}=\Delta_d:=\frac{(2d-3)!\,(2d-4)!}{(d-1)!^2\,(d-2)!^2}.
\]

차원: rank ≤ 2 행렬 = \(2\times d\) 두 인자의 곱, \(2(2d-2)-4+ \cdots\) 표준 계산으로
아핀 \(4d-4\), 사영 \(4d-5\). 차수: generic 행렬식 다양체의 Giambelli 공식
(Harris–Tu). **프로젝트 자체 상수와의 대조가 이 공식의 exact 검증이다**:
\(\Delta_4=20=D_4\)(Vinzant eliminant 차수), \(\Delta_6=1764=D_6\)(002 완전 fiber),
\(\Delta_7=19404=D_7\), \(\Delta_8=226512=D_8\) — 전부 일치
(`theory/check_parity_2q1.py`). ∎

## 3. Lemma C — 카탈랑 인수분해와 2-adic 값매김

\[
\boxed{\Delta_d=\binom{2d-3}{\,d-1\,}\cdot C_{d-2}},
\qquad
\boxed{\nu_2(\Delta_d)=2\bigl(s_2(d-1)-1\bigr)},
\qquad
\Delta_d\ \text{홀수}\iff d-1=2^q.
\]

여기서 \(C_n\)은 카탈랑 수, \(s_2(n)\)은 \(n\)의 이진 자릿수 합.

**증명.** \(\binom{2d-3}{d-1}=\frac{(2d-3)!}{(d-1)!(d-2)!}\)이고
\(C_{d-2}=\frac{1}{d-1}\binom{2d-4}{d-2}=\frac{(2d-4)!}{(d-1)!(d-2)!}\)이므로 곱이
정확히 \(\Delta_d\)다. Kummer 정리로 \(\nu_2\binom{m+n}{m}\)은 \(m+n\) 이진 덧셈의
올림 수: 연속 정수 \(m=d-2\), \(n=d-1\)의 덧셈에서 \(s_2(2d-3)=s_2(d-2)+1-(\text{올림})\cdots\)
직접 계산으로 올림 수 \(=s_2(d-1)-1\). 또 \(\nu_2(C_{d-2})=s_2(d-1)-1\)
(고전: \(C_n\) 홀수 \(\iff n+1=2^k\)의 정량형). 합해서
\(\nu_2(\Delta_d)=2(s_2(d-1)-1)\), 홀수 \(\iff s_2(d-1)=1\). ∎

**관찰 (두 패리티의 일치).** 표준 시스템 인증서 차수 \(C_{d-2}\)(§15.5)의 패리티와
전역 차수 \(\Delta_d\)의 패리티는 정확히 같은 조건 \(d-1=2^q\)에서 홀수가 된다 —
\(\nu_2(\Delta_d)=2\,\nu_2(C_{d-2})\). two-line에서 관측된 패리티 벽(L1)이 구성의
사고가 아니라 전역 불변량의 그림자임을 정량적으로 보여준다.

## 4. Lemma D — 홀수 차수 실교차 (초과교차 포함)

\(V\subset\mathbb C^{N+1}\)에 실구조 \(\sigma\)(반선형 involution, 고정공간
\(V^\sigma=V_{\mathbb R}\))가 있고, \(X\subset\mathbb P(V)\)는 \(\sigma\)-안정
사영다양체로 \(\deg X\)가 **홀수**라 하자. \(L_{\mathbb R}\subset V_{\mathbb R}\)이 실
부분공간이고 그 복소화 \(L=L_{\mathbb R}\otimes\mathbb C\)가
\(\dim_{\mathbb C}\mathbb P(L)+\dim_{\mathbb C}X\ \ge\ N\)을 만족하면

\[
X(\mathbb R)\cap\mathbb P(L)\ne\varnothing,
\qquad X(\mathbb R):=X\cap\mathbb P(V^\sigma).
\]

**증명.** (i) *generic 실 여차원 절단.* \(k=\dim X\), \(\ell:=N-k\). 실 그라스만니안
\(\mathrm{Gr}_\ell(V_{\mathbb R})\)의 generic \(M_{\mathbb R}\)에 대해 \(\mathbb P(M)\cap X\)는
고유(finite)교차이고 중복도 합 \(=\deg X\)(사영 차수의 정의; 실 그라스만니안은 복소
그라스만니안에서 Zariski 조밀하므로 generic 실 원소로 충분하다). \(\sigma\)는 이 유한
집합에 작용하고 비실점을 같은 중복도의 쌍으로 묶는다. 총합이 홀수이므로 고정점,
즉 실점이 존재한다. (ii) *특수(초과교차) 경우.* \(\mathbb P(L)\)의 임의 실
부분공간 \(\mathbb P(L_0)\subseteq\mathbb P(L)\)을 \(\dim\mathbb P(L_0)=\ell\)로 잡고,
\(\mathrm{Gr}\)에서 \(L_0\)로 수렴하는 generic 실 수열 \(M_\nu\to L_0\)를 취한다.
각 \(\nu\)에서 (i)로 실점 \(x_\nu\in X(\mathbb R)\cap\mathbb P(M_\nu)\)를 얻고,
\(X(\mathbb R)\)의 컴팩트성으로 부분수열 극한 \(x\in X(\mathbb R)\)이 존재하며,
사영공간·그라스만니안의 결합관계(incidence)가 닫힌 집합이므로 \(x\in\mathbb P(L_0)
\subseteq\mathbb P(L)\). ∎

## 5. Theorem P의 증명

\(V=M_d(\mathbb C)\), \(\sigma(Q)=Q^\dagger\), \(V^\sigma=\mathrm{Herm}(d)\),
\(X=X_{d,2}\)(\(\sigma\)-안정 ✓), \(N=d^2-1\). 프레임 \(A\)에 대해
\(L_{\mathbb R}=\ker\mathcal L_A\subset\mathrm{Herm}(d)\):

\[
\dim_{\mathbb R}L_{\mathbb R}\ \ge\ d^2-m\ \ge\ d^2-4d+5
\;\Longrightarrow\;
\dim_{\mathbb C}\mathbb P(L)\ \ge\ d^2-4d+4=(d^2-1)-(4d-5)=N-\dim X.
\]

\(d-1=2^q\)이므로 Lemma C에 의해 \(\deg X=\Delta_d\)는 홀수. Lemma D로
\(X(\mathbb R)\cap\mathbb P(L)\ne\varnothing\) — 즉 비영 rank ≤ 2 Hermitian
\(Q\in\ker\mathcal L_A\)가 존재한다. Lemma A로 \(A\)는 PR이 아니다. ∎

**주의 (역방향 아님).** \(\Delta_d\)가 짝수인 차원에서는 이 논증이 아무 장애도 주지
않는다 — 실제로 \(d=4,6,7,8,10\)에서 \(4d-5\)가 달성됐다(T1–T5). 패리티 홀수는
장애의 존재를, 짝수는 부재의 가능성만 말한다.

## 6. 문헌 — 결과는 기지, 경로의 신규성은 미확정

- **Heinosaari–Mazzarella–Wolf**, *Quantum tomography under prior information*
  (arXiv:1109.5478; CMP 2013): 일반 하한 \(m\ge4d-3-2s_2(d-1)\) 및
  **\(d=2^k+1\)에서 \(4d-4\)의 최소성** — 본 정리의 결과와 일치. **신규성 주장 없음.**
- **Conca–Edidin–Hering–Vinzant** (2015): generic 상한 \(4d-4\); \(4d-4\) 필요성
  추측은 Vinzant(2015)의 \((4,11)\)로 반증.
- **arXiv:2607.27719** (2026-07): \(m_{\mathbb C}(4)=11\) — \(d=4\)에서 하한까지 확정.
  \(s_2\ge2\) 차원에서 "\(4d-5\)가 정확한 값"이라는 그림(본 프로젝트의 달성 방향과
  동일)의 첫 하한 확정 사례.
- 본 문서의 행렬식-패리티 유도(Lemma B+C+D 조합)가 HMW의 원 논증과 다른 경로인지는
  문헌 대조 미완(open_problems P2에 포함). 프로젝트 등재 목적으로는 경로의 신규성이
  아니라 증명의 완전성만 요구된다(§1.2 규칙).

## 7. 프로그램에 대한 귀결

1. **d=9, m=31 탐색 전면 중지** (모든 구성 불가능). 다음 목표는 \(m=32\)의 명시적
   유리 프레임 (generic 상한의 구성적 실현).
2. \(\mathrm{PR}(5)\) 미확정 상태 종료: **거짓**. L1은 이 사실의 two-line 그림자.
3. 열린 전선은 \(s_2(d-1)\ge2\)인 홀수 \(d\) (= 11, 13, 15, 19, …)의 \(4d-5\) 달성
   뿐이다. 짝수는 T6, \(2^q+1\)은 본 정리로 양쪽 다 닫혔다.
