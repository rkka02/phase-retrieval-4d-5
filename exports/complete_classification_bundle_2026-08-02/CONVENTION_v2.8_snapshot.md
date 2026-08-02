# `phase-retrieval-d6` 프로젝트 수학적 convention

> **버전:** 2.8  
> **기준일:** 2026-08-02  
> **상태:** 프로젝트 전역 기본 규약(normative default)  
> **주 대상:** 복소 위상복원(complex phase retrieval)의 \(m=4d-5\) 경계. \((d,m)=(6,19)\)의 존재는 확정되었고(§1.2 T1), 표준 명제는 일반 \(d\)로 매개화되었다(§1.1)

이 문서는 이후의 노트, 증명, 계산, 코드, CAS 스크립트에서 사용할 표기를 하나로 고정한다. 별도 선언이 없으면 이 문서의 규약이 적용된다. 외부 논문이나 소프트웨어의 표기가 다를 때에는 외부 표기를 그대로 섞지 않고, 처음에 짧은 대응표를 제시한 뒤 이 문서의 표기로 번역한다.

**문서 범위.** 이 문서는 (i) 표기와 규약, (ii) exact certificate가 있는 확정 명제의 등재(§1.2)만 담는다. 작업가설, 탐색 관찰값, 방향성 추측은 싣지 않는다 — 그것은 `logs/`와 `frontier.md`의 몫이다. 규약 문서가 이후 연구의 사전확률(prior)로 작용하지 않게 하기 위한 소유자 방침이다(2026-08-02).

**v2.0 변경 요약.** (6,19) 존재 정리 등재와 표준 명제의 일반 \(d\) 매개화(§1), two-line 구성 표기 신설(§15; 기존 §15 이후는 번호가 하나씩 밀림), 파일 구조 현행화(§22), \(\kappa_2\) 정의에 섞여 있던 제어문자(깨진 `\frac`) 복구, 부록의 절 참조 수정. 표기 자체의 변경은 없다 — v1.0으로 쓰인 증명서는 그대로 유효하다.

**v2.1 변경 요약.** 등재부(§1.2)에 환원 정리 2건(R1 일반 two-line, R2 결함-1 분할)과 존재 정리 3건(T3 \(\mathrm{PR}(8)\), T4 \(\mathrm{PR}(7)\), T5 \(\mathrm{PR}(10)\)) 추가. 결함-1 분할 구성 표기 신설(§15.7). §15.4·§15.5에 R1 참조 추가. 기존 표기의 변경은 없다.

**v2.2 변경 요약.** 짝수 공명-탈출 정리 등재(§1.2 T6): 모든 짝수 \(d\ge4\)에서 \(\mathrm{PR}(d)\). 공명 사다리 표기 신설(§15.8). 기존 표기의 변경은 없다.

**v2.3 변경 요약.** T6에 독립 제2증명 병기(이중 증명 승격). T7 등재: \(d=2^q+1\)에서 \(m_{\mathbb C}(d)\ge4d-4\) — \(\mathrm{PR}(5),\mathrm{PR}(9),\ldots\)는 **거짓** (문헌 기지 결과의 재유도, `theory/`). L2 등재: real-form \(w_1\) 높이 필요조건. L1에 T7 참조 주석. §22에 `theory/` 추가. 기존 표기의 변경은 없다.

**v2.4 변경 요약.** R3 등재: dyadic separator 정리(차수 배가 \(n\mapsto2n\)·strong 완성·실앵커 프레임 정리). **T8 등재: 완전 분류 — \(d\ge4\)에서 \(\mathrm{PR}(d)\iff d-1\ne2^k\).** 존재 문제가 전 차원에서 종결됨. 기존 표기의 변경은 없다.

**v2.5 변경 요약.** 최소성 전선 개시(006): **L3 등재** — 이진 계단 하한(다항식-평가 아키텍처에서 \(m\ge3d+\kappa(d)-3\); (6,19)·(10,35)는 아키텍처 최적). **R4 등재** — deficit-2 인증서와 그 squaring lift 보존 (\(4d-6\) 전파 장치; seed는 미확정). R3에 독립 제2증명(squaring lift), T6에 제3자 감사 병기. 기존 표기의 변경은 없다.

**v2.6 변경 요약.** 007 반입 2건 등재. **T9** — rank-one half-spinor 장애: 대기 상태(PENDING)였던 스피너 기하 단계가 완성됨(핵심 신규 보조정리: middle-dimensional Euclidean normal bundle의 Euler 소멸 \(e(\xi)=0\)). 귀결로 **dyadic 가족 정확 최소값 \(m_{\mathbb C}(2^s+2)=4d-5\) \((d=4,6,10,18,34,66,\ldots)\) 확정** — Huang(arXiv:2607.27719)의 \(d=4\)를 무한 가족으로 일반화. 최소성 전선의 첫 무조건(아키텍처 비한정) 확정값. **R5** — dyadic fold–lift–quotient 합류 정리(구조): T6의 공명 접힘과 R3의 separator 배가가 같은 half-turn envelope의 하행·상행이고 primitive 층에서 정확히 역임을 확정; 공명 real fiber 수 \(=C_{n-1}\)(관측 바닥 5→1·7→2의 확정 설명); Purbhoo 사전에서 half-turn=promotion 반주기(evacuation 아님), Catalan=2-core \((1)\) 성분의 2-quotient. 기존 표기의 변경은 없다.

**v2.7 변경 요약.** **R6 등재** — character-zero lifting 3부작(007/02): (a) exact split–Wronski first-normal 사전(보간행렬 kernel이 target을 결정 — "블록 크기=μ" 해석은 반례로 기각), (b) 이진 \(\mu\)에서 \(\chi^{(n,n)}(\mu)=0\iff\) 그 chamber에 실-공 유리 regular target **설계 가능**(모든 target 공집합 아님 — d=7 exact 반례쌍), (c) 완전 경계 인증 트리 ⟹ 유리각 lift(비원근성=\(2\Re\zeta\notin\mathbb Z\) 대수적 정수 논증). **d=11 판별 실험의 해석 프로토콜 확정**(완주 후 \(\mathcal M_B\) kernel로 \(\mu_B\) 계산 필수 — matching-pair가 \(1^8\) 가능성 시사), **d=13 경고**(이진 chamber에 χ=0 전무 — part 3 이론 미증명). 기존 표기의 변경은 없다.

**v2.8 변경 요약.** 008 외부 리뷰(review2) 반영 배치. **T10 등재** — 문헌 하한(WX Thm 5.2, 원문 PDF 검증)의 \(\epsilon_\alpha\) 항 + T8 상한 결합: **홀수 \(d\), \(\alpha(d-1)=2\)에서 \(m_{\mathbb C}(d)=4d-5\) 확정** (d=7,11,13,19,…; \(m_{\mathbb C}(7)=23\)은 T4 프레임이 달성). 귀결: **(7,22)는 불가능**(WX 하한 23) — R4 행의 "첫 표적 (7,22)" 문구 정정(행내 추기), deficit-2 표적은 \(\alpha\equiv3\ (\mathrm{mod}\ 4)\) 홀수 차원(첫 후보 (15,54))·짝수 \(d-2\ne2^s\)로 이동. **T7 재귀속(정정)** — \(m_{\mathbb C}(2^k+1)\ge4d-4\)의 원 증명은 HMW가 아니라 **CEHV Prop 5.4/Lemma 5.5**(같은 행렬식-패리티 경로; 원문 PDF 검증, CEHV Remark 5.6이 HMW는 4d−6 배제까지임을 명시). **T9 부기** — WX Thm 5.3의 generalized \(m=4d-6\)(\(d=2^s+2,s\ge2\))과 결합, **rank-one/generalized 분리 가족** 성립. 논문 1에 리뷰 패치 6종 전면 적용(Lemma 3.3 (x,y)-복소화 재증명·Stiefel 콤팩트성·Step 5 b-홀짝 분리·split real structure·one-line corollary·\(\Theta_d\) 정확 적분성 판정). 기존 표기의 변경은 없다.

**v2.8 추기 (2026-08-02 21:00, 008/review3 반영 — 등재부 statement 변경 없음, 논문 중심 배치).** review3(재심 성격: "치명적 오류 없음, 강한 revise-and-resubmit") 필수수정 5건과 강화 제안을 논문에 반영: ① 초록 귀속 정정(4d−4 정확값=CEHV, HMW는 선행 topological 하한 — 본문 §1.5와의 불일치 해소) ② rank-one \(m_{\mathbb C}\)/generalized \(m_{\mathbb C}^{\mathrm{Herm}}\) 기호 분리 + 사슬 \(m_{\mathbb C}\ge m^{\mathrm{Herm}}_{\mathbb C}\ge4d-2-2\alpha+\epsilon_\alpha\) 명시 ③ Thm 8.3 fiber 개수 논증 교체(reducedness 단독 ⟹ 개수는 비약; Wronski 사상 finite + miracle flatness ⟹ 전 fiber 길이 \(C_{n-1}\), MTV로 reduced+real) ④ §7 자족화(스피너 항등식을 \(\operatorname{ch}\)-단사성으로 축약, (K3)/(K4) one-line Chern-root 검산 본문 배치, spin 구조 양립성 문단 강화, 최종 모순을 "top cell Bott 생성원의 절반" primitive-subgroup 논법으로 재서술) ⑤ frame 정리 증명의 \(f=0\) 사소 누락 보수. 채택 강화: **Separator margin 명제**(\(\|F_c\|\ge C|c|\) — 리뷰 제안 증명 손검증 후 등재, 논문 §4) · **분류 \(d\ge2\) 확장**(§6 패리티 증명이 \(d=2,3\)에 그대로 적용, \(\Delta_2=1,\Delta_3=3\) 홀수 — Thm 1.1이 전 차원 서술로) · Lemma 6.2(iii) valuation 증명을 \(\binom{2d-3}{d-1}=\tfrac12\binom{2n}{n}\) 한 줄로 단축. 리뷰어 독립 감사 스크립트 재실행 ALL PASS(`verifier/008_review_checks/review3_audit_rerun/`). DOI/동결 아카이브 항목은 제출 시점 작업으로 보류(기존 목록과 동일). 등재 행 변경: 없음(T8 비고에 d=2,3 확장 각주만).

---

## 0. 핵심 요약

1. 기본 스칼라체는 \(\mathbb C\)이다. 실수 문제일 때만 \(\mathbb R\)을 명시한다.
2. 모든 벡터는 **열벡터**이다.
3. \(x^\top\)은 전치, \(\bar x\)는 성분별 복소켤레, \(x^\dagger=\bar x^\top\)은 켤레전치이다.
4. 내적은 물리학 convention을 따른다:
   \[
   \langle x,y\rangle:=x^\dagger y,
   \]
   즉 첫 번째 인자에 켤레선형, 두 번째 인자에 선형이다.
5. 측정벡터는 \(a_j\in\mathbb C^d\), 프레임 행렬은
   \[
   A=[a_1\ \cdots\ a_m]\in\mathbb C^{d\times m}
   \]
   이며 **측정벡터가 열**이다.
6. 위상복원 측정맵은
   \[
   \Phi_A(x):=\bigl(|a_j^\dagger x|^2\bigr)_{j=1}^m
   =|A^\dagger x|^{\odot2}\in\mathbb R_{\ge0}^m.
   \]
7. 전역위상 동치는
   \[
   x\sim_{\mathbb T}y
   \iff y=\omega x\quad\text{for some }\omega\in\mathbb T,
   \qquad
   \mathbb T:=\{\omega\in\mathbb C:|\omega|=1\}.
   \]
8. 별도 수식어가 없는 “phase retrievable”은 **모든 신호에 대한 전역 유일성**을 뜻한다:
   \[
   \Phi_A(x)=\Phi_A(y)\Longrightarrow x\sim_{\mathbb T}y
   \qquad \forall x,y\in\mathbb C^d.
   \]
9. 리프트는 \(X_x:=xx^\dagger\), lifted 선형맵은
   \[
   [\mathcal L_A(Q)]_j:=a_j^\dagger Qa_j
   =\operatorname{tr}(a_ja_j^\dagger Q).
   \]
10. 핵심 판정식은
    \[
    A\text{가 phase retrievable}
    \iff
    \ker\mathcal L_A\cap
    \{Q\in\mathrm{Herm}(d):\operatorname{rank}Q\le2\}
    =\{0\}.
    \]
11. \(m=4d-5\) 경계에서는 faithful complex determinantal intersection이 비영인 것이 정상이며, 독립 측정이면 복소 사영교차는 비어 있을 수 없다. 우리가 배제해야 하는 것은 **실수 kernel 좌표를 갖는 Hermitian ambiguity**이다.
12. 수학식의 인덱스는 1부터, Python/Julia/C/C++ 배열 인덱스는 0부터 시작한다.
13. two-line 구성의 표기 — 측정곡선 \(a(z)\), #-연산, 피타고라스 \(\zeta\), Grassmann 축약과 표준 시스템 \(E_n\) — 는 §15에 고정한다.
14. 확정 명제는 §1.2 등재부에만 올린다. exact certificate가 있는 명제만 등재하며, 수치 관찰과 추측은 이 문서에 싣지 않는다.

---

## 1. 프로젝트의 표준 명제와 확정 상태

### 1.1 표준 명제

이 프로젝트의 표준 명제는 \(m=4d-5\) 경계의 존재 명제이며, \(d\)를 매개로 쓴다.

\[
\boxed{
\mathrm{PR}(d):\quad
\exists A=[a_1\ \cdots\ a_{4d-5}]\in\mathbb C^{d\times(4d-5)}
\ \text{s.t.}\ 
\Phi_A(x)=\Phi_A(y)
\Longrightarrow
\exists\omega\in\mathbb T:\ y=\omega x
\quad
\forall x,y\in\mathbb C^d.
}
\]

문장으로는 다음 표현을 기본으로 한다.

> 복소 \(d\)차원에서 \(4d-5\)개의 측정벡터로 모든 신호를 전역위상까지 유일하게 결정하는 명시적 프레임이 존재한다.

\(\mathrm{PR}(d)\)의 참·거짓은 \(d\)마다 별개의 문제다. 확정된 것은 §1.2에만 등재하고, 미확정 \(d\)에 대해 이 문서는 어느 방향도 시사하지 않는다.

다음 네 종류의 명제를 섞지 않는다.

- **전 신호 유일성 / uniform phase retrieval:** 모든 \(x\in\mathbb C^d\)에 대해 성립.
- **generic-signal phase retrieval:** 예외적인 신호 집합을 제외하고 성립.
- **국소 유일성 / local injectivity:** 한 점 근방 또는 Jacobian 수준에서 성립.
- **알고리즘적 복원 성공:** 특정 데이터와 특정 알고리즘에서 복원에 성공함.

별도 수식어가 없는 “phase retrievable”은 첫 번째 의미만 갖는다.

### 1.2 확정 명제 등재부 (theorem registry)

exact certificate가 있고 독립 재검증 경로가 명시된 명제만 올린다. 수치 관찰은 어떤 것도 여기 올리지 않는다.

| # | 명제 | 확정일 | 인증·재검증 경로 |
|---|---|---|---|
| T1 | \(\mathrm{PR}(6)\) — \((6,19)\) 프레임 존재 | 2026-08-02 | two-line 구성(§15). 원 증명 `tools_from_external_sources/003_d6_m19_two_line_exact/PROOF.md`. 독립 재검증 4중: ① `verify_exact.py` 재실행(방정식 재유도, Gröbner+Sturm) ② 프레임 exact 재구성 일치 ③ msolve 독립 재풀이(0차원·실해 0) ④ 1764경로 완전 fiber 수치 교차(실해 0). 기록 `logs/2026-08-02_0600_claude-code_003-d6-증명-4중-독립검증.md` |
| T2 | \(\mathrm{PR}(4)\) — \((4,11)\) 프레임 존재 | 2015 / 2026-08-02 | 독립된 세 증명 계열: ① Vinzant(2015) 재현(`verifier/vinzant_*`) ② 채굴 프레임들의 msolve Route G + Route C 인증(`exports/d4_solutions_bundle_2026-08-02/certified/MANIFEST.json`) ③ two-line 프레임 `frames/frame_d4_m11_twoline.json`(Route G + Route C 6/6) |
| L1 | \(d=5\) two-line 표준 시스템은 임의의 유효 \((\zeta,s)\)에서 실해 \(\ge1\) | 2026-08-02 | eliminant 차수 \(=C_3=5\)가 홀수(§15.5)이고, 홀수차 실계수 다항식은 실근을 갖는다. **주의:** 이는 two-line이라는 특정 구성의 성질이지 그 자체로 \(\mathrm{PR}(5)\)의 부정은 아니다. (추기 2026-08-02: \(\mathrm{PR}(5)\)의 거짓은 이후 T7이 전역적으로 확정 — L1은 그 전역 사실의 two-line 사영이다. \(\nu_2\) 일치는 `theory/PARITY_2Q1_LOWER_BOUND.md` Lemma C 관찰.) |
| R1 | **일반 two-line 환원 정리** — \(d\ge4\), \((\mathrm{NR}_d)\): \(\zeta^{2k}\ne1\) \((1\le k\le d-1)\), 점 배치가 §15.3을 만족하면: \(A\)가 phase retrievable \(\iff\) 표준 시스템(§15.4)에 실해가 없다. 부가: fiber의 모든 비자명점에서 \(p_{12}\ne0\)(차트 완전성), 모든 fiber의 스킴길이 \(=C_{d-2}\) | 2026-08-02 | 독립 증명 2본: `tools_from_external_sources/004_three_approaches/approach_2/GENERAL_TWO_LINE_REDUCTION.md`(주정리 7.1, 최적 비공명 조건) · 동 `approach_3/GENERAL_D_TWO_LINE_REDUCTION.md`(Theorem A — zero-flip 분해, 차수예산, 불변체 논증, q-Wronski base-point 보조정리, miracle flatness). 주요 보조정리 전수 손검증 기록 `logs/2026-08-02_0900_claude-code_004-판독-d7-개통-d8-정리화.md`. §15.3의 \(\zeta^2\) 무한위수 규약은 모든 \(d\)의 \((\mathrm{NR}_d)\)를 함의한다 |
| R2 | **결함-1 분할 환원 정리** — 회전선점을 \((2d-5)+1\)로 두 직선 \(\zeta_1,\zeta_2\)에 나눈 구성(§15.7; 두 각 모두 비공명, \(\zeta_1/\zeta_2\notin\mathbb R\)): \(A\)가 phase retrievable \(\iff\) full-flip 시스템(차트 \(p_{12}\)·경계차트 \(p_{13}\)이 완전 피복)과 선형-\(h\) partial 층 \(2d-5\)개가 모두 실해 없음. 예산 부등식 \(2a+b\le r\)에 의해 잔여 층은 이 둘뿐이다 | 2026-08-02 | 증명: `approach_2/NINE_PLUS_ONE_RECURSIVE_BRIDGE.md`(예산 부등식·차트 피복·금지집합 유한성). 손검증 기록 `logs/2026-08-02_0900_….md` |
| T3 | \(\mathrm{PR}(8)\) — \((8,27)\) 프레임 존재. \(\zeta=\tfrac{-13+84\mathrm i}{85}\), \(r=-7,\ldots,7\), \(s=(-7,\ldots,-1,1,3,4,6,7)\) | 2026-08-02 | R1 + 표준 시스템 exact 실해 0. ① msolve 0차원·실해 0 (`verifier/d8_m27_discovery/tl_sweep_84_85neg.ms`, SHA-256 `f52cf7c3…`) ② 입력 삼자 정규화 다항식 집합 일치(우리/approach_2/approach_3 독립 생성) ③ sympy 경로 재확인 ④ \(\operatorname{rank}_{\mathbb R}\mathcal L_A=27\) exact ⑤ 비원근성: \(2\Re\zeta=-26/85\notin\mathbb Z\). 프레임 `frames/frame_d8_m27_twoline.json`. 기록 `logs/2026-08-02_0830_….md`, `_0900_….md` |
| T4 | \(\mathrm{PR}(7)\) — \((7,23)\) 결함-1 프레임 존재. \(r=-6,\ldots,6\); \(\zeta_1=\tfrac{-7+24\mathrm i}{25}\), \(S_1=(-6,\ldots,-1,1,3,4)\); \(\zeta_2=\tfrac{-13+84\mathrm i}{85}\), \(s^*=2\) | 2026-08-02 | R2 + 층 전멸 exact. ① full-flip \(p_{12}\) msolve 0차원·실해 0 (`verifier/d7_m23_discovery/full_p12.ms`, SHA-256 `52a4fef9…`; 독립 재구축과 정규화 일치) ② \(p_{13}\) 경계 복소 공집합 ③ partial 9층 전부 복소 공집합(msolve+sympy 이중 엔진) ④ \(\operatorname{rank}_{\mathbb R}\mathcal L_A=23\) exact ⑤ 비공명·\(\zeta_1/\zeta_2\notin\mathbb R\) 확인(`verifier/d7_m23_discovery/manifest.json`). 기록 `logs/2026-08-02_0900_….md` |
| T5 | \(\mathrm{PR}(10)\) — \((10,35)\) 프레임 존재. \(\zeta=\tfrac{-13+84\mathrm i}{85}\), \(r=-9,\ldots,9\), \(s=(-9,\ldots,-1,1,3,4,6,7,8,9)\) | 2026-08-02 | R1 + 표준 시스템(\(C_8=1430\)) exact 실해 0. ① msolve 0차원·실해 0 (`verifier/d10_m35_discovery/d10_standard.ms`, SHA-256 `2dbe7f6c…`) ② sympy 독립 재구축과 정규화 다항식 집합 일치(16/16) 후 msolve 재실행 실해 0 ③ 음성 대조: \(\zeta=(3+4\mathrm i)/5\), 같은 \(s\)에서 실해 140 — 파이프라인이 실해를 놓치지 않음 ④ \(\operatorname{rank}_{\mathbb R}\mathcal L_A=35\) exact ⑤ 비원근성: \(2\Re\zeta=-26/85\notin\mathbb Z\). 프레임 `frames/frame_d10_m35_twoline.json`. 기록 `logs/2026-08-02_1030_….md`, `_1130_….md` |
| T6 | **짝수 공명-탈출 정리 (Theorem E)** — 모든 짝수 \(d\ge4\)에서 \(\mathrm{PR}(d)\)가 참이다. hole pair \(a<b\in\{1,\ldots,d-1\}\), \(R_d=\{-(d-1),\ldots,d-1\}\), \(S_{d;a,b}=\{-(d-1),\ldots,-1\}\cup(\{1,\ldots,d-1\}\setminus\{a,b\})\)에 대해 \(\varepsilon_{d;a,b}>0\)이 존재하여 \(0<\lvert\Re\zeta\rvert<\varepsilon\), \(\lvert\zeta\rvert=1\), \(\sin(k\arg\zeta)\ne0\) \((k\le d-1)\)이면 two-line 프레임이 phase retrievable. 따라서 공명 사다리(§15.8)를 따르는 인증 탐색은 종료가 보장된다. \(\varepsilon\)은 비유효적 — 특정 \(d\)의 진입점 \(N_0\)는 계산으로 결정하며, 개별 프레임의 EXACT-CERTIFIED 등재는 여전히 per-\(N\) 인증서를 요구한다 | 2026-08-02 | **독립 증명 2본** (v2.3에서 이중 증명 승격): ⓐ `tools_from_external_sources/005_three_approaches/approach_3/EVEN_RESONANCE_ESCAPE_THEOREM.md` (R1 의존; base locus 분류 \(U=hE(z^2),V=hF(z^2)\) → 첫 jet \(\mathcal E_0=2t^2h(\mathrm it)h(-\mathrm it)(EF'-E'F)(-t^2)\) → \(K_h\) 제곱합·차수 갭 \(d-4<d-3\) → 컴팩트성) ⓑ `동 approach_2/ALL_EVEN_RESONANT_THEOREM.md` (더 일반: 임의 양의 유리 \(\lambda_j\); 차트 붕괴를 §2 블로업으로 해소, resonant first-jet map \(\Psi_d\)의 base-point-freeness·카탈랑 차수, §5 등호사슬 \(h+2r=D\)·\(2r=D\) 홀수 모순; §7 부록 — 홀수 \(d\) 공명 fiber는 고전 Wronski fiber로 환원, MTV 정리로 실점 정확히 \(C_{(d-3)/2}\)개: 관측 바닥 5→1, 7→2의 구조적 설명). ⓑ의 factorization 검증 스크립트 재실행 통과 + 생성기 삼자 정규화 일치(d8@N6 ↔ 정본, d12@N20 ↔ 우리 방출기) — `verifier/005_approach2_checks/`. 재검증: ① 동봉 exact 단언 스크립트 전부 통과(재실행, `verifier/even_escape_theoremE/verify_even_resonance_escape.json`) ② 주요 보조정리 전수 손검증 — 첫 jet 상수까지 재유도, 홀수 \(d\)에서 갭 소멸 확인 ③ 독립 방출기+msolve 사다리 워크: \(d=6\): 실해 8,2,**0**,0,0,0,0,0 (N=1..8) · \(d=8\): 4,2,**0**,0,0,0 (N=3..8) — 기존 fold 인증(c=−9/41=\(c_{N_4}\)) 위치와 정합, 방출기는 d=8 N=6에서 기함 정본과 정규화 일치. 기록 `logs/2026-08-02_1230_….md`, `_1330_….md`. **제3자 감사(v2.5)**: `006…/approach_1/…/ALL_EVEN_AUDIT.md` — 4단계 전부 gap 없음 판정 + 서술 주의 2건(primitive 서로소 표기 등) |
| T7 | **행렬식 패리티 하한** — \(q\ge1\), \(d=2^q+1\)이면 \(m\le4d-5\)인 **모든** 프레임은 phase retrievable하지 않다. 즉 \(m_{\mathbb C}(2^q+1)\ge4d-4\)이고, 따라서 \(\mathrm{PR}(5),\mathrm{PR}(9),\mathrm{PR}(17),\ldots\)는 **거짓**이다. (CEHV generic 상한과 결합 시 \(m_{\mathbb C}(2^q+1)=4d-4\).) **문헌 기지 결과의 재유도** — 원 증명은 **CEHV(arXiv:1312.0158) Prop 5.4/Lemma 5.5** (같은 행렬식-패리티 경로; v2.8 재귀속 — 원문 PDF 검증). HMW(arXiv:1109.5478)는 topological 경로로 4d−6 배제까지(CEHV Remark 5.6 명시). 신규성 주장 없음 | 2026-08-02 | 완전 서술 `theory/PARITY_2Q1_LOWER_BOUND.md` (스케치: 005 approach_2 handoff §3; Lemma A 판정 기준 → Lemma B \(X_{d,2}\) 차수 \(\Delta_d\) — **프로젝트 기지 상수 \(D_4{=}20\cdot D_6{=}1764\cdot D_7{=}19404\cdot D_8{=}226512\)와 전부 일치**가 공식의 exact 검증 → Lemma C \(\Delta_d=\binom{2d-3}{d-1}C_{d-2}\), \(\nu_2=2(s_2(d-1)-1)\) → Lemma D 홀수 차수 실교차, 초과교차는 컴팩트성 극한으로 처리). 검산 `theory/check_parity_2q1.py` 전부 통과 (\(\Delta_9=2{,}760{,}615\) 홀수; \(d\le100\) 홀수 차원 = 5,9,17,33,65). 기록 `logs/2026-08-02_1330_….md` |
| R3 | **Dyadic separator 정리** — \(n\)-separator := 비실점 \(2n-2\)개의 secant 절단(\(\Delta_z(U,V)=\frac{1}{2\mathrm i}(U(z)V(\bar z)-U(\bar z)V(z))=0\))이 \(\mathrm{Gr}(2,\mathbb R[t]_{\le n})(\mathbb R)\)에서 실점을 갖지 않는 것; **strong**은 추가로 모든 \(k<n\)·모든 \((2k-1)\)-부분집합이 복소 공집합. ① (배가) strong \(N\)-separator가 있으면 \(\{\mathrm ir_1,\ldots,\mathrm ir_{2N}\}\cup\{\sqrt{w_l}\}\)는 \(2N\)-separator ② (strong 완성) separator 존재 ⟹ 유리좌표 strong separator 존재 ③ (프레임) 실 앵커 \(2n+1\)개 + strong \(n\)-separator ⟹ \(4d-5\) PR 프레임 (\(d=n+1\); R1 zero-flip 정규형 사용) ④ 따라서 실앵커 Vandermonde \(\mathrm{PR}(d)\Rightarrow\mathrm{PR}(2d-1)\) ⑤ \(n\)-separator 존재 \(\iff n\ne2^\nu\) (⟸: T6 기저 + ①②; ⟹: \(C_{n-1}\) 홀수 실절단 보조정리) | 2026-08-02 | 증명 `tools_from_external_sources/005_three_approaches/approach_5/DYADIC_SEPARATOR_THEOREM.md` + 자체 감사 `PROOF_AUDIT.md`(B1–B10·공격 시도 6건). 우리 손검증: 감사 민감점 8개 전수 — 홀함수 근셈(\(D=tE(t^2)\), \(2N\)개 양근 ⟹ \(E\equiv0\)), 패리티 인수분해 완전성, lift 인수분해 \(\Delta_{z}=h(z)h(\bar z)\Delta_{w}\), **실계수 \(h\)의 켤레쌍 2배 비용 \(2e\le b\)** vs 5.1의 복소 \(h\) 1배 비용 구분, 예산 \((2N-2)-e\ge N+k-2\ge2k-1\), Lemma 2.1 2변수 복소화·2.2 사영 incidence·2.3 개방성+조밀성, T6 기저 연결(PR ⟹ separator 대우) — 로그 1430. 기계 열거 재실행 PASS(dyadic 1,398,143 + phase 357,759 튜플) `verifier/005_approach5_checks/`. **독립 제2증명(v2.5)**: `006…/approach_1/…/SQUARING_LIFT_AND_CLASSIFICATION.md` (admissible certificate 포장, Theorem 6.1 — 동일 배가 구조; 감사 `audit_squaring_lift.py` all_assertions_passed, 우리 재실행 통과) — R1·T6급 이중 증명 상태 |
| T8 | **완전 분류 (전 차원 존재 문제 종결)** — \(d\ge4\)에서 \[\mathrm{PR}(d)\iff d-1\ne2^k\iff d\notin\{5,9,17,33,\ldots\}\] ⟸: \(d-1=2^\nu q\)(\(q>1\) 홀수)이면 T6(짝수 \(q+1\) 기저) + R3②①×\(\nu\) + R3③. 특히 등재 기저 T2·T1·T3·T5에서 R3④만으로 **무조건 타워** \(4\to7\to13\to25\cdots\), \(6\to11\to21\cdots\), \(8\to15\to29\cdots\), \(10\to19\to37\cdots\) — \(\mathrm{PR}(11),\mathrm{PR}(13),\mathrm{PR}(15),\mathrm{PR}(19)\)는 T6 없이도 성립. ⟹: T7. 새로 열린 차원: 11, 12, 13, 14, 15, 16, 18, … (17, 33, …과 기지 5, 9만 제외). **주의:** 존재 정리다 — 개별 \(d\)의 명시 인증 프레임(EXACT-CERTIFIED)은 별도 절차(strong 완성 유한 열거는 종료 보장, §7 절차) | 2026-08-02 | 의존: T6 + T7 + R3 (전부 본 등재부). 종합 서술 `approach_5/DYADIC_SEPARATOR_THEOREM.md` §0·§4·§6 (2-adic 지도: \(n=2^\nu q\)). 검증 경로는 R3·T6·T7 각 행 참조. 기록 `logs/2026-08-02_1430_….md` (v2.8 추기: 논문은 §6 패리티 증명이 \(d=2,3\)에도 그대로 적용됨(\(\Delta_2=1\), \(\Delta_3=3\) 홀수)을 명시해 분류 서술을 \(d\ge2\)로 확장 — 등재 statement(\(d\ge4\))는 불변, \(d=2,3\)의 값 \(m=4,8\)은 고전 기지) |
| L3 | **이진 계단 하한 (binary staircase)** — **다항식-평가 아키텍처 한정** (실 앵커 \(2d-1\)개 + 임의 비실점 \(q\)개, §15.1 곡선): phase retrievable이면 \(q\ge d+\kappa(d)-2\), 즉 \(m\ge3d+\kappa(d)-3\), \(\kappa(d)=2^{\lfloor\log_2(d-1)\rfloor}\). 기전: \(C_{k-1}\) 홀수(⟺ \(k=2^j\))인 각 partial-flip 층이 구간 \([2k-2,\,d+k-3]\)에서 **모호성을 명시 구성**(h가 \(t\)점 흡수 → 남는 \(2k-2\)개 초평면의 \(\mathrm{Gr}(2,k+1)\) 홀수차수 실절단 → \(f=hu,g=hu^\#\)), 측정 추가 단조성이 틈을 메움. 귀결: (6,19)·(10,35)는 이 아키텍처에서 **최적**; \(4d-6\)은 \(d-2=2^s\)(4,6,10,18,…)에서 불가; 다음 표적 \((7,22)\)·\((8,25)\). **일반 프레임 하한 아님** (문서 자체 경고) | 2026-08-02 | 증명 `tools_from_external_sources/006_two_additional_approaches/approach_3/CATALAN_PARTIAL_FLIP_STAIRCASE.md`. 손검증: Theorem B의 구성적 모호성(층별 h 배정·홀수차수 실점·\(u\not\parallel u^\#\))·단조성 폐포·\(\kappa\) 끝점. 문서 §9의 검산 스크립트는 미동봉 — **우리 제작** `theory/check_staircase.py` 전 항목 통과(d≤32: 밴드 합집합 끝점=\(d+\kappa-3\), m 표, deficit-2 차단 차원 {4,6,10,18}). 기록 `logs/2026-08-02_1600_….md` |
| R4 | **Deficit-2 인증서와 squaring lift 보존** — 차원 \(D\)에서 복소점 \(M=2D-5\)개의 3조건 인증서 \((P_D^<)\) 낮은 partial 복소 공집합 · \((E_D)\) 최고 partial 삭제층(\(M-1=\dim\mathrm{Gr}(2,D-1)\)개 초평면) 실점 공집합 · \((F_D)\) full 층 실점 공집합 ⟹ \(m_{\mathbb C}(D)\le4D-6\). 이 인증서는 \(D\mapsto2D-1\) squaring lift에서 보존된다. \((E_D)\) 층 차수 \(C_{D-3}\)이 홀수인 \(D-2=2^s\)에서는 인증서 자체가 불가능(L3·§6과 정합). **seed는 미확정** — ~~첫 표적 \((7,22)\)~~ **(v2.8 정정: (7,22)는 T10에 의해 불가능 —** \(m_{\mathbb C}(7)=23\)**. 실행 가능 표적은 \(\alpha(D-1)\equiv3\ (\mathrm{mod}\ 4)\) 홀수 \(D\)(첫 후보 \((15,54)\))와 짝수 \(D\), \(D-2\ne2^s\)(예: \((8,26)\))로 이동)** | 2026-08-02 | 증명 `approach_1/…/DEFICIT2_SQUARING_LIFT.md`. 손검증: §2 예산 3분기(\(q\le D-3\)/\(q=D-2\)/\(q=D-1\), 잔존 \(\ge D+q-4\)), lift 예산 \(2r\le\deg F\)·\(r+q\le D-1\). 기계 감사 재실행 통과(`audit_deficit2_lift.py`, edge 열거 16,331,696건) `verifier/006_checks/` |
| L2 | **real-form \(w_1\) 높이 필요조건** — \(2^q\le d-1<2^{q+1}\), \(h(d):=2^{q+1}-2\)일 때, \(\operatorname{rank}_{\mathbb R}\operatorname{span}\{\Re a_j\wedge\Im a_j\}\le h(d)\)이면 \(A\)는 phase retrievable하지 않다 (임의의 real form \(J\)에 대해 성립). \(m=4d-5\) 설계의 즉시 필터: 한 real form에 사영적으로 실인 방향 수 \(r_J\le 4d-6-h(d)\) | 2026-08-02 | 증명 `approach_2/REAL_FORM_W1_HEIGHT_OBSTRUCTION.md` (mod-2 Schubert: \(x^{2M-2}\)의 \(\sigma_{M-1,M-1}\) 계수 \(=C_{M-1}\) 홀수, \(x^{2M-1}\)은 Lucas 전부-1로 소멸; nowhere-zero section ⟹ top \(w\) 소멸 모순). 손검증: (1.1) 항등식 직접 전개·높이 공식 두 기둥·section 논증 (로그 1330). 조합 검증 스크립트 재실행 통과(\(d\le256\)) `verifier/005_approach2_checks/w1_height_rerun.json` |
| T9 | **Rank-one half-spinor 장애와 dyadic 가족 정확 최소값** — 짝수 \(d\ge4\), \(m=4d-6\)인 phase-retrievable rank-one 프레임이 존재한다고 가정하면: Parseval 정규화 후 중심화 강도 사상 \(G:\mathbb{CP}^{d-1}\to E_0\cong\mathbb R^{4d-7}\)은 매끄러운 embedding(단사 ⟸ PR, immersion ⟸ rank-2 kernel 판정: \(X=xz^\dagger+zx^\dagger\), \(Xx=z\)); 임의 비영 열의 초평면 \(H\cong\mathbb{CP}^{d-2}\) 위에서 상수 normal \(\gamma=e_j-\tfrac1m\mathbf1\)이 \(\nu|_H\cong\underline{\mathbb R}\oplus\eta\)를 주고(rank-one이 \(d\rho_j|_{TM|_H}=0\)을 강제), \(G(H)\subset\Pi\cong\mathbb R^{4d-8}\)(affine 초평면)에 \(M\)이 \(H\)를 따라 접하므로 \(\xi=N_{H/\Pi}\)는 middle-dimensional(\(\operatorname{rank}\xi=\dim_{\mathbb R}H=2d-4\)) ⟹ \(e(\xi)=0\)(compact-support Gysin \(H_c^{2d-4}(\mathbb R^{4d-8})=0\) / homological self-intersection 2경로) ⟹ \(0=h\,e(\eta)\) ⟹ \(e(\eta)=0\)(\(h\cdot h^{d-3}\) 단사); \(w_2(\eta)=w_2(TM|_H)=dh\bmod2=0\)이라 \(\eta\)는 spin(단일 spin 구조); \(e(\eta)=0\) ⟹ \(\operatorname{ch}(S^+{-}S^-)=0\) ⟹ (torsion-free \(K^0\)) \([S^+(\eta)]=[S^-(\eta)]=2^{d-4}(1+\mu)^{d/2}(1+\mu/2)^{-d}=\Theta_d(\mu)\in K^0(\mathbb{CP}^{d-2})=\mathbb Z[\mu]/(\mu^{d-1})\). \(d-2=2^s\)이면 \(\mu^{d-2}\) 계수가 \((A-dB)/4+\mathbb Z\), \(A=\binom{2n+1}{n},B=\binom{2n}{n-1},n=2^s\), \(\nu_2(A)=1<4\le\nu_2(dB)\) ⟹ **반정수** — 실번들 정수성에 모순. 따라서 \(d-2=2^s\)에서 \((d,4d-6)\) rank-one 프레임은 존재하지 않고, Wang–Xu 하한 \(m\ge4d-2-2\alpha(d-1)\)(\(\alpha(2^s+1)=2\) ⟹ \(\ge4d-6\))과 결합해 \(m_{\mathbb C}(2^s+2)\ge4d-5\), T8 상한과 결합해 \[m_{\mathbb C}(2^s+2)=4d-5\qquad(d=4,6,10,18,34,66,\ldots)\] — Huang(arXiv:2607.27719, \(d=4\))의 무한 dyadic 가족 일반화. **스코프:** 임의 rank-one measurement-vector 프레임(genericity·two-line·equal-norm·독립성 불요); 고랭크 PSD observable에는 미적용(rank-one이 hyperplane-criticality에 본질적) | 2026-08-02 | 증명 `tools_from_external_sources/007_parallel_research/01_spinor_geometry_completion_2026-08-02/GENERAL_RANK_ONE_SPINOR_OBSTRUCTION.md` + 자체 감사 `PROOF_AUDIT.md`(rank 장부 전수·공격시도 해소·\(e(\xi)=0\) 독립 2경로). 우리 손검증: 전 사슬 재유도 — Parseval 필요성(PSD kernel 소거), immersion 계산, \(\gamma\)의 normal성(\(\|\gamma\|^2=1-\tfrac1m\)), \(\langle\gamma,y\rangle=y_j\) on \(E_0\), exact sequence \(0\to N_{H/M}\to\xi\to\eta\to0\)의 flag 유도, \(\Sigma(W_{\mathbb R})=(\det W)^{-1/2}\Lambda^\bullet W\)의 관례 무관성(\(L^{d/2}(1+L^{-1})^d=L^{-d/2}(1+L)^d\)), rank 검산 \(2^{d-4}\), \(d=4\)에서 \(\Theta_4=1-\tfrac12\mu^2\)로 Huang 재현, 2-adic 값 수치 재검(\(n=2,4\)). 기계 재검증 `verifier/007_spinor_checks/`: ① 동봉 3경로 exact 검증기 재실행 EXACT-PASS(직접 μ-급수/K-환 역원/Chern character, 짝수 \(d\le128\)) — 보고서 동봉본과 바이트 동일 ② 독립 2-adic 감사 재실행 INDEPENDENT-2ADIC-PASS(\(s\le64\) 기호적·\(s\le12\) exact) ③ 구 PENDING `verify_spinor_obstruction.py` 재실행 출력이 동봉 legacy 교차대조와 동일. 문헌 검증: WX 하한 \(4d-2-2\alpha(d-1)\)와 \(d=4\) 기존 하한 10을 Huang 논문 본문에서 직접 확인(HMW \(4d-3-2\alpha\)의 개선). SHA256SUMS 전 파일 OK. 기록 `logs/2026-08-02_1700_claude-code_007-스피너-기하-완성-T9-등재.md` |
| R5 | **Dyadic fold–lift–quotient 합류 정리 (구조)** — half-turn 방정식 \(U(t)V(-t)=U(-t)V(t)\)의 공통인자 envelope \(\mathfrak B_{2n}\): \(W\in\mathfrak B_{2n}\iff U=H\,P(t^2),\ V=H\,Q(t^2)\) (\(H=\gcd\), \(P,Q\) 서로소, \(h+2k\le2n\)); 실평면에서 \(\mathfrak B_{2n}(\mathbb R)\iff\Delta_{\mathrm ir_j}=0\ (j=1,\ldots,2n\), 서로 다른 양수) — q-공명 base locus와 separator 허수 블록이 **동일 envelope**. 그 위에서 ① 하행(T6 방향): \(J_0=2t^2H(\mathrm it)H(-\mathrm it)\operatorname{Wr}_x(P,Q)(-t^2)\) — 공명 first-jet 법선 사상 = lower classical Wronski ② 상행(R3 방향): \(\Delta_z=H(z)H(\bar z)\Delta_{z^2}(P,Q)\) — separator lift = \(z^2\) pullback ③ primitive 층(\(H=1\))에서 정확한 역: \(t^{-1}J_0(F_n^+W)=-\operatorname{Wr}_t(F_n^-W)\), \(\Delta_z(F_n^+W)=\Delta_{z^2}(W)\) ④ 공명 real fiber는 primitive top stratum으로 정확히 접힘(양근 squarefree target이 \(N_H\ge0\)로 \(H\) 소거, 차수 등호사슬 \(h+2k=2n\)) ⟹ \(\#\mathcal R_n(E)=C_{n-1}\) (MTV reduced-real; **관측 바닥 \(d=5\to1\), \(7\to2\)의 확정적 설명**) ⑤ Purbhoo 사전: 원형 좌표화에서 half-turn \(=\operatorname{pr}^{N/2}\) (**promotion 반주기 — evacuation 아님**; \(\gamma^{N/2}=\operatorname{diag}(-1,1)\), \(t\mapsto-t\); reflection 쪽이 \(\operatorname{ev}\circ\operatorname{pr}^k\)); 공명 Catalan은 2-core \((1)\) fixed Richardson 성분의 2-quotient — \((2n-1,2n-2)/(1)\stackrel{2\text{-quot}}{\mapsto}(n-1,n-1)\), \(f^{(n-1,n-1)}=C_{n-1}\); 전체 직사각형 half-turn 고정점수는 \(\binom{2n-1}{n-1}\ne C_{n-1}\) (d=5: 1 vs 3, d=11: 14 vs 126). **지위: 구조 정리** — T8의 논리적 필요조건 아님; T6·R3이 같은 half-turn descent 대수의 두 방향임을 확정. 표지는 chamberwise(판별식 횡단 전역 단일값 아님); 임의 cycle-type character 확장 불사용 | 2026-08-02 | 증명 `tools_from_external_sources/007_parallel_research/03_dyadic_fold_lift_tableaux_2026-08-02_bundle/DYADIC_FOLD_LIFT_QUOTIENT_THEOREM.md`. 우리 손검증: §3.1 인수분해(\(A(s)\mid A(-s)\), \(\varepsilon=\pm1\), 홀홀은 서로소성 모순), §3.2 홀함수 근셈(\(D=sL(s^2)\), \(2n\)근 ⟹ \(L\equiv0\)), §3.4 first-jet 전 계산 재유도(\((a'-b')=(−4\mathrm it^2)\), \(dc/d\phi=-1\), \(1/\sin\phi\) 무기여 — **T6 등재식과 부호까지 일치**), §3.5 pullback(**R3 등재 lift 인수분해와 일치** — 독립 문서 간 교차 정합 2건), §3.6 차수 등호사슬·\(N_H\mid E\) positivity 논증, §3.9 β-set 주판 재계산(\(\mu=(1)\): \(\{0,2\}\); \(\lambda=(2n-1,2n-2)\): \(\{2n-2,2n\}\to(n-1,n-1)\); full: \(\{2n-1,2n\}\to((n),(n-1))\), \(\binom{2n-1}{n-1}\)), 표값 재검(d=5,7,9,11,13). 기계 재실행 `verifier/007_foldlift_checks/rerun_check.json` — 대수 5경로(SymPy/QQ·순수 Fraction·Gaussian secant·Vandermonde 행렬식·예산 전수, \(n\le9\), 32 exact trials) + 조합 5경로(2-core parity 분류·rim-domino 재귀·hook 공식·full rectangle 대조·promotion/evacuation 직접 구현 \(m\le9\): \(\operatorname{pr}^{2m}=1\), \(\operatorname{ev}^2=1\), \(\operatorname{ev}\operatorname{pr}\operatorname{ev}=\operatorname{pr}^{-1}\), \(\#\mathrm{Fix}(\operatorname{pr}^m)=\#\mathrm{SRT}_2\)) **ALL_CHECKS_PASSED**; CHECKSUMS 전 파일 OK, 스크립트 SHA `1f6428c4…` 일치. 문헌: Purbhoo TAMS **365** (2013) no.4, 1977–2030 (arXiv:1104.0870) 실재·내용 확인(순환군 고정점=ribbon tableaux). **스코프:** 외부 정리(Purbhoo Thm 1.7/1.8·Lem 2.6/2.7/4.5/4.8/4.12, MTV)는 인용 입력 — 동봉 스크립트는 그 입력의 유한 사례와 내부 항등식 전부를 exact 재검증(기계 증명 주장 아님). 기록 `logs/2026-08-02_1730_claude-code_007-03-fold-lift-quotient-R5-등재.md` |
| R6 | **Character-zero lifting 3부작 (구조)** — 홀수 \(d=2e-1\ge5\), \(n=e-2\), \(N=d-3\). **(a) exact split–Wronski first-normal 사전**: 유리 split datum \(B=((s_\nu,\rho_\nu))_{\nu=1}^{2d-4}\) (\(\zeta_\rho(\varepsilon)=\frac{2u+\mathrm i(1-u^2)}{1+u^2}\), \(u=\rho\varepsilon/2\) — 단위원 유리 매개화)가 (BF) 홀수-평가 rank \(d-1\) + (IK) 보간행렬 \(\mathcal M_B=[x_\nu^k\,|\,2\rho_\nu s_\nu x_\nu^k]\) rank \(2d-4\)·kernel \(=\mathbb Q(C_B,E_B)\)·\(\deg E_B=N\) squarefree를 만족하면, deformation-to-normal-cone **top initial scheme**(raw fiber 아님 — DNC 정의 명시)은 \(\operatorname{Gr}(2,e)\)의 classical Wronski fiber \(\{\operatorname{Wr}(P,Q)(-x)\propto E_B\}\)와 scheme-동형 (결합 first-jet \(s_\nu C(s_\nu^2)+2\rho_\nu s_\nu^2E(s_\nu^2)\); normal map \(\Theta_L\) 동형 — Lemma 4.3 차수 논증; (REG) 추가 시 reduced·횡단적). **μ는 line-block 크기가 아니라 \(E_B\)의 root-orbit type \((2^q,1^r)\)로만 결정** — matching-pair 보조정리: \(\pm s\) 쌍은 \(\rho_++\rho_-\ne0\)이면 실근 \(s^2\)를 강제. 역사전(Prop 6.1): 임의 유리 \((C,E)\), \(\gcd=1\)은 \(\rho_i=-C(x_i)/(2s_iE(x_i))\)로 실현 가능. **(b) 이진 character-zero 실현 정리**: \(\mu=(2^q,1^r)\vdash2n\)에서 \(\chi^{(n,n)}(\mu)=0\iff\) 그 root chamber에 실-공(complex regular·squarefree) **유리** Wronski target 존재 \(\iff\) (BF)(IK)(REG)+top real locus 공집합인 유리 split 존재. **χ=0은 "모든 target 공집합"이 아님** — d=7 exact 반례쌍: 같은 \((2,1,1)\)·χ=0에서 \(\Delta_W=e_2^2+12e_0e_4-3e_1e_3\)의 부호로 실 fiber 2 vs 0 (\(\operatorname{Gr}(2,4)\) Plücker 유도). two-row 공식 \(\chi^{(n,n)}(\mu)=[x^n]\prod(1+x^{\mu_j})-[x^{n-1}]\prod(1+x^{\mu_j})\) (Young rule 증명 — approach_4 공식의 정리 승격). **(c) 경계 인증 유리각 lift**: complete root-budget certificate tree(proper DNC 콤팩트화·top 공집합·경계 strata의 인증된 child로의 real morphism·**완전 피복**(root-budget 부등식만으론 불충분 — Rees/saturation 등 별도 인증 필요)·wall 유한 목록)가 주어지면 충분히 작은 유리 \(\varepsilon\)에서 real ambiguity 공집합 + Gaussian-유리 비원근각(\(2\Re\zeta\) 유리 대수적 정수 ⟹ 정수 논증 — §15.3 규약과 정합). **귀결**: d=11 실험 해석 프로토콜 — 완주 후 slopes·\(\mathcal M_B\) rank·\(E_B\)·squarefree·실근수·\(\mu_B\) 보고 필수(\(\chi^{(4,4)}(2,1^6)=4\) 예측은 \(\mu_B=(2,1^6)\)일 때만 유효; 자연 defect-1 경로는 \(1^8\)(χ=14) 가능); d=13은 이진 chamber χ 값 \((42,14,6,2,2,-10)\) — **0 전무**, part 3(예: \((3,1^7)\), χ=0)은 LP chamber 밖이라 별도 이론 필요. **지위: 구조 정리** — 새 차원 존재정리 자동 추가 아님(각 아키텍처의 complete tree가 별도 필요). 금지 문장 5종 명시(문서 §15) | 2026-08-02 | 증명 `tools_from_external_sources/007_parallel_research/02_paper1_character_zero_lifting/CHARACTER_ZERO_LIFTING_THEOREM.md`. 우리 손검증: Lemma 3.1 결합 first-jet 전 전개(\(\varepsilon t(PB-AQ)(-x)\) 재유도 — T6·R5 등재식과 정합), Weierstrass 매개화(\(|\zeta|=1\)·\(d\Re\zeta/d\varepsilon=\rho\)), Lemma 4.3 동형(\(PB=AQ\)·서로소·차수 \(e-1\) 강제·차원 \(2e-2\) 일치), Thm A의 \(R^2\mid\operatorname{Wr}\) squarefree 배제·Artinian unit 소거, Lemma 5.2(\(\pi_k\) 생성함수+Young rule), §8 \(\operatorname{Gr}(2,4)\) 판별식 전 유도(Wr 계수↔Plücker (8.2)·이차식 (8.3)·\(\Delta_W\) (8.4)), Thm B 양방향(LP 하한·sharpness+개집합 3중 밀도 논증), Thm C(postorder+properness·비원근 정수 논증), χ 수기 재계산 4건(\(30-26=4\)·\(6-6=0\)·\(C_5=42\)·\(-10\)). 기계 재실행 `verifier/007_charlift_checks/`: 주 검증기(12개 항목: 매개화·first-jet e≤7·GL₂ 공변성·(BF)(IK) 이중 엔진·squarefree/Sturm·**Murnaghan–Nakayama 독립 대조 294 partitions**·Plücker·matching-pair·역사전·root-budget·d11/d13 표) **ALL_EXACT_CHECKS_PASSED** + stdlib 완전 독립 감사(SymPy 불사용, Fraction RREF·Sturm 자체 구현) **PASSED** + 교차 합치 **PASSED** — 동봉본과 수학 필드 전부 동일(차이는 파이썬 버전 메타뿐). MANIFEST 16파일 OK. 문헌: LP(arXiv:1907.11924, Inventiones — 기검증) Thm 1.3·Cor 1.4·Thm 5.1·Ex 5.2(iv) 인용 입력. 기록 `logs/2026-08-02_1800_claude-code_007-02-character-zero-lifting-R6-등재.md` |
| T10 | **홀수 α=2 가족 정확 최소값** — 홀수 \(d\ge7\), \(\alpha(d-1)=2\) (즉 \(d=2^k+2^j+1\), \(k>j\ge1\); \(d=7,11,13,19,21,25,\ldots\))에서 \[m_{\mathbb C}(d)=4d-5.\] 하한: Wang–Xu Thm 5.2 — \(d>4\)에서 \(m\ge4d-2-2\alpha+\epsilon_\alpha\), 홀수 \(d\)·\(\alpha\equiv2\ (\mathrm{mod}\ 4)\)이면 \(\epsilon_\alpha=1\) ⟹ \(\ge4d-5\) (generalized(행렬) 측정에 대한 하한이므로 rank-one 프레임에 그대로 전이; 측정 개수 관례 동일 확인). 상한: T8 (\(d-1=2^k+2^j\ne2^\nu\)). **\(m_{\mathbb C}(7)=23\)은 T4의 명시 인증 프레임이 달성** — 정확값+실물. 귀결: \((7,22)\)·\((11,38)\)·\((13,46)\) 등 \(4d-6\)은 이 가족에서 불가능(04 계산 라인의 one-line 소진 음성·W₀ F-실패의 사후 설명); d=11 배터리는 완주 시 \((11,39)\) 명시 달성 인증이 됨 | 2026-08-02 | 하한 문헌 검증: WX arXiv:1605.08034 **원문 PDF 직접 판독** (`verifier/008_review_checks/wx.txt` 보존) — Thm 5.2의 \(\epsilon_\alpha\) 정의·\(d>4\) 범위·\(m_F(d)\)가 행렬 측정 최소값(§1.3 정의)임을 확인, Thm 5.3(generalized 정확값 3가족)과 교차 정합; \(\epsilon\) 항의 원천은 HMW Thm 6/Mayer(홀수 d 부분경우 +1/+2)로 추적. 상한: T8 등재 검증 경로. 조립 산술 재검: \(d=7\): \(28-2-4+1=23\) ✓, \(d=11\): \(44-2-4+1=39\) ✓. 스코프: \(d=4\)는 WX 범위 밖(Huang이 별도 확정, T9 s=1). 기록 `logs/2026-08-02_2000_claude-code_008-review2-반영-T10-등재-T7-재귀속.md` |

등재 규칙: 새 명제는 인증 파일 경로와 독립 재검증 경로를 명시해 이 표에 추가하고 문서 버전을 올린다(§24).

---

## 2. 예약 기호

| 기호 | 고정 의미 |
|---|---|
| \(d\) | 신호의 복소 차원 |
| \(m\) | 측정벡터의 개수 |
| \(j\in[m]\) | 측정 인덱스 |
| \(p,q\in[d]\) | 신호 좌표 또는 행렬 인덱스 |
| \(\rho_A\) | \(\operatorname{rank}_{\mathbb R}\mathcal L_A\) |
| \(s_A\) 또는 문맥상 \(s\) | \(\dim_{\mathbb R}\ker\mathcal L_A=d^2-\rho_A\) |
| \(\ell\in[s]\) | kernel basis 인덱스 |
| \(x,y\in\mathbb C^d\) | 비교할 두 신호 |
| \(x_\star\) | 기준 신호 또는 ground truth |
| \(\hat x\) | 추정 신호 |
| \(x^\star\) | 최적화 문제의 최적해 |
| \(a_j\in\mathbb C^d\) | 제\(j\) 측정벡터 |
| \(A\in\mathbb C^{d\times m}\) | 측정벡터를 열로 모은 행렬 |
| \(b\in\mathbb R^m\) | intensity 관측 데이터 |
| \(P_j=a_ja_j^\dagger\) | 제\(j\) rank-one PSD 측정행렬 |
| \(X_x=xx^\dagger\) | 신호 \(x\)의 lifted rank-one PSD 행렬 |
| \(Q\in\mathrm{Herm}(d)\) | ambiguity 또는 kernel 행렬 |
| \(B_1,\ldots,B_s\) | \(\ker\mathcal L_A\)의 Hermitian basis |
| \(t=(t_1,\ldots,t_s)^\top\in\mathbb R^s\) | kernel 좌표 |
| \(Q(t)=\sum_{\ell=1}^s t_\ell B_\ell\) | kernel의 일반 원소 |
| \(\Phi_A\) | 비선형 intensity 측정맵 |
| \(\mathcal L_A\) | Hermitian 행렬에 작용하는 lifted 선형맵 |
| \(\mathrm i\) | 허수단위, \(\mathrm i^2=-1\) |
| \(\omega=e^{\mathrm i\theta}\) | 전역위상 인자 |
| \(\theta\) | 전역위상 각도 |
| \(\varphi\) | 공간적으로 변하는 물리적 phase field |
| \(r\in\mathbb R^n\) | 연속공간의 위치벡터, 사용할 때 명시 |
| \(k\in\mathbb R^n\) | wavevector 또는 spatial angular frequency, 사용할 때 명시 |

또한

\[
[n]:=\{1,2,\ldots,n\},
\qquad
\mathbb N:=\{1,2,3,\ldots\},
\qquad
\mathbb N_0:=\{0,1,2,\ldots\}.
\]

수학식에서는 1-based indexing을 쓴다. 코드에서는 해당 언어의 표준에 따라 0-based indexing을 쓰며, 수학의 \(a_j\)가 코드의 `A[:, j-1]`에 대응함을 기억한다.

---

## 3. 스칼라, 벡터, 행렬

### 3.1 기본체

별도 선언이 없으면

\[
\mathbb F=\mathbb C.
\]

실수 위상복원을 다룰 때에는 \(\mathbb F=\mathbb R\)을 명시한다. 한 문단 안에서 \(\mathbb R\)과 \(\mathbb C\)를 오갈 때에는 \(\dim_{\mathbb R}\), \(\dim_{\mathbb C}\)를 반드시 구분한다.

### 3.2 열벡터

모든 벡터는 열벡터이다.

\[
x=
\begin{bmatrix}
x_1\\ \vdots\\ x_d
\end{bmatrix}
\in\mathbb C^d,
\qquad
x^\dagger=
\begin{bmatrix}
\bar x_1&\cdots&\bar x_d
\end{bmatrix}.
\]

논문 본문에서는 벡터를 굵게 쓰지 않는다. 벡터인지 스칼라인지는 선언된 형과 문맥으로 구분한다. 그림이나 슬라이드에서 굵은 글꼴을 쓰더라도 수식 의미는 변하지 않는다.

### 3.3 전치, 켤레, adjoint

\[
A^\top:=\text{transpose},
\qquad
\bar A:=\text{entrywise complex conjugate},
\qquad
A^\dagger:=\bar A^\top.
\]

별표 \(A^*\)는 adjoint, scalar conjugate, dual map 등으로 문헌마다 뜻이 달라지므로 프로젝트 내부의 기본 표기로 사용하지 않는다. 스칼라 복소켤레는 \(\bar z\), 연산자 adjoint는 \(A^\dagger\)로 쓴다.

### 3.4 허수단위와 phase

허수단위는 인덱스 \(i\)와 구별하기 위해

\[
\mathrm i^2=-1
\]

로 쓴다. 코드에서는 `1j`를 사용한다.

비영 복소수의 principal argument는

\[
\arg z\in(-\pi,\pi]
\]

로 둔다. 전역위상 각도 자체는 \(\theta\in\mathbb R/(2\pi\mathbb Z)\)로 이해한다.

### 3.5 표준 행렬 기호

\[
I_d:=d\times d\text{ identity},
\qquad
0_{p\times q}:=p\times q\text{ zero matrix},
\]

\[
e_p:=\text{제 }p\text{ 표준기저벡터},
\qquad
E_{pq}:=e_pe_q^\top.
\]

차원이 완전히 명백할 때만 아래첨자를 생략하여 \(I\), \(0\)으로 쓴다.

### 3.6 합 규약

반복 인덱스에 대한 **Einstein summation은 기본적으로 사용하지 않는다**. 합은 \(\sum\)으로 명시한다. 텐서 또는 연속체 유도에서 Einstein convention이 유리하면 해당 절 첫머리에

> Einstein summation convention is active in this subsection.

라고 선언한다.

유클리드 공간 \(\mathbb C^d\)에서는 위·아래 인덱스로 row/column을 구분하지 않는다. dual과 adjoint는 \(\dagger\)로 처리한다. 진짜 공변·반변 구조가 필요한 미분기하 문맥에서만 upper/lower index를 사용한다.

### 3.7 집합 포함

\(X\subseteq Y\)는 equality를 허용하고, proper inclusion은 \(X\subsetneq Y\)로 쓴다. 의미가 모호한 \(\subset\)은 가급적 쓰지 않는다.

---

## 4. 복소 내적과 bra–ket

### 4.1 물리학 내적 convention

\[
\boxed{\langle x,y\rangle:=x^\dagger y}
\]

으로 고정한다. 따라서

\[
\langle \alpha x,y\rangle=\bar\alpha\langle x,y\rangle,
\qquad
\langle x,\alpha y\rangle=\alpha\langle x,y\rangle.
\]

즉 첫 번째 인자에는 켤레선형, 두 번째 인자에는 선형이다.

### 4.2 bra–ket 대응

\[
|x\rangle\equiv x,
\qquad
\langle x|\equiv x^\dagger,
\qquad
\langle x|y\rangle=x^\dagger y,
\]

\[
|x\rangle\langle x|=xx^\dagger.
\]

개념 설명에서는 bra–ket을 사용할 수 있지만, 좌표 계산과 CAS 입력에서는 행렬 표기 \(x\), \(x^\dagger\), \(xx^\dagger\)를 기본으로 한다. 한 유도 안에서 두 표기를 불필요하게 번갈아 쓰지 않는다.

### 4.3 복소공간의 실수 내적

복소벡터공간을 실수 다양체로 볼 때에는

\[
\langle x,y\rangle_{\mathbb R}
:=\Re(x^\dagger y)
\]

를 쓴다. 이 내적에 관한 직교여공간은 \(\perp_{\mathbb R}\)로 표기한다.

---

## 5. Norm, trace pairing, spectrum

### 5.1 벡터 norm

\[
\|x\|_2:=\sqrt{x^\dagger x}.
\]

다른 norm과 혼동이 없을 때만 \(\|x\|\)로 줄인다.

### 5.2 행렬 norm

\[
\|A\|_F:=\sqrt{\operatorname{tr}(A^\dagger A)},
\]

\[
\|A\|_2:=\sup_{\|x\|_2=1}\|Ax\|_2=\sigma_1(A),
\]

\[
\|A\|_*:=\sum_r\sigma_r(A).
\]

각각 Frobenius norm, spectral/operator norm, nuclear norm이다.

### 5.3 Frobenius 내적

\[
\langle X,Y\rangle_F:=\operatorname{tr}(X^\dagger Y).
\]

\(X,Y\in\mathrm{Herm}(d)\)이면

\[
\langle X,Y\rangle_F=
\operatorname{tr}(XY)\in\mathbb R.
\]

부동소수점 계산에서 작은 허수부가 나왔다고 바로 `.real`로 버리지 않는다. 먼저 Hermitian residual을 확인한 뒤 roundoff로 판단된 경우에만 실수부를 취한다.

### 5.4 고윳값과 특이값

Hermitian 행렬의 고윳값은

\[
\lambda_1(Q)\ge\lambda_2(Q)\ge\cdots\ge\lambda_d(Q)
\]

로 정렬한다. 일반 행렬의 특이값은

\[
\sigma_1(A)\ge\sigma_2(A)\ge\cdots\ge0
\]

로 정렬한다.

\[
\kappa_2(A):=\frac{\sigma_1(A)}{\sigma_{\min}(A)}
\]

는 비영 특이값에 관한 2-norm condition number이다. rank-deficient 행렬에는 \(\kappa_2(A)=\infty\)로 둔다.

### 5.5 Hermitian, PSD, inertia

\[
\mathrm{Herm}(d):=\{Q\in\mathbb C^{d\times d}:Q^\dagger=Q\},
\]

\[
Q\succeq0
\iff
x^\dagger Qx\ge0\quad\forall x\in\mathbb C^d,
\]

\[
Q\succ0
\iff
x^\dagger Qx>0\quad\forall x\ne0.
\]

\(n_+(Q)\), \(n_-(Q)\), \(n_0(Q)\)는 각각 양, 음, 영 고윳값의 개수이며 중복도를 센다.

### 5.6 선형대수 연산자

\[
\ker T,
\qquad
\operatorname{ran}T,
\qquad
\operatorname{rank}T,
\qquad
\operatorname{span}_{\mathbb F}S.
\]

복소 허수부 \(\Im\)와 혼동을 피하기 위해 선형맵의 image는 \(\operatorname{ran}\)으로 쓴다. 행렬 rank는 기본적으로 그 행렬의 스칼라체 위에서 계산하며, 실수 선형맵인 \(\mathcal L_A\)에는 \(\operatorname{rank}_{\mathbb R}\)를 명시한다.

---

## 6. 원소별 연산, vec, logarithm

### 6.1 원소별 연산

- \(u\odot v\): Hadamard product.
- \(u\oslash v\): 원소별 나눗셈.
- \(|u|\): 문맥상 명백할 때 원소별 절댓값.
- \(|u|^{\odot2}:=\bar u\odot u\): 원소별 절댓값 제곱.
- \(u^{\odot p}\): 원소별 \(p\)제곱.
- \(\operatorname{diag}(u)\): \(u\)를 대각에 둔 행렬.

벡터에 대한 \(u^2\)는 모호하므로 쓰지 않고 \(u^{\odot2}\)를 쓴다.

### 6.2 vectorization

\(\operatorname{vec}(A)\)는 **열 우선(column-major)**으로 열을 차례로 쌓는다. 따라서

\[
\operatorname{vec}(uv^\dagger)=\bar v\otimes u,
\]

\[
\operatorname{vec}(AXB)
=(B^\top\otimes A)\operatorname{vec}(X).
\]

코드에서 이를 구현할 때에는 NumPy 기준 `order="F"`를 사용한다.

### 6.3 logarithm

\[
\log x:=\ln x.
\]

밑이 2이면 \(\log_2x\), 밑이 10이면 \(\log_{10}x\)로 쓴다.

---

## 7. 위상복원 측정모델

### 7.1 측정 family와 행렬 방향

\[
A=[a_1\ \cdots\ a_m]\in\mathbb C^{d\times m}.
\]

\((a_1,\ldots,a_m)\)은 순서가 있는 측정 family이다. 실제로 \(\mathbb C^d\)를 span할 때 엄밀한 의미의 frame이다. 프로젝트에서는 편의상 \(A\)를 frame matrix라고 부르되, span 여부는 필요할 때 확인한다.

\(A\)는 synthesis matrix이고 \(A^\dagger\)는 analysis matrix이다.

\[
A^\dagger x
=
\begin{bmatrix}
a_1^\dagger x\\ \vdots\\ a_m^\dagger x
\end{bmatrix}
\in\mathbb C^m.
\]

일부 문헌과 라이브러리는 측정벡터를 행으로 둔다. 외부 코드를 가져올 때에는 shape를 확인하여 이 convention으로 변환한다.

### 7.2 intensity map

\[
\boxed{
\Phi_A:\mathbb C^d\to\mathbb R_{\ge0}^m,
\qquad
\Phi_A(x)=\bigl(|a_j^\dagger x|^2\bigr)_{j=1}^m.
}
\]

bra–ket으로는

\[
[\Phi_A(x)]_j
=|\langle a_j|x\rangle|^2
=\langle x|P_j|x\rangle.
\]

측정맵은

\[
\Phi_A(cx)=|c|^2\Phi_A(x)
\qquad(c\in\mathbb C)
\]

로 homogeneous하다. 절대 intensity scale이 보존되는 이상적 모델에서는 amplitude는 관측되고, 남는 불가피한 자유도는 unit-modulus 전역위상이다.

이상적 무잡음 데이터는

\[
b=\Phi_A(x_\star)
\]

로 쓴다. 잡음모델은 자동으로 가정하지 않고 반드시 별도로 선언한다. 예:

\[
b=\Phi_A(x_\star)+\varepsilon,
\]

또는

\[
b_j\sim\operatorname{Poisson}
\bigl(\eta|a_j^\dagger x_\star|^2+\beta_j\bigr).
\]

### 7.3 전역위상 quotient

\[
\mathbb T:=\{\omega\in\mathbb C:|\omega|=1\}
\cong U(1).
\]

\[
x\sim_{\mathbb T}y
\iff
\exists\omega\in\mathbb T:\ y=\omega x.
\]

위상 orbit은

\[
[x]_{\mathbb T}:=\{\omega x:\omega\in\mathbb T\}
\]

로 쓴다. 단순한 \([x]\)는 사영공간의 동치류와 혼동되므로 피한다.

정규화하지 않은 신호의 자연스러운 정의역은 \(\mathbb C^d/\mathbb T\)이다. \(\mathbb{CP}^{d-1}\)는 모든 비영 복소 스케일을 동일시하므로, 단위 norm을 고정한 뒤 phase만 quotient할 때에만 같은 기하로 해석한다.

### 7.4 phase retrievable의 정의

\[
A\text{ is phase retrievable}
\iff
\Phi_A(x)=\Phi_A(y)
\Longrightarrow
x\sim_{\mathbb T}y
\quad\forall x,y\in\mathbb C^d.
\]

\(x=0\)도 포함한다. 따라서 \(\Phi_A(y)=0\)이면 반드시 \(y=0\)이어야 한다.

### 7.5 frame operator와 Gram matrix

\[
S_A:=AA^\dagger=\sum_{j=1}^m a_ja_j^\dagger
\]

는 frame operator,

\[
G_A:=A^\dagger A
\]

는 Gram matrix이다.

“측정벡터가 정규화되었다”는 말은 \(\|a_j\|_2=1\)이 모든 \(j\)에 대해 성립한다는 뜻이며, 기본 가정은 아니다.

### 7.6 injectivity를 보존하는 프레임 변환

다음 변환은 phase retrievability를 보존한다.

\[
A'=TAD\Pi,
\]

여기서

- \(T\in\mathrm{GL}_d(\mathbb C)\),
- \(D\in\mathbb C^{m\times m}\)는 대각원소가 모두 비영인 대각행렬,
- \(\Pi\)는 permutation matrix이다.

실제로

\[
A'^\dagger x
=\Pi^\dagger D^\dagger A^\dagger T^\dagger x,
\]

이므로 출력 순열, 각 intensity의 비영 양의 스케일, 신호좌표의 가역변환만 생긴다.

특히 각 \(a_j\)의 비영 복소 스케일은 injectivity를 바꾸지 않는다. 따라서 exact certificate용 프레임은 normalization에서 생기는 제곱근을 피하기 위해 Gaussian integer 또는 Gaussian rational 좌표로 저장한다. 수치 conditioning을 볼 때만 별도의 정규화 복사본을 만든다.

---

## 8. lifted formulation

### 8.1 rank-one lift와 측정행렬

\[
X_x:=xx^\dagger\in\mathrm{Herm}(d),
\qquad
X_x\succeq0,
\qquad
\operatorname{rank}X_x\le1.
\]

\(x\ne0\)이면 rank는 정확히 1이다.

\[
P_j:=a_ja_j^\dagger=|a_j\rangle\langle a_j|.
\]

\(a_j\)가 unit vector라는 가정은 없으므로 일반적으로 \(P_j^2\ne P_j\)이다. 기본 명칭은 **rank-one PSD measurement matrix**이며, \(\|a_j\|_2=1\)일 때에만 orthogonal projector라고 부른다.

### 8.2 lifted 선형맵

\[
\boxed{
\mathcal L_A:\mathrm{Herm}(d)\to\mathbb R^m,
\qquad
[\mathcal L_A(Q)]_j
:=a_j^\dagger Qa_j
=\operatorname{tr}(P_jQ).
}
\]

따라서

\[
\Phi_A(x)=\mathcal L_A(X_x).
\]

\[
\rho_A
:=\operatorname{rank}_{\mathbb R}\mathcal L_A
=\dim_{\mathbb R}\operatorname{span}_{\mathbb R}
\{P_1,\ldots,P_m\},
\]

\[
s_A:=\dim_{\mathbb R}\ker\mathcal L_A=d^2-\rho_A.
\]

측정식이 독립일 때 \(\rho_A=m\)이고 \(s_A=d^2-m\)이다. 차원계산에서 \(m\)을 무조건 독립식의 개수로 쓰지 않고, 중복 또는 종속 가능성이 있으면 반드시 \(\rho_A\)를 계산한다.

### 8.3 ambiguity matrix와 rank-2 criterion

두 신호 \(x,y\)가 같은 측정을 만들면

\[
Q:=X_x-X_y=xx^\dagger-yy^\dagger
\]

에 대해

\[
Q\in\ker\mathcal L_A,
\qquad
Q\in\mathrm{Herm}(d),
\qquad
\operatorname{rank}Q\le2.
\]

반대로 \(\ker\mathcal L_A\)에 비영 Hermitian rank-\(\le2\) 행렬이 있으면 phase ambiguity가 존재한다.

- 부정부호 rank-2 행렬은 spectral decomposition으로 두 rank-one PSD 항의 차로 쓸 수 있다.
- PSD 또는 NSD kernel 행렬이 있으면 positivity 때문에 모든 \(a_j\)가 그 range에 직교하고, range의 비영 벡터가 \(0\)과 같은 측정을 만든다.

따라서

\[
\boxed{
A\text{가 phase retrievable}
\iff
\ker\mathcal L_A\cap\mathcal R_{\le2}^{\mathrm H}(d)=\{0\},
}
\]

\[
\mathcal R_{\le2}^{\mathrm H}(d)
:=\{Q\in\mathrm{Herm}(d):\operatorname{rank}Q\le2\}.
\]

필요하면 signature-aware cone을

\[
\mathcal S^{1,1}(d)
:=\{Q\in\mathrm{Herm}(d):n_+(Q)\le1,\ n_-(Q)\le1\}
\]

로 쓴다. 기본 전역 판정에는 더 단순한 rank-\(\le2\) criterion을 사용한다.

---

## 9. Hermitian 행렬의 실수 좌표

\[
\dim_{\mathbb R}\mathrm{Herm}(d)=d^2.
\]

Hermitian 행렬 \(Q\)의 원소는

\[
Q_{pp}=q_{pp}\in\mathbb R,
\qquad
Q_{pq}=u_{pq}+\mathrm i v_{pq},
\qquad
Q_{qp}=u_{pq}-\mathrm i v_{pq}
\quad(p<q)
\]

로 쓴다.

### 9.1 exact CAS용 좌표: \(\operatorname{hcoord}\)

정확계산에서는 제곱근을 피하기 위해

\[
\operatorname{hcoord}(Q)
:=
(q_{11},\ldots,q_{dd},
 u_{12},v_{12},u_{13},v_{13},\ldots,u_{d-1,d},v_{d-1,d})^\top
\in\mathbb R^{d^2}
\]

를 쓴다. \((p,q)\) 쌍은 \(p<q\)에 대해 lexicographic order로 나열하고, 각 쌍에서는 실수부, 허수부 순서로 둔다.

\[
Q=
\sum_{p=1}^d q_{pp}E_{pp}
+\sum_{p<q}
\left[
 u_{pq}(E_{pq}+E_{qp})
 +v_{pq}\,\mathrm i(E_{pq}-E_{qp})
\right].
\]

\(P\in\mathrm{Herm}(d)\)이면

\[
\operatorname{tr}(PQ)
=
\sum_{p=1}^d P_{pp}q_{pp}
+2\sum_{p<q}
\left[
\Re(P_{pq})u_{pq}+\Im(P_{pq})v_{pq}
\right].
\]

따라서 exact lifted matrix \(M_A^{\mathrm{ex}}\in\mathbb R^{m\times d^2}\)의 제\(j\)행은

\[
\bigl(
(P_j)_{11},\ldots,(P_j)_{dd},
2\Re(P_j)_{12},2\Im(P_j)_{12},\ldots
\bigr)
\]

로 만든다. \(a_j\in\mathbb Q(\mathrm i)^d\)이면 \(M_A^{\mathrm{ex}}\)는 \(\mathbb Q\) 위에서 정확히 계산할 수 있다.

### 9.2 수치 선형대수용 등거리 좌표: \(\operatorname{hvec}\)

수치 conditioning과 직교기저 계산에는 Frobenius 내적을 보존하는

\[
\operatorname{hvec}(Q)
:=
(q_{11},\ldots,q_{dd},
\sqrt2u_{12},\sqrt2v_{12},\ldots)^\top
\]

를 쓴다. 그러면

\[
\operatorname{hvec}(P)^\top\operatorname{hvec}(Q)
=\operatorname{tr}(PQ),
\]

\[
\|\operatorname{hvec}(Q)\|_2=\|Q\|_F.
\]

- `hcoord`: exact arithmetic, rational coefficients 우선.
- `hvec`: numerical linear algebra, Euclidean/Frobenius isometry 우선.

추상적인 basis-free 식이 최우선이고, 좌표가 필요할 때 두 좌표계의 역할을 명시한다. 한 계산에서 `hcoord`와 `hvec`를 암묵적으로 섞지 않는다.

### 9.3 kernel parameterization

\(B_1,\ldots,B_s\)를 \(\ker\mathcal L_A\)의 실수 Hermitian basis로 두고

\[
Q(t):=\sum_{\ell=1}^s t_\ell B_\ell,
\qquad
t\in\mathbb R^s.
\]

물리적 ambiguity를 찾을 때 \(t_\ell\)는 **실수**이다. \(t\in\mathbb C^s\)를 허용하면 \(Q(t)\)가 일반적으로 Hermitian이 아니며, 이는 kernel의 complexification을 탐색하는 별도 문제이다.

---

## 10. Realification, 미분, 국소 조건

### 10.1 벡터와 행렬의 realification

\[
\mathfrak r(x)
:=
\begin{bmatrix}
\Re x\\
\Im x
\end{bmatrix}
\in\mathbb R^{2d}.
\]

\(M\in\mathbb C^{p\times d}\)에 대해

\[
\mathfrak R(M)
:=
\begin{bmatrix}
\Re M&-\Im M\\
\Im M&\Re M
\end{bmatrix}
\in\mathbb R^{2p\times2d}.
\]

그러면

\[
\mathfrak r(Mx)=\mathfrak R(M)\mathfrak r(x).
\]

\(H\in\mathrm{Herm}(d)\)이면 \(\mathfrak R(H)\)는 실대칭이고

\[
x^\dagger Hx
=\mathfrak r(x)^\top\mathfrak R(H)\mathfrak r(x).
\]

### 10.2 Fréchet derivative

\[
\mathrm Df(x)[h]
\]

는 점 \(x\)에서 방향 \(h\)로의 Fréchet derivative이다. 실수 좌표 Jacobian은 \(J_f(x)\)로 쓴다.

위상복원 측정맵의 미분은

\[
[\mathrm D\Phi_A(x)[h]]_j
=2\Re\!\left(
\overline{a_j^\dagger x}\,a_j^\dagger h
\right).
\]

전역위상 방향 \(h=\mathrm i x\)에 대해서는

\[
\mathrm D\Phi_A(x)[\mathrm i x]=0.
\]

따라서 \(x\ne0\)에서 국소 injectivity modulo phase를 검사할 때에는

\[
(\mathrm i x)^{\perp_{\mathbb R}}
=\{h\in\mathbb C^d:
\langle\mathrm i x,h\rangle_{\mathbb R}=0\}
\]

에 Jacobian을 제한한다. 정규화하지 않은 quotient \(\mathbb C^d/\mathbb T\)의 비영점 근방 실차원은 \(2d-1\)이므로, 국소 immersion의 목표 rank는 \(2d-1\)이다.

> Jacobian full rank는 국소 조건이다. 이것만으로 전역 phase retrievability를 주장하지 않는다.

### 10.3 Wirtinger convention

\(z=u+\mathrm iv\)에 대해

\[
\frac{\partial}{\partial z}
:=\frac12\left(
\frac{\partial}{\partial u}
-\mathrm i\frac{\partial}{\partial v}
\right),
\qquad
\frac{\partial}{\partial\bar z}
:=\frac12\left(
\frac{\partial}{\partial u}
+\mathrm i\frac{\partial}{\partial v}
\right).
\]

실값함수 \(f:\mathbb C^d\to\mathbb R\)의 실수 gradient \(\nabla_{\mathbb R}f\)는

\[
\mathrm Df(x)[h]
=\Re\!\left[(\nabla_{\mathbb R}f(x))^\dagger h\right]
\]

로 정의한다. 이 convention에서는

\[
\nabla_{\mathbb R}f
=2\frac{\partial f}{\partial\bar x}.
\]

코드나 논문에서 “complex gradient”를 쓸 때에는 위 둘 중 무엇인지 반드시 명시한다.

---

## 11. Phase-invariant 거리와 복원 오차

### 11.1 최적 phase alignment

\[
\operatorname{dist}_{\mathbb T}(x,y)
:=\min_{\omega\in\mathbb T}\|x-\omega y\|_2.
\]

\(x^\dagger y\ne0\)이면 최적 phase는

\[
\omega_\star
=\frac{\overline{x^\dagger y}}{|x^\dagger y|}
=\frac{y^\dagger x}{|x^\dagger y|}.
\]

따라서 aligned estimate는 \(\omega_\star\hat x\)이다. \(x^\dagger y=0\)이면 최적 phase가 유일하지 않으므로 \(\omega=1\)을 선택하되 그 사실을 기록한다.

상대 오차는 \(x_\star\ne0\)일 때

\[
\operatorname{relerr}_{\mathbb T}(x_\star,\hat x)
:=
\frac{
\operatorname{dist}_{\mathbb T}(x_\star,\hat x)
}{\|x_\star\|_2}.
\]

### 11.2 lifted error

\(x_\star\ne0\)일 때

\[
\operatorname{relerr}_{\mathrm{lift}}
:=
\frac{
\|x_\star x_\star^\dagger-
\hat x\hat x^\dagger\|_F
}{
\|x_\star x_\star^\dagger\|_F
}.
\]

이 오차는 전역위상에 자동으로 불변이다.

### 11.3 projective angle

비영 벡터에 대해

\[
\angle_{\mathrm{FS}}(x,y)
:=\arccos\!\left(
\frac{|x^\dagger y|}{\|x\|_2\|y\|_2}
\right)
\in[0,\pi/2]
\]

를 Fubini–Study angle로 쓴다. amplitude 차이는 별도로 보고한다.

---

## 12. Rank-2 variety, 사영화, 차원

### 12.1 실수 Hermitian cone

\[
\mathcal R_{\le2}^{\mathrm H}(d)
=\{Q\in\mathrm{Herm}(d):\operatorname{rank}Q\le2\}
\]

는 실대수 cone이다. \(d\ge2\)에서 top stratum의 실차원은

\[
\dim_{\mathbb R}\mathcal R_{\le2}^{\mathrm H}(d)=4d-4.
\]

비영 실수 스케일을 quotient한 사영화는

\[
\mathbb P_{\mathbb R}
\bigl(\mathcal R_{\le2}^{\mathrm H}(d)\bigr)
\subset
\mathbb P_{\mathbb R}(\mathrm{Herm}(d))
\cong\mathbb{RP}^{d^2-1}
\]

이며

\[
\dim_{\mathbb R}
\mathbb P_{\mathbb R}
\bigl(\mathcal R_{\le2}^{\mathrm H}(d)\bigr)
=4d-5.
\]

신호의 phase orbit \([x]_{\mathbb T}\)와 kernel 좌표의 실사영점 \([t]\in\mathbb{RP}^{s-1}\)은 서로 다른 quotient이다.

### 12.2 kernel의 사영차원

\[
s=d^2-\rho_A,
\qquad
\mathbb P_{\mathbb R}(\ker\mathcal L_A)
\cong\mathbb{RP}^{s-1}.
\]

따라서

\[
\dim_{\mathbb R}
\mathbb P_{\mathbb R}(\ker\mathcal L_A)
=d^2-\rho_A-1.
\]

### 12.3 faithful complexification

복소 사영교차를 논할 때에는 실수공간을 먼저 복소화한다.

\[
\mathrm{Herm}(d)_{\mathbb C}
:=\mathrm{Herm}(d)\otimes_{\mathbb R}\mathbb C
\cong\mathbb C^{d\times d},
\]

\[
\mathcal D_{\le2}(d)
:=\{Z\in\mathbb C^{d\times d}:
\operatorname{rank}Z\le2\}.
\]

\[
\dim_{\mathbb C}\mathcal D_{\le2}(d)=4d-4,
\qquad
\dim_{\mathbb C}
\mathbb P_{\mathbb C}(\mathcal D_{\le2}(d))=4d-5.
\]

complexified kernel의 사영차원은 \(s-1=d^2-\rho_A-1\)이다. 따라서 expected **complex-projective** intersection dimension은

\[
(d^2-\rho_A-1)+(4d-5)-(d^2-1)
=4d-\rho_A-5.
\]

측정식이 독립하여 \(\rho_A=m\)이면

\[
\dim_{\mathrm{exp}}=4d-m-5.
\]

- \(m=4d-4\): expected complex dimension \(-1\); generic complex-projective intersection이 빈 범위.
- \(m=4d-5\): expected complex dimension \(0\); generic intersection이 유한한 경계 범위.

특히 \(\rho_A=4d-5\)이면 두 complex projective variety의 차원 합이 ambient dimension과 정확히 같다. projective dimension theorem에 의해 faithful complex intersection은 비어 있을 수 없고, generic한 경우 유한하다. 반면 그 **real locus는 비어 있을 수 있다**. 이 실수–복소 간극이 \(4d-5\)개의 명시적 측정을 가능하게 할 수 있는 핵심 구조다.

### 12.4 중요한 두 경우

측정식이 독립이라는 가정 아래:

| \((d,m)\) | \(\dim_{\mathbb R}\mathrm{Herm}(d)\) | \(s=d^2-m\) | kernel projective dim \(s-1\) | rank-2 projective dim \(4d-5\) | expected complex intersection dim |
|---:|---:|---:|---:|---:|---:|
| \((4,11)\) | 16 | 5 | 4 | 11 | 0 |
| \((6,19)\) | 36 | 17 | 16 | 19 | 0 |

따라서 \(d=4,m=11\)과 \(d=6,m=19\)에서는 다음 문장이 핵심이다.

> faithful complex determinantal intersection은 비영이며 generic한 경우 유한하다. phase retrieval에 필요한 것은 그 complex points 가운데 **실수 kernel 좌표를 갖는 Hermitian rank-\(\le2\) 점이 하나도 없음**을 보이는 것이다.

즉 faithful complex ideal \(I_{\det,\mathbb C}\)에 대해

\[
V_{\mathbb C}(I_{\det,\mathbb C})=\varnothing
\]

을 목표로 삼는 것은 잘못이다. 목표는 물리적 실수 시스템에 대해

\[
V_{\mathbb R}(I_{\mathrm{phys}})=\varnothing
\]

을 인증하는 것이다.

---

## 13. 대수기하 표기

### 13.1 ideal과 variety

\[
I=\langle f_1,\ldots,f_N\rangle
\]

는 다항식 ideal,

\[
V_K(I)
:=\{z\in K^n:f(z)=0\ \forall f\in I\}
\]

는 체 \(K\) 위의 affine zero set이다. \(K\)는 \(\mathbb R\), \(\mathbb C\), number field, 유한체 등으로 반드시 표시한다.

\[
\sqrt I
\]

는 radical,

\[
I:J^\infty
:=\{f:\exists n\ge0,\ fJ^n\subseteq I\}
\]

는 saturation,

\[
I\cap K[x_1,\ldots,x_r]
\]

는 elimination ideal이다.

### 13.2 차원

별도 아래첨자가 없는 algebraic dimension은 문맥에 지정된 algebraically closed base field 위의 Krull dimension이다. 실반대수적 집합의 차원은 \(\dim_{\mathbb R}\)로 명시한다.

“차원 \(n\)”이라는 표현만으로 실차원과 복소차원을 섞지 않는다.

### 13.3 generic과 almost every

- **generic:** 적절한 parameter space에서 proper Zariski-closed set의 여집합에서 성립.
- **almost every:** Lebesgue measure zero 집합을 제외하고 성립.
- **with probability one / almost surely:** 지정된 확률분포에서 확률 1로 성립.

세 표현은 관련될 수 있지만 동의어로 쓰지 않는다. base field와 parameter space를 명시한다.

### 13.4 실사영점과 sphere normalization

homogeneous system에서 \(t=0\)은 항상 해이므로, 물리적 ambiguity는

\[
[t]\in\mathbb{RP}^{s-1}
\]

로 다룬다.

실수 문제에서는

\[
\sum_{\ell=1}^s t_\ell^2=1
\]

을 기본 normalization으로 사용한다. 모든 비영 실수 \(t\)는 unit sphere로 rescale할 수 있으므로

\[
V_{\mathbb R}(I)\cap\mathbb{RP}^{s-1}=\varnothing
\]

은

\[
V_{\mathbb R}\!\left(
I+\left\langle
\sum_{\ell=1}^s t_\ell^2-1
\right\rangle
\right)=\varnothing
\]

과 동치이다.

이 sphere normalization은 **실수 projective problem용**이다. 복소 projective 계산에서는 isotropic vector 때문에 모든 projective chart를 대표하지 못하므로, homogeneous saturation 또는 완전한 projective chart cover를 사용한다.

---

## 14. Rank-\(\le2\) 다항식 시스템

\[
Q(t)=\sum_{\ell=1}^s t_\ell B_\ell
\]

에 대해 rank-\(\le2\)를 표현하는 시스템은 용도별로 구분한다.

### 14.1 faithful complex determinantal ideal

모든 \(3\times3\) minor를 0으로 둔다.

\[
\det Q(t)_{I,J}=0
\qquad
\forall I,J\subseteq[d],\ |I|=|J|=3.
\]

\(B_\ell\in\mathrm{Herm}(d)\cap\mathbb Q(\mathrm i)^{d\times d}\)이면 이 minor들은 \(\mathbb Q(\mathrm i)[t_1,\ldots,t_s]\)의 다항식이다. faithful complex ideal은

\[
I_{\det,\mathbb C}
:=\left\langle
\det Q(t)_{I,J}:
|I|=|J|=3
\right\rangle
\subset\mathbb Q(\mathrm i)[t_1,\ldots,t_s].
\]

여기서는 \(t\in\mathbb C^s\)를 허용하며, 이 시스템은 complexified kernel 안에서 rank-\(\le2\)와 정확히 동치이다. complex root count, degree, multiplicity, faithful projective intersection을 논할 때에는 이 ideal을 기준으로 한다.

### 14.2 실수 물리계수를 위한 coefficient split

\(f(t)\in\mathbb Q(\mathrm i)[t]\)를

\[
f(t)=f_{\mathrm R}(t)+\mathrm i f_{\mathrm I}(t),
\qquad
f_{\mathrm R},f_{\mathrm I}\in\mathbb Q[t]
\]

로 coefficient-wise 분해한다. \(t\in\mathbb R^s\)일 때에만

\[
f(t)=0
\iff
f_{\mathrm R}(t)=f_{\mathrm I}(t)=0.
\]

따라서 물리적 real system은 모든 minor의 \(f_{\mathrm R}\), \(f_{\mathrm I}\)를 함께 0으로 둔다.

> 중요한 주의: \(t\in\mathbb C^s\)까지 허용하면 \(f=0\)과 \(f_{\mathrm R}=f_{\mathrm I}=0\)은 동치가 아니다. coefficient-split system을 faithful complexification이라고 부르지 않는다.

coefficient split은 complex variety를 더 작게 만들 수 있다. 그러나 real locus에서는 정확히 동치이므로, split system의 complex infeasibility를 exact하게 증명하면 real ambiguity가 없다는 충분한 certificate가 된다.

### 14.3 principal-minor system — real Hermitian locus 전용

실수 \(t\)에 대해 \(Q(t)\)는 Hermitian이다. Hermitian 행렬의 rank는 비영 principal minor의 최대 차수와 같으므로

\[
\operatorname{rank}Q(t)\le2
\iff
\det Q(t)_{I,I}=0
\quad
\forall I\subseteq[d],\ |I|=3,4,\ldots,d.
\]

즉 **차수 3 이상의 모든 principal minor**를 0으로 둔다. \(3\times3\) principal minor만으로는 충분하지 않다. 반례는

\[
Q=
\begin{bmatrix}
0&1&0&0\\
1&0&0&0\\
0&0&0&1\\
0&0&1&0
\end{bmatrix},
\]

로, Hermitian rank 4이지만 모든 \(3\times3\) principal minor가 0이다.

이 principal-minor system은

> `real-equivalent on the Hermitian locus; not necessarily complex-equivalent`

로 표시한다.

### 14.4 characteristic-coefficient system — 가장 작은 real Hermitian 시스템

\(e_r(Q)\)를 \(Q\)의 고윳값에 대한 제\(r\) elementary symmetric polynomial, 동치로 characteristic polynomial의 해당 계수라고 하자. 실수 \(t\)에서는 \(Q(t)\)가 Hermitian이므로

\[
\operatorname{rank}Q(t)\le2
\iff
e_3(Q(t))=e_4(Q(t))=\cdots=e_d(Q(t))=0.
\]

이 시스템은 식의 수가 적지만, \(t\)를 복소화하면 \(Q(t)\)가 Hermitian이 아니고 non-diagonalizable nilpotent 같은 extraneous complex solutions가 생길 수 있다. real-equivalent system으로만 사용한다.

### 14.5 최종 물리적 시스템

기본 physical ambiguity problem은

\[
\begin{cases}
Q(t)=\sum_{\ell=1}^s t_\ell B_\ell,\\
\operatorname{rank}Q(t)\le2,\\
\sum_{\ell=1}^s t_\ell^2=1,\\
t\in\mathbb R^s.
\end{cases}
\]

이다. 사용할 rank system이 full minors, split minors, all higher principal minors, characteristic coefficients 중 무엇인지 명시한다. real locus에서의 동치가 보장되면 어느 시스템으로 실수해 부재를 인증해도 된다.

---

## 15. Two-line 구성 표기

\(m=4d-5\) 존재 증명(T1, T2③)에 쓰인 구성의 표기를 고정한다. 이 절은 표기와 검증 절차의 규약만 담는다. 유도와 정당화(강제 보조정리, 차트 완전성)는 `tools_from_external_sources/003_d6_m19_two_line_exact/PROOF.md`와 `verifier/twoline_general.py` 머리주석을 정본으로 인용한다.

### 15.1 측정 곡선과 다항식 사전

측정벡터는 곡선

\[
a(z):=(1,\ \bar z,\ \bar z^{\,2},\ \ldots,\ \bar z^{\,d-1})^\top\in\mathbb C^d
\]

에서 뽑는다. 신호 \(x\in\mathbb C^d\)에 다항식

\[
f_x(z):=\sum_{k=1}^d x_k\,z^{k-1}
\]

을 대응시키면 \(a(z)^\dagger x=f_x(z)\)이고, 관측은 \(|f_x(z)|^2\)이다. 신호 \(\leftrightarrow\) 차수 \(\le d-1\) 다항식의 이 대응을 기본 사전으로 쓴다.

### 15.2 #-연산 (계수 켤레)

\(f(z)=\sum_k c_kz^k\)에 대해

\[
f^{\#}(z):=\sum_k \bar c_k\,z^k,
\qquad
f^{\#}(z)=\overline{f(\bar z)}.
\]

**계수별 켤레**이며 계수 순서 뒤집기(reversal)가 아니다. 실수 \(r\)에서 \(|f(r)|^2=f(r)\,f^{\#}(r)\)이다.

### 15.3 점 배치와 파라미터

- **실선점:** 서로 다른 \(r_1,\ldots,r_{2d-1}\in\mathbb Q\). 기본값은 연속 정수 \(r=-(d-1),\ldots,d-1\).
- **회전 인자:** \(\zeta\in\mathbb Q(\mathrm i)\), \(|\zeta|=1\) — 단위원의 피타고라스 유리점. \(\varphi:=\arg\zeta\). \(\zeta^2\)는 곱셈군에서 무한 위수여야 한다. 유리수 \(\cos\varphi\notin\{0,\pm\tfrac12,\pm1\}\)이면 Niven의 정리로 \(\varphi/\pi\notin\mathbb Q\)가 되어 충분하다.
- **회전선점:** \(\zeta s_\ell\), 서로 다른 \(s_\ell\in\mathbb Q\setminus\{0\}\), \(\ell=1,\ldots,2d-4\).
- 합계 \(m=(2d-1)+(2d-4)=4d-5\).
- \(g(t):=\prod_{\ell=1}^{2d-4}(t-s_\ell)\), 계수는 오름차순으로 \(g_0,\ldots,g_{2d-4}\).
- \(\sin(k\varphi)\in\mathbb Q\)는 \(\zeta^k\)의 허수부로 exact하게 계산한다.

구성 하나는 튜플 \((\zeta;\,s_1,\ldots,s_{2d-4})\)로 보고한다. 실선점이 기본값과 다르면 함께 명시한다.

**기호 충돌 주의:** two-line 문맥의 \(s_\ell\)은 회전선 점이다. 같은 글에서 kernel 차원이 필요하면 반드시 \(s_A\)로 쓴다(§2).

### 15.4 Grassmann 축약과 표준 시스템

Plücker 좌표 \(p_{pq}\) (\(1\le p<q\le d\))와 선형형식

\[
d_n:=\sum_{\substack{p<q\\ p+q=n+2}}\sin\bigl((q-p)\varphi\bigr)\,p_{pq},
\qquad n=1,\ldots,2d-3.
\]

차트는 \(p_{12}=1\)로 고정한다(\(\Re\zeta\ne0\)일 때 \(p_{12}\ne0\)이 강제됨 — PROOF.md의 chart 보조정리; 일반 \(d\)·\((\mathrm{NR}_d)\)에서는 fiber의 **모든** 비자명점에서 \(p_{12}\ne0\) — §1.2 R1의 q-Wronski base-point 보조정리). 차트 매개화와 Plücker 성분은

\[
u=(1,0,\alpha_3,\ldots,\alpha_d)^\top,\qquad
v=(0,1,\beta_3,\ldots,\beta_d)^\top,
\]

\[
p_{1q}=\beta_q,\qquad
p_{2q}=-\alpha_q,\qquad
p_{pq}=\alpha_p\beta_q-\alpha_q\beta_p\quad(3\le p<q).
\]

코드 변수명은 \(\alpha_k\mapsto\) `ak`, \(\beta_k\mapsto\) `bk`.

**표준 시스템**은 수동 소거 없는 정방 시스템

\[
E_n:\quad g_0\,d_n-g_{n-1}\sin\varphi=0,
\qquad n=2,\ldots,2d-3
\]

— 방정식 \(2d-4\)개, 변수는 \(\alpha_3,\ldots,\alpha_d,\ \beta_3,\ldots,\beta_d\)의 \(2(d-2)\)개.

### 15.5 인증 절차와 차수

- **판정:** 표준 시스템을 msolve(유리수 exact, RUR + 실근 격리)로 풀어 0차원 여부와 실해 수 \(n_{\mathbb R}(d;\zeta,s)\)를 얻는다. 0차원이고 \(n_{\mathbb R}=0\)이면 해당 \((\zeta,s)\)의 프레임은 EXACT-CERTIFIED다. 실해 부재에서 프레임 명제 \(\mathrm{PR}(d)\)로의 수송은 §1.2 R1(일반 two-line 환원 정리)이 보장한다. sympy Gröbner(grevlex F5B → FGLM lex) + Fraction Sturm은 독립 교차확인 경로다.
- **차수:** eliminant의 기대 차수는 \(\deg\mathrm{Gr}(2,d)=C_{d-2}=\frac1{d-1}\binom{2d-4}{d-2}\) (Catalan 수 — 고전적 사실).
- **패리티:** 0차원이고 근이 모두 단순하면 비실근은 켤레쌍을 이루므로 \(n_{\mathbb R}\equiv C_{d-2}\pmod 2\)이다. 특히 \(C_{d-2}\)가 홀수이면 모든 유효 \((\zeta,s)\)에서 \(n_{\mathbb R}\ge1\)이다(L1).
- \(n_{\mathbb R}\)의 탐색 최솟값 같은 수치 관찰값은 이 문서에 등재하지 않는다(문서 범위). 보고서·로그에 적을 때에는 탐색 파라미터(\(\zeta\) 후보 집합, \(s\) 격자, 평가 수, seed)를 반드시 함께 적는다.

### 15.6 프레임 내보내기

인증된 \((\zeta,s)\)의 프레임은 §7.6의 열 스케일 자유로 분모를 소거해 가우스 정수 JSON(§22 형식)으로 저장한다. 관례: 실선 열은 정수 그대로, 회전선 열은 분모의 거듭제곱(예: \(\zeta=(-7+24\mathrm i)/25\)이면 \(\times\,25^{\,d-1}\))을 곱해 정수화한다.

### 15.7 결함-1 분할 구성 (defect-1 split)

회전선점 \(2d-4\)개를 두 직선에 \((2d-5)+1\)로 나눈 변형. 표기는 §15.3을 따르되:

- **제1회전선** \(\zeta_1\): 서로 다른 \(s\in S_1\subset\mathbb Q\setminus\{0\}\), \(|S_1|=2d-5\), \(\varphi_1:=\arg\zeta_1\).
- **제2회전선** \(\zeta_2\): 단일점 \(s^*\in\mathbb Q\setminus\{0\}\), \(\varphi_2:=\arg\zeta_2\), \(\zeta_1/\zeta_2\notin\mathbb R\).
- 두 \(\zeta_j\) 모두 §15.3의 비공명 조건(\(\zeta_j^2\) 무한 위수)을 만족한다.
- \(g(t):=\prod_{s\in S_1}(t-s)\), 계수 오름차순 \(g_0,\ldots,g_{2d-5}\). \(d_n^{(j)}\)는 §15.4의 \(d_n\)에서 \(\varphi\mapsto\varphi_j\)로 바꾼 것.

인증 대상 시스템(§1.2 R2)은 두 종류다.

- **full-flip 시스템** — 차트 \(p_{12}=1\), 보조변수 \(\tau\)(코드 변수 `tau`): 목표다항식의 미결정 1차 인자 \(1+\tau t\)의 계수. 방정식·변수 각 \(2d-3\)개:
  \[
  g_0\,d_n^{(1)}-\bigl(g_{n-1}+\tau g_{n-2}\bigr)\sin\varphi_1=0
  \quad(n=2,\ldots,2d-3),
  \qquad
  \sum_{n=1}^{2d-3} d_n^{(2)}\,(s^*)^n=0.
  \]
  1차 인자가 \(c_0+c_1t\), \([c_0:c_1]\) 사영좌표일 때 \(\tau=c_1/c_0\)이며, \(c_0=0\) 경계층은 차트 \(p_{13}=1\)이 덮는다(두 차트로 완전 피복 — R2).
- **partial 층** — \(S_1\)에서 한 점을 지운 \((d-1)\)차원 표준 삭제 fiber \(2d-5\)개 각각에 위 평가식(마지막 식)을 추가한 시스템. 복소 공집합 인증이면 충분하다.

### 15.8 공명 사다리 (resonance ladder)

\[
\zeta_N=\frac{-(2N+1)+2N(N+1)\,\mathrm i}{2N^2+2N+1},
\qquad N\ge1
\]

— \(\lvert\zeta_N\rvert=1\), \(\Re\zeta_N\to0^-\)인 피타고라스 수열(공명점 \(\zeta=\mathrm i\)로의 유리 접근). \(2\Re\zeta_N\notin\mathbb Z\)이므로 비원근이고 §15.3의 조건을 만족한다. 짝수 \(d\)에서 이 수열을 \(N\) 오름차순으로 걷는 인증 탐색은 종료가 보장된다(§1.2 T6). 초기 항: \(\zeta_3=\tfrac{-7+24\mathrm i}{25}\), \(\zeta_6=\tfrac{-13+84\mathrm i}{85}\).

---

## 16. Exact arithmetic와 증명서

### 16.1 exact frame 데이터

증명용 프레임은 가능하면

\[
a_j\in\mathbb Z[\mathrm i]^d
\quad\text{또는}\quad
\mathbb Q(\mathrm i)^d
\]

로 저장한다. 각 열의 공통분모를 제거해 Gaussian integer vector로 만들어도 injectivity는 변하지 않는다.

exact 파일에는 decimal literal을 넣지 않는다. `0.1` 대신 `1/10`을 사용한다.

### 16.2 exact kernel pipeline

1. \(A\)로부터 \(P_j=a_ja_j^\dagger\)를 exact arithmetic으로 만든다.
2. `hcoord` convention으로 \(M_A^{\mathrm{ex}}\in\mathbb Q^{m\times d^2}\)를 만든다.
3. \(\rho_A=\operatorname{rank}_{\mathbb Q}M_A^{\mathrm{ex}}\)를 계산한다.
4. \(s=d^2-\rho_A\)와 \(\ker M_A^{\mathrm{ex}}\)의 rational basis를 구한다.
5. 이를 Hermitian basis \(B_1,\ldots,B_s\)로 되돌린다.
6. 각 \(B_\ell\)에 대해 \(\mathcal L_A(B_\ell)=0\)을 exact하게 재검증한다.

수치 SVD로 구한 kernel basis를 exact proof에 직접 사용하지 않는다.

### 16.3 인정되는 exact certificate

다음 중 하나 이상을 exact certificate로 인정한다.

1. **Exact Gröbner contradiction for a real-equivalent auxiliary system.**  
   coefficient-split equations 또는 다른 real-equivalent equations와 sphere normalization으로 만든 \(J\subset\mathbb Q[t]\)에 대해 Gröbner basis가 \(1\)을 포함하거나, exact 항등식 \(1=\sum h_if_i\)를 제시한다. 이때 \(J\)가 faithful complex ideal이 아니라 **real-equivalent auxiliary ideal**일 수 있음을 명시한다.
2. **Rational univariate representation + exact real-root isolation.**  
   zero-dimensional complex solutions를 완전히 표현하고 Sturm sequence 또는 인증된 interval isolation으로 real solution이 없음을 보인다.
3. **Elimination polynomial + exact back-substitution.**  
   제거다항식의 모든 실근을 정확히 분리하고 각 경우 나머지 식이 모순임을 보인다.
4. **Exact Positivstellensatz / sum-of-squares identity.**  
   적절한 다항식 \(h_i\)와 SOS \(\sigma\)에 대해
   \[
   -1=\sigma+\sum_i h_if_i
   \]
   형태의 exact 항등식을 제시한다.
5. **Exhaustive projective chart proof.**  
   모든 chart를 빠짐없이 덮고 각 chart에서 exact contradiction 또는 인증된 real-root exclusion을 준다.
6. **Certified homotopy/interval method.**  
   모든 complex root의 완전성과 각 root cluster의 실수성 부재가 rigorous interval bound로 인증되어야 한다.

### 16.4 faithful complex ideal과 auxiliary ideal을 구분한다

\(\rho_A=4d-5\)이면 faithful projective determinantal intersection은 비어 있을 수 없다. 따라서

- faithful homogeneous ideal의 projective variety가 empty라고 주장하면 계산 설정을 재검토한다.
- coefficient split, sphere normalization, characteristic coefficients 등으로 만든 auxiliary ideal은 faithful complexification과 다른 complex variety를 가질 수 있다.
- auxiliary ideal의 complex variety가 empty라는 exact 증명은 real ambiguity 부재의 유효한 충분조건이다. 단, real locus에서 원래 문제와 동치임을 먼저 적는다.

### 16.5 단독으로 증명이 되지 않는 것

다음은 탐색 증거로는 유용하지만 단독으로 정리가 되지 않는다.

- double precision residual이 작음.
- 많은 random initialization에서 ambiguity를 못 찾음.
- numerical Gröbner basis 또는 approximate roots만 계산함.
- 유한체 한 개에서 원하는 차원이나 root count가 나옴.
- 높은 precision에서 candidate root의 허수부가 작지 않아 보임.
- symbolic software가 오류 없이 종료됨.

유한체 계산은 characteristic-zero 구조를 추정하는 데 쓸 수 있지만, rational reconstruction과 exact verification 또는 별도의 lifting 논증이 없으면 최종 증명이 아니다.

---

## 17. 수치 탐색과 진단량

### 17.1 residual

Hermitian candidate \(Q\ne0\)에 대해 kernel residual은

\[
r_{\mathrm{ker}}(Q)
:=
\frac{\|\mathcal L_A(Q)\|_2}
{\|\mathcal L_A\|_2\,\|Q\|_F},
\]

rank-2 residual은

\[
r_{\le2}(Q)
:=
\frac{
\left(\sum_{r=3}^d\sigma_r(Q)^2\right)^{1/2}
}{\|Q\|_F},
\]

Hermitian residual은

\[
r_{\mathrm H}(Q)
:=
\frac{\|Q-Q^\dagger\|_F}{\|Q\|_F}.
\]

세 값을 함께 보고한다. \(\|\mathcal L_A\|_2\)는 `hvec` 좌표로 만든 lifted matrix의 spectral norm이다.

### 17.2 phase-retrieval margin

\(\ker\mathcal L_A\ne\{0\}\)일 때

\[
\mu_2(A)
:=
\min_{\substack{Q\in\ker\mathcal L_A\\\|Q\|_F=1}}
\left(\sum_{r=3}^d\sigma_r(Q)^2\right)^{1/2}.
\]

compactness 때문에

\[
\mu_2(A)>0
\iff
A\text{ is phase retrievable}.
\]

그러나 비볼록 수치최적화가 양의 값을 반환했다는 사실만으로 \(\mu_2(A)>0\)가 인증되지는 않는다. 이 값은 candidate frame의 수치적 여유와 exact proof 난이도를 비교하는 heuristic score로 사용한다.

### 17.3 unit-sphere kernel parameterization

수치 탐색에서는 `hvec`-orthonormal kernel basis \(B_1,\ldots,B_s\)를 사용하고

\[
Q(t)=\sum_{\ell=1}^s t_\ell B_\ell,
\qquad
\|t\|_2=1
\]

로 둔다. 그러면 자동으로 \(\|Q(t)\|_F=1\)이다.

exact rational basis와 numerical orthonormal basis는 서로 다른 파일 또는 변수명으로 관리한다.

### 17.4 numerical rank와 tolerance

“rank = \(r\)”라고 수치적으로 보고할 때에는 반드시 tolerance를 함께 기록한다. 기본 scale-aware threshold는

\[
\tau
=\max(p,q)\,\varepsilon_{\mathrm{mach}}\,\sigma_1(M)
\]

를 출발점으로 삼되, 문제 scaling과 precision에 맞게 조정하고 실제 사용값을 출력한다.

부동소수점 등식은

\[
\|R\|
\le
\mathrm{atol}+
\mathrm{rtol}\times\mathrm{scale}
\]

형태로 판정한다. 고정된 `1e-10` 하나만으로 모든 rank와 residual을 판정하지 않는다.

### 17.5 수치결과의 지위

- `NUMERICAL`: 표준 double precision 탐색.
- `HIGH-PRECISION`: arbitrary precision refinement가 있으나 exact certificate는 없음.
- `CERTIFIED-NUMERICAL`: interval arithmetic 등으로 rigorous bound가 있음.
- `EXACT-CERTIFIED`: rational/number-field 항등식 또는 exact root certificate가 있음.

---

## 18. 확률 convention

### 18.1 복소 Gaussian

\[
z\sim\mathcal{CN}(0,I_d)
\]

는 proper circular complex Gaussian을 뜻하며

\[
\Re z,\Im z
\overset{\mathrm{ind}}\sim
\mathcal N\!\left(0,\frac12I_d\right),
\qquad
\mathbb E[zz^\dagger]=I_d.
\]

uniform random unit vector가 필요하면

\[
a=\frac{z}{\|z\|_2},
\qquad
z\sim\mathcal{CN}(0,I_d)
\]

로 만든다.

### 18.2 확률 표기

\[
\mathbb P(E),
\qquad
\mathbb E[X],
\qquad
\operatorname{Var}(X),
\qquad
X\overset{\mathrm d}=Y.
\]

“random frame”이라고만 쓰지 않고 분포, normalization, seed 사용 여부를 명시한다.

---

## 19. Fourier와 물리 단위 convention

구조화된 Fourier 측정을 사용할 때에만 이 절을 적용한다.

### 19.1 연속 Fourier transform

위치벡터 \(r\in\mathbb R^n\), wavevector \(k\in\mathbb R^n\)에 대해

\[
\widehat f(k)
:=\int_{\mathbb R^n}f(r)e^{-\mathrm i k\cdot r}\,dr,
\]

\[
f(r)
=\frac1{(2\pi)^n}
\int_{\mathbb R^n}\widehat f(k)e^{\mathrm i k\cdot r}\,dk.
\]

cycles-per-length 주파수 \(\nu\)를 사용할 때에는

\[
\widehat f(\nu)
:=\int f(r)e^{-2\pi\mathrm i\nu\cdot r}\,dr
\]

처럼 \(2\pi\)를 명시한다. \(k\)와 \(\nu\)를 같은 유도에서 섞지 않는다.

### 19.2 unitary DFT

\[
(F_N)_{pq}
:=\frac1{\sqrt N}
\exp\!\left[-\frac{2\pi\mathrm i}{N}(p-1)(q-1)\right],
\qquad
F_N^\dagger F_N=I_N.
\]

수학식의 DFT는 unitary normalization을 기본으로 한다. NumPy의 `fft`/`ifft` normalization과 shift convention은 다르므로 프로젝트 코드에서는 `fft_c`, `ifft_c` 같은 wrapper에 normalization과 centering을 캡슐화한다.

### 19.3 물리 단위

- 내부 계산은 SI 단위를 기본으로 한다.
- 길이와 파장은 m.
- spatial angular frequency와 wavenumber는 rad/m.
- 각도는 radian이 기본이며 degree는 \({}^\circ\)를 붙인다.
- \(k_0:=2\pi/\lambda\).
- phase는 dimensionless.

추상 유한차원 phase retrieval에서 \(x,a_j,b_j\)의 물리 단위는 자동으로 가정하지 않는다.

---

## 20. 코드 convention

### 20.1 NumPy shape

수학적으로 벡터는 열벡터지만 NumPy의 1차원 배열은 shape `(d,)`를 사용해도 된다. 의미상 열벡터임을 유지한다.

- `x.shape == (d,)`
- `A.shape == (d, m)`
- 수학의 \(a_j\)는 코드의 `A[:, j-1]`
- `A.conj().T @ x`가 amplitude vector

`A.T`는 adjoint가 아니다. 복소행렬에는 반드시 `A.conj().T`를 쓴다.

### 20.2 기준 구현

```python
from __future__ import annotations

import numpy as np
from numpy.typing import NDArray

ComplexArray = NDArray[np.complex128]
RealArray = NDArray[np.float64]


def intensities(A: ComplexArray, x: ComplexArray) -> RealArray:
    """A.shape == (d, m); the columns of A are measurement vectors."""
    if A.ndim != 2 or x.ndim != 1 or A.shape[0] != x.shape[0]:
        raise ValueError("Expected A.shape == (d, m) and x.shape == (d,).")
    return np.abs(A.conj().T @ x) ** 2


def lift(x: ComplexArray) -> ComplexArray:
    """Return X_x = x x^dagger."""
    if x.ndim != 1:
        raise ValueError("Expected a one-dimensional vector.")
    return np.outer(x, x.conj())


def lifted_measurements(
    A: ComplexArray,
    Q: ComplexArray,
    *,
    atol: float = 1e-13,
    rtol: float = 1e-12,
) -> RealArray:
    """Return (a_j^dagger Q a_j)_j after scale-aware checks."""
    if A.ndim != 2 or Q.ndim != 2:
        raise ValueError("A and Q must be matrices.")
    d, _ = A.shape
    if Q.shape != (d, d):
        raise ValueError("Q must have shape (d, d).")

    q_scale = max(1.0, float(np.linalg.norm(Q, ord="fro")))
    hermitian_error = float(np.linalg.norm(Q - Q.conj().T, ord="fro"))
    if hermitian_error > atol + rtol * q_scale:
        raise ValueError("Q is not Hermitian within the declared tolerance.")

    values = np.sum(A.conj() * (Q @ A), axis=0)
    value_scale = max(1.0, float(np.max(np.abs(values))))
    if np.max(np.abs(values.imag)) > atol + rtol * value_scale:
        raise ValueError("Lifted measurements have a non-negligible imaginary part.")
    return values.real


def phase_align(x_ref: ComplexArray, x_hat: ComplexArray) -> ComplexArray:
    """Return the phase-aligned copy of x_hat closest to x_ref."""
    if x_ref.shape != x_hat.shape or x_ref.ndim != 1:
        raise ValueError("x_ref and x_hat must have the same vector shape.")
    c = np.vdot(x_ref, x_hat)  # x_ref^dagger x_hat
    if c == 0:
        return x_hat.copy()  # The optimal phase is not unique.
    omega = np.conj(c) / abs(c)
    return omega * x_hat
```

`np.vdot(x, y)`는 첫 번째 인자를 conjugate하여 \(x^\dagger y\)를 계산한다. `np.dot(x, y)`는 이 역할을 하지 않는다.

### 20.3 dtype와 precision

- 일반 numerical search: `complex128`, `float64`가 최소 기본값.
- 민감한 root refinement: arbitrary precision 사용.
- `complex64`는 속도 비교 실험 외에는 사용하지 않는다.
- exact proof는 rational/number-field arithmetic을 지원하는 CAS를 사용한다.

### 20.4 Hermitian symmetrization

수치 roundoff 보정이 필요하면

\[
Q\leftarrow\frac12(Q+Q^\dagger)
\]

를 사용한다. 다만 큰 non-Hermitian error를 이 연산으로 숨기지 않는다. symmetrization 전 residual을 먼저 기록한다.

### 20.5 재현성 메타데이터

모든 candidate frame과 검증 결과에는 최소한 다음을 기록한다.

- \(d,m\), base field.
- exact frame 원본 또는 canonical hash.
- 열벡터 convention과 array shape.
- \(\rho_A\), \(s_A\).
- random seed와 RNG 종류.
- dtype 또는 arbitrary precision digits.
- tolerance.
- 소프트웨어와 버전.
- Git commit hash.
- `NUMERICAL`, `HIGH-PRECISION`, `CERTIFIED-NUMERICAL`, `EXACT-CERTIFIED` 중 상태.

seed 고정은 재현성 수단이지 수학적 증명이 아니다.

---

## 21. 문장과 증명 상태 convention

### 21.1 용어의 강도

- **Definition:** 용어 정의.
- **Lemma:** 뒤의 명제를 위한 보조정리.
- **Proposition:** 독립적으로 의미 있는 중간 결과.
- **Theorem:** 프로젝트의 주요 증명 결과.
- **Corollary:** 앞의 증명에서 직접 따라오는 결과.
- **Conjecture:** 아직 증명되지 않은 명제.
- **Numerical observation:** 유한 precision 계산에서 관찰된 현상.
- **Candidate:** exact certificate가 아직 없는 명시적 프레임 또는 구조.
- **Certificate:** 독립적으로 재실행하거나 항등식으로 검증할 수 있는 exact 증명 데이터.

“증명했다”, “보였다”, “유일하다”는 exact 논증이 끝난 경우에만 쓴다. 그 전에는 “수치적으로 관찰했다”, “반례를 찾지 못했다”, “candidate이다”, “강하게 시사한다”로 쓴다.

### 21.2 등호와 근사기호

- \(:=\): 정의.
- \(=\): exact equality.
- \(\equiv\): 항등식 또는 명시된 동치관계.
- \(\approx\): numerical approximation.
- \(\propto\): 비영 scalar까지 비례.
- \(\cong\): 구조를 보존하는 isomorphism.
- \(\sim_{\mathbb T}\): 전역위상 동치.
- \(X\sim\mathcal D\): 확률분포.

같은 문단에서 \(\sim\)를 phase equivalence와 distribution 양쪽 의미로 쓰지 않는다.

### 21.3 big-O

\[
f(t)=O(g(t)),
\qquad
f(t)=o(g(t))
\]

에서 극한변수와 극한점을 문맥 또는 아래첨자로 명시한다. 숨은 상수가 \(d,m\)에 의존하면 그 의존성을 적는다. \(\widetilde O\)는 logarithmic factor를 숨길 때만 쓴다.

### 21.4 외부 문헌 표기 변환

외부 논문의 측정 행렬이 \(m\times d\)이고 행이 측정벡터라면, 프로젝트 행렬은 그 adjoint 또는 transpose 관계를 명시하여 \(d\times m\) 열 convention으로 바꾼다.

| 외부 문헌 | 프로젝트 |
|---|---|
| row vector \(\phi_j^*\) | column vector \(a_j\) |
| \(|\Phi x|^2\) | \(|A^\dagger x|^{\odot2}\) |
| \(A(X)\) | \(\mathcal L_A(X)\) |
| \(x^*\) as adjoint | \(x^\dagger\) |

표기 변환 뒤에는 프로젝트 convention만 사용한다.

---

## 22. 프로젝트 파일 구조 (현행)

```text
phase-retrieval-d6/
├── CONVENTION.md                 # 이 문서
├── README.md · AGENTS.md · WORKFLOW.yaml · GRAPH_ARCHITECTURE.md
├── frontier.md                   # 연구 전선 — 가설·관찰·미해결 문제는 여기
├── frames/                       # exact 프레임 JSON (아래 형식)
├── verifier/                     # exact 검증기: Route G·Route C 러너, two-line 빌더(§15),
│                                 #   Vinzant 재현, Macaulay2 스크립트
├── miner/                        # 수치 탐색층(진화 채굴기·백신·현황판) — §17 진단량의 구현
├── logs/                         # 시간순 작업 로그 — 관찰·실험 기록의 정본
├── theory/                       # 우리가 서술한 정리 완전 증명 문서 + 검산 스크립트 (등재부가 인용)
├── ideas/                        # 접근 제안과 사후분석
├── exports/                      # 외부 전달용 자체완결 번들
└── tools_from_external_sources/  # 외부 반입물 — 원문 보존, 독립 검증 후 사용
```

exact frame JSON은 복소수를 decimal로 저장하지 않고, 실수부와 허수부의 정수 또는 유리수 쌍으로 저장한다. 아래는 구조만 보여 주는 작은 \((d,m)=(2,2)\) 예시다.

```json
{
  "d": 2,
  "m": 2,
  "orientation": "columns",
  "field": "Gaussian integers",
  "A_re": [[0, 1], [2, -1]],
  "A_im": [[1, 0], [0, 3]]
}
```

실제 배열 shape가 \((d,m)\)인지 validator가 검사한다. 유리수는 decimal 대신 numerator/denominator 형식으로 저장한다.

---

## 23. 최소 체크리스트

### 수학 노트

- [ ] 기본체가 \(\mathbb C\)인지 \(\mathbb R\)인지 썼는가?
- [ ] \(d,m\)을 첫 페이지에 썼는가?
- [ ] 측정벡터가 열이고 \(A\in\mathbb C^{d\times m}\)인지 확인했는가?
- [ ] “유일성”이 전역위상까지임을 명시했는가?
- [ ] all-signal, generic-signal, local 중 어느 것인지 구분했는가?
- [ ] affine/projective, real/complex를 구분했는가?
- [ ] 차원에 \(\dim_{\mathbb R}\) 또는 \(\dim_{\mathbb C}\)를 붙였는가?
- [ ] \(m=4d-5\)에서 faithful complex root와 real ambiguity를 혼동하지 않았는가?

### 수치 코드

- [ ] `A.shape == (d, m)`인가?
- [ ] adjoint를 `A.conj().T`로 계산했는가?
- [ ] `np.vdot`과 `np.dot`을 구분했는가?
- [ ] numerical rank tolerance를 출력했는가?
- [ ] kernel, rank-2, Hermitian residual을 모두 출력했는가?
- [ ] seed, dtype, software version을 저장했는가?
- [ ] numerical result를 exact proof라고 부르지 않았는가?

### exact certificate

- [ ] frame 입력이 rational/Gaussian-rational exact data인가?
- [ ] \(\rho_A\), \(s_A\), exact kernel basis를 검증했는가?
- [ ] kernel coefficients \(t\)를 real variables로 해석했는가?
- [ ] 사용한 rank-2 다항식 시스템의 종류를 표시했는가?
- [ ] faithful complex ideal과 real-equivalent auxiliary ideal을 구분했는가?
- [ ] projective nonzero 조건을 sphere, saturation 또는 완전한 chart cover로 처리했는가?
- [ ] real solution 부재를 exact하게 인증했는가?
- [ ] 생성된 certificate를 독립 verifier가 다시 확인할 수 있는가?

---

## 24. 변경 규칙

1. 이 파일과 다른 표기가 필요하면 문서 또는 스크립트 첫머리에 **Local deviation** 블록을 둔다.
2. deviation은 해당 파일 안에서만 유효하며 다른 파일로 암묵적으로 전파되지 않는다.
3. 핵심 표기 \(A\in\mathbb C^{d\times m}\), column \(a_j\), \(x^\dagger\), \(\Phi_A\), \(\mathcal L_A\), \(Q(t)\)는 가능한 한 변경하지 않는다.
4. 프로젝트 전체 convention을 바꾸려면 이 파일의 버전을 올리고 영향을 받는 코드와 증명서를 함께 migration한다.
5. exact certificate는 사용한 convention 버전을 metadata에 고정한다.
6. §1.2 등재부에는 exact certificate와 독립 재검증 경로가 있는 명제만 추가한다. 추측이나 수치 관찰의 등재 요청은 거절이 기본값이다.

---

## 25. 최종 압축본

이 프로젝트에서 가장 자주 쓰일 식은 다음 네 줄이다.

\[
A=[a_1\ \cdots\ a_m]\in\mathbb C^{d\times m},
\qquad
\Phi_A(x)=\bigl(|a_j^\dagger x|^2\bigr)_{j=1}^m,
\]

\[
\mathcal L_A(Q)
=\bigl(a_j^\dagger Qa_j\bigr)_{j=1}^m,
\qquad
\Phi_A(x)=\mathcal L_A(xx^\dagger),
\]

\[
A\text{ phase retrievable}
\iff
\ker\mathcal L_A\cap
\{Q\in\mathrm{Herm}(d):\operatorname{rank}Q\le2\}
=\{0\},
\]

\[
Q(t)=\sum_{\ell=1}^s t_\ell B_\ell,
\quad
t\in\mathbb R^s,
\quad
\|t\|_2=1,
\quad
\text{and no such }Q(t)\text{ may have rank}\le2.
\]

two-line 표기(§15)에서 가장 자주 쓰일 것은 표준 시스템 한 줄이다.

\[
E_n:\ g_0\,d_n-g_{n-1}\sin\varphi=0,\quad n=2,\ldots,2d-3,
\qquad
d_n=\sum_{\substack{p<q\\p+q=n+2}}\sin\bigl((q-p)\varphi\bigr)\,p_{pq}.
\]

\(m=4d-5\)에서 \(\rho_A=4d-5\)이면 faithful complex projective determinantal intersection은 비어 있을 수 없으며 generic한 경우 유한하다. 증명 과제는 그 complex roots를 없애는 것이 아니라, 그중 물리적으로 의미 있는 **실수 Hermitian ambiguity가 하나도 없음을 exact하게 인증하는 것**이다. \((6,19)\)에서 이 과제는 T1로 완수되었고(§1.2), 같은 틀이 표준 명제 \(\mathrm{PR}(d)\) 일반에 그대로 적용된다.


## 렌더링 관련 (기술 사항)

- 수식은 LaTeX로 쓴다. 인라인은 `$...$`, 별행은 `$$...$$`.
- 빌드 시 `tools/journal-render`가 벤더링된 KaTeX로 **MathML**로 변환한다. 완성된 저널 페이지는 스크립트·폰트·네트워크 없이 열린다.
- **KaTeX가 해석하지 못하는 매크로를 쓰면 빌드가 실패한다.** 조용히 잘못 렌더되는 것보다 낫다는 판단이다(GRAPH_ARCHITECTURE.md의 저널 규약). 새 매크로가 필요하면 이 문서에 먼저 등록한다.
