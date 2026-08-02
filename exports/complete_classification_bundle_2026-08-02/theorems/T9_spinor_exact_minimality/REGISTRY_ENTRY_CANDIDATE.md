# 등재 후보 — general rank-one spinor obstruction

| ID 후보 | 명제 | 날짜 | 증명·재검증 |
|---|---|---|---|
| L4 또는 T9 | **Rank-one half-spinor obstruction.** 짝수 `d>=4`에서 `(d,4d-6)` phase-retrievable rank-one 프레임이 존재한다고 가정하면, 임의의 비영 측정좌표의 hyperplane `H cong CP^{d-2}` 위에 spin bundle `eta` (real rank `2d-6`)가 생기며 `e(eta)=0`이고 실제 half-spinor class는 `Theta_d(mu)=2^{d-4}(1+mu)^{d/2}(1+mu/2)^{-d}`이다. `d-2=2^s`이면 top `mu^{d-2}` coefficient가 half-integral이므로 모순. 따라서 `m_C(2^s+2)>=4d-5`; T8과 결합하여 `m_C(2^s+2)=4d-5`. **스코프:** 임의 measurement-vector frame; genericity·two-line 가정 없음. 단, rank-one이 hyperplane-criticality에 본질적이며 arbitrary higher-rank PSD observables에는 미적용. | 2026-08-02 | 완결 증명 `GENERAL_RANK_ONE_SPINOR_OBSTRUCTION.md`; 기하 독립 감사 `PROOF_AUDIT.md` (Gysin 및 homological self-intersection 2경로); exact K-class 3경로 `verify_spinor_obstruction_exact.py` (`d<=128`, PASS); 별도 Legendre/Kummer 감사 `audit_top_coefficient_2adic.py` (`s<=64` symbolic, `s<=12` exact, PASS). |

## 의존성

- 입력: 표준 rank-two kernel criterion, Euler sequence, Gysin self-intersection formula,
  spinor multiplicativity, `K^0(CP^n)=Z[mu]/(mu^{n+1})`.
- 최소값 equality의 upper bound에만 프로젝트 T8을 사용한다.
- lower-bound starting point `4d-6`은 Wang–Xu bound
  `4d-2-2 alpha(d-1)`에서 `alpha(2^s+1)=2`를 대입한다.

## 권장 등재 문구의 주의점

- “일반 프레임” 대신 “임의 rank-one measurement-vector frame”이라고 쓴다.
- 일반 POVM 또는 higher-rank PSD observable까지 확장되었다고 쓰지 않는다.
- exact 스크립트가 검증하는 것은 K-theory 계수 산술과 rank 장부이다.
  Gysin/spin 기하는 문서의 두 독립 proof route가 담당한다.
