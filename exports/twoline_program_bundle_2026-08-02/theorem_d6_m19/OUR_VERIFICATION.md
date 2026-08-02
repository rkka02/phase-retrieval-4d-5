# (6,19) 정리 — 독립 검증 기록 (T1)

원 증명은 외부 003 제출물(PROOF.md, verify_exact.py, certificate.json,
frame_gaussian_integer.json — 이 폴더에 원문 보존). 우리는 2026-08-02에 서로
독립인 4개 경로로 검증했다. 정본 로그:
`../provenance/logs/2026-08-02_0600_claude-code_003-d6-증명-4중-독립검증.md`

## 구성 (파라미터)

측정곡선 \(a(z)=(1,\bar z,\ldots,\bar z^{5})^\top\), 실선점 \(r=-5..5\) (11점),
회전선점 \(\zeta s\): \(\zeta=(-7+24\mathrm i)/25\), \(s=(-5,-4,-3,-2,-1,1,3,4)\) (8점).
합계 19 = 4·6−5. 표준 시스템(§15)은 8변수·8방정식 정방.

## 4중 검증

| # | 경로 | 도구·알고리즘 | 결과 |
|---|---|---|---|
| ① | `verify_exact.py` 재실행 — 방정식을 (ζ,s)에서 **재유도**하고 Gröbner(grevlex F5B→lex), 14차 eliminant, Fraction Sturm | sympy (msolve와 무관) | eliminant 차수 14·squarefree, 실근 0, rank_R L_A = 19 |
| ② | 프레임 exact 재구성 | 자체 코드 | 가우스 정수 프레임과 성분 일치 |
| ③ | 표준 시스템 msolve 독립 재풀이 | msolve RUR+실근격리 (Gröbner 엔진·구현 상이) | 0차원, 실해 0 |
| ④ | 002 완전 fiber 수송 — 1764개 복소해 전부 추적 후 Hermitian 근 분류 | parameter homotopy (수치, 그러나 전 경로) | 실해 0, 경로 손실 0 |

이 번들 안에서 ①은 `python3 verify_exact.py` (재실행 기록
`our_rerun_2026-08-02.txt`), ③은 `standard_system_d6.ms` + msolve 또는
`code/selftest.py` [1]로 재현된다. ④의 도구(002 재현 패키지)는 이 번들에 없다 —
수치 교차확인이 필요하면 요청 시 함께 제공 가능하다(결과 수치는 위와 로그에 기록).

## 검증 중 발견 — 다음 사람이 알아야 할 것

- **이 프레임은 우리 수치 장비의 사각에 있다**: z_tight +14.9σ (구조 극단),
  σ_min ≈ 4.7e-5 (악조건). 채굴 관문·Goodhart 경보·퇴화 문턱이 전부 이 프레임을
  기각했을 것이다 — "경보=사전확률, 판정 아님"의 세 번째 반례.
- **PIERCE_TAIL 1e-8 가짜 양성**: 앙상블 수치 공격이 이 증명 프레임을 돌파율
  0.167로 "뚫린다"고 오판했다. 악조건에서 수치 문턱은 σ_min 보정 없이는 신뢰 불가
  (open_problems P6).
- certificate.json의 2차식 변수명은 축약형(`a5,b4,…`)이다 — variables 목록의
  긴 이름과 대응시켜 읽을 것.
