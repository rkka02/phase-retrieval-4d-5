# 4d−5 완전 분류 번들 — PR(d) ⟺ d−1 ≠ 2^k

> **공개판 주(note, public copy):** 이 공개 사본에서는 과정 기록 파일
> `logs_of_the_day/`와 `frontier_snapshot.md`가 제거되었다. 두 항목의
> SHA-256은 `provenance/MANIFEST.json`에 그대로 남아 있으며(무엇이
> 있었는지의 증거), 원본 전체는 저자가 보존하고 요청 시 제공한다.
> 수학적 검증에 필요한 모든 것 — 등재부 스냅샷·정리 원문·인증서·
> 프레임·selftest — 은 전부 이 사본에 있다.

- 동결 시각: 2026-08-02 15:00 → 16:00 갱신 (v2.5) → **17:00 갱신 (v2.6: T9 스피너 완성)**
- 프로젝트: phase-retrieval-d6 · 규약 CONVENTION v2.6 (스냅샷 동봉)

**v2.6 추가분 (007 반입)**: `theorems/T9_spinor_exact_minimality/` — 대기 상태였던
스피너 기하 단계 완성(핵심 신규: middle-dimensional Euler 소멸 e(ξ)=0). 임의
rank-one 프레임에서 (d,4d−6)이 d−2=2^s일 때 불가 ⟹ **m_ℂ(2^s+2)=4d−5 확정**
(d=4,6,10,18,34,66,…; Huang arXiv:2607.27719의 d=4를 무한 가족으로 일반화).
검증 6층(무결성·손검증·자체감사 대조·3경로 exact d≤128·2-adic s≤64·legacy 교차 +
WX 문헌 확인) 전부 통과. `PENDING_spinor/`에는 해소 표지(RESOLVED_BY_T9.md)만 추가.
같은 배치의 `theorems/R5_fold_lift_quotient/` — **구조 정리**: T6 공명 접힘과 R3
separator 배가가 같은 half-turn envelope의 하행·상행(primitive 층에서 정확한 역);
공명 real fiber 수 = C_{n−1}(바닥 5→1·7→2의 확정 설명); Purbhoo 사전에서
half-turn=promotion 반주기(evacuation 아님), Catalan=2-core (1) 성분의 2-quotient.
대수 5경로+조합 5경로 exact 감사 ALL_CHECKS_PASSED(우리 재실행 동봉).

**v2.7 추가분 (007/02 반입)**: `theorems/R6_character_zero_lifting/` — character-zero
lifting 3부작(구조): (a) exact split–Wronski 사전(μ는 보간행렬 kernel의 E_B에서만;
matching-pair 보조정리), (b) 이진 χ=0 ⟺ 실-공 유리 regular target 설계가능(d=7
exact 반례쌍 — χ=0이 "모든 target 공집합"이 아님), (c) 경계 인증 트리 ⟹ 유리각
lift. 주 검증기 12항목(MN 독립 대조 294 partitions 포함) + stdlib 완전 독립 감사 +
교차 합치 — 3중 PASS, 우리 재실행 동일. **d=11 판정 프로토콜·d=13 part-3 경고 포함.**

**v2.5 추가분 (006 반입)**: `theorems/L3_staircase/`(이진 계단 하한 — 다항식-평가
아키텍처에서 m ≥ 3d+κ(d)−3; **(6,19)·(10,35)는 아키텍처 최적**, 다음 표적
(7,22)·(8,25)), `theorems/R4_deficit2_squaring/`(deficit-2 인증서 + lift 보존,
4d−6 전파 장치 — seed 미확정; R3의 독립 제2증명과 T6 제3자 감사 포함),
`theorems/PENDING_spinor/`(스피너 정합성 — 계수 산술만 재현, 기하 문서 대기 —
성립 시 d−2=2^s 가족에서 m_ℂ=4d−5 정확값 확정). d=11 판별 실험은 재발사되어
가동 중(세션 생존형).
- 성격: 자체완결 인수인계 번들 v2 — 이 폴더만으로 주정리 체계의 재검증 코스를
  완주할 수 있다. v1(twoline_program_bundle_2026-08-02)의 후속.

## 30초 요약

복소 d차원 위상복원의 4d−5 측정 존재 문제가 **전 차원에서 종결**됐다:

> **T8 (완전 분류).** d ≥ 4에서 4d−5개 측정벡터로 uniform phase retrieval이
> 가능한 프레임이 존재한다 ⟺ d−1이 2의 거듭제곱이 아니다.
> 즉 d ∈ {5, 9, 17, 33, …}에서만 불가능하고(그곳은 m_ℂ = 4d−4), 나머지 전부 가능.

증명 사슬 (전부 §1.2 등재, 각 행에 재검증 경로):

- **R1** 일반 two-line 환원 (독립 증명 2본 + 손검증) — PR ⟺ 표준 시스템 실해 0
- **R2** 결함-1 분할 환원 — d=7 개통에 사용
- **T1–T5** 명시 exact 인증 차원: d=6(003 증명·4중 검증), 4, 8, 7, 10
- **T6** 짝수 공명-탈출 정리 (독립 증명 2본): 모든 짝수 d ≥ 4에서 PR — ζ=i
  공명점의 punctured chamber + 유리 사다리 ζ_N, 종료 보장 탐색
- **T7** 행렬식 패리티 하한 (문헌 기지 HMW 재유도): d=2^q+1이면 모든 프레임 실패
- **R3** dyadic separator 정리: 차수 배가 n↦2n — 실앵커 Vandermonde
  PR(d) ⟹ PR(2d−1). 등재 기저에서 무조건 타워 4→7→13→25 / 6→11→21 /
  8→15→29 / 10→19→37
- **T8** = T6 + T7 + R3 결합.

## 10분 재검증 코스

```bash
python3 selftest.py            # [1] T7 패리티 검산 [2] character 자기검증
                               # [3] 사다리 방출기 회귀(d8@N6 = 기함 정본, 정규화 대조)
                               # [4] (msolve 있으면) d=6 사다리 N=3 실해 0 재실행
```

개별 정리 심층 검증:

```bash
python3 theorems/T6_even_resonance/verify_even_resonance_escape.py --out /tmp/t6.json
python3 theorems/T6_even_resonance/verify_resonant_factorization.py
python3 theorems/R3_T8_dyadic_separator/verify_dyadic_separator_identities.py
python3 theorems/L2_w1_height/verify_real_form_height.py
python3 theorems/T7_parity_2q1/check_parity_2q1.py
```

(T6 스크립트의 JSON 저장에 sympy 타입 직렬화 버그 1건 — `default=str` 패치 필요.
수학 단언과는 무관.)

## 내용물 지도

| 경로 | 내용 |
|---|---|
| `CONVENTION_v2.8_snapshot.md` | 규약 + §1.2 정리 등재부 (인증·재검증 경로의 정본) |
| `frontier_snapshot.md` | 동결 시점의 연구 전선 |
| `theorems/R1_R2_reduction/` | 환원 정리 원문 (004 approach_2·3, 독립 2본 + 결함-1) |
| `theorems/T6_even_resonance/` | 공명-탈출 정리 독립 2본 + exact 단언 스크립트 + 임의 (d,N) 생성기 |
| `theorems/T7_parity_2q1/` | 우리 완전 서술(카탈랑 인수분해 Δ_d=C(2d−3,d−1)·C_{d−2} 포함) + 검산 |
| `theorems/R3_T8_dyadic_separator/` | dyadic separator 정리 + 자체 감사 + 기계 열거 검증기 |
| `theorems/L2_w1_height/` | real-form w₁ 높이 필요조건 (설계 필터) |
| `theorems/NEXT_character_killing/` | 다음 시대 지도: χ^{(n,n)}(μ) character 프로그램 + 컴파일러 |
| `certificates/d6_m19_theorem/` | T1 원 증명(003) 전체 |
| `certificates/d{7,8,10}_m*_discovery/` | T3·T4·T5 exact 산출물 (.ms/.msout·rank·매니페스트) |
| `certificates/even_escape_theoremE/` | T6 독립 사다리 워크 (d=6: 8,2,0×6 · d=8: 4,2,0×4) |
| `certificates/005_approach*_checks/` | 검증 재실행 기록·생성기 삼자 대조 입력 |
| `frames/` | 가우스 정수 인증 프레임 (d=4, 8, 10; d=6은 d6_m19_theorem 내) |
| `logs_of_the_day/` | 2026-08-02 전 로그 — 발견·검증·등재의 시간순 정본 |
| `provenance/MANIFEST.json` | 전 파일 SHA-256 + git HEAD |

## 명제 등급 (읽는 이를 위한 경고)

- **EXACT-CERTIFIED**: T1–T5 (명시 프레임 + exact 산출물 동봉).
- **THEOREM (existence)**: T6·T7·R3·T8 — 존재/불가능 정리. 개별 차원의 명시
  프레임은 별도 절차(R3 §7 종료 보장 열거)로 생산한다. T7은 문헌 기지 결과
  (Heinosaari–Mazzarella–Wolf, arXiv:1109.5478)의 재유도 — 신규성 주장 없음.
- **비행 중 실험**: d=11 결함-1 배터리(full_p12, C₉=4862) — character 예측
  χ^{(4,4)}(2,1⁶)=4 (실해 ≥4 예상) vs 실측의 판별 실험. PR(11) 자체는 R3 타워로
  이미 안전. 결과는 후속 로그로.

## 다음 스텝 (이 번들을 받은 연구자에게)

1. **명시 인증 파이프라인**: R3 §7의 종료 보장 절차 구현 — d=11 유리 후보
   (approach_5의 scan JSON들이 시작점), d=9는 m=32 목표.
2. **최소성**: 4d−5 미만 간극 — d=4는 m=11 하한 확정(arXiv:2607.27719, 2026-07).
   s₂(d−1)≥2 차원 일반 하한이 열린 문제.
3. **구조론**: character-zero lifting theorem 정식화 (μ ↔ split 기하 사전),
   separator lift와 접힘 d↦(d+1)/2의 합류(2-quotient 조합론).
4. **형식화**: 환원·배가 정리는 초등적(다항식 gcd·근 셈·차수) — Lean 이식 후보.

모든 반입물은 원문 보존 + 독립 재검증 후 사용이 원칙이다(규약 §16·§24).
