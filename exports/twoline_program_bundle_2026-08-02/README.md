# two-line 4d−5 프로그램 번들 (2026-08-02)

> **공개판 주(note, public copy):** 이 공개 사본에서는 서사·과정 파일
> (`CONJECTURES.md`, `TRAJECTORY.md`, `open_problems.md`, 규약 사본
> `CONVENTION.md`)과 동반 zip(`companion/` — `d4_solutions_bundle`과
> 중복)이 제거되었다. 원본 전체는 저자가 보존하며, 검증에 필요한 것 —
> 정리 원문(`theorem_d6_m19/`)·인증서(`certificate_d4_m11_twoline/`)·
> 코드·결과·provenance — 은 전부 이 사본에 있다. 최신 등재부 스냅샷은
> `../complete_classification_bundle_2026-08-02/CONVENTION_v2.8_snapshot.md`.

**한 줄:** 복소 위상복원에서 \((d,m)=(6,19)=4d-5\) 프레임의 존재가 exact하게 증명되었다.
이 번들은 그 정리와 인증서, \((4,11)\)의 재증명, 일반화 기계, 관찰 데이터, 미해결 문제를
**자체완결**로 담는다. 받은 사람이 원 레포 없이 전부 재검증하고, 우리가 밟아온 궤적
위에서 바로 다음 스텝으로 나아갈 수 있게 하는 것이 목적이다.

## 30초 요약

- **정리 T1.** \((6,19)\): 모든 신호를 전역위상까지 유일하게 결정하는 명시적 프레임이
  존재한다 — 일반 프레임의 한계로 알려진 \(4d-4=20\)보다 하나 적다. two-line 구성
  → Gr(2,6) 선형 절단 → 14차 eliminant → Sturm 실근 0. 전 과정 유리수 산술.
  → `theorem_d6_m19/`
- **재증명 T2③.** 같은 구성이 \(d=4\)에서 새 \((4,11)\) 프레임을 준다 — Vinzant(2015)
  정리의 **제3증명**. 독립 재검증 2경로(Route G 전-minor, Route C 6/6 차트) 동봉.
  → `certificate_d4_m11_twoline/`
- **패리티 L1.** \(d=5\)는 two-line 인증서 차수가 Catalan(3)=5로 홀수 → 실해 ≥ 1 항상.
  two-line으로 \(d=5\)는 원리적으로 불가 (주의: \(\mathrm{PR}(5)\) 자체의 부정이 아님).
- **관찰 (증명 아님).** \(d=7\)(누적 ~7,900평가)·\(d=8\)(1,100+평가)에서 실해 최소
  **2**에서 정체. → `results/floor_observations.md`
- **미해결.** 그 "2"가 탐색 부족인지, 실 대수기하의 하한인지 — 판별 실험까지 설계해
  두었다. → `open_problems.md` / 자유 추측 모음은 `CONJECTURES.md`

## 재검증 (5분 코스)

요구: python ≥ 3.10, sympy, numpy, PATH에 msolve(≥0.10, https://msolve.lip6.fr).
선택: Macaulay2 (M2 스크립트 확인용).

```bash
python3 code/selftest.py
```
→ [1] d=6 정리 재현 · [2] d=4 two-line · [3] 음성 대조(ζ=4/5, 실해 2) ·
[4] d=5 패리티(실해 1) · [5] d=7 관찰 재현(400평가, 최소 2).

```bash
python3 code/verifier/run_msolve_kernel.py certificate_d4_m11_twoline/frame_d4_m11_twoline.json --expect pass
python3 code/verifier/run_msolve_charts_local.py certificate_d4_m11_twoline/frame_d4_m11_twoline.json --expect pass
```
→ 프레임 자체에 대한 독립 판정 (kernel 좌표 전-minor + 구면 / 6개 chart cover).

```bash
cd theorem_d6_m19 && python3 verify_exact.py
```
→ 003 원 증명의 sympy 독립 체인(방정식 재유도 → Gröbner → 14차 eliminant → Sturm →
rank_R L_A = 19). msolve와 알고리즘·구현이 다른 교차확인 경로다.

번들 조립 시점(2026-08-02, macOS·py3.13.11·sympy1.14·numpy2.4.2·msolve0.10.1)의 실행
결과가 `results/selftest_output.log`, 각 폴더 `*_summary.json`,
`theorem_d6_m19/our_rerun_2026-08-02.txt`에 그대로 남아 있다.

## 내용물 지도

| 경로 | 내용 |
|---|---|
| `CONVENTION.md` | 수학 표기·규약 v2.0 — §1.2 확정 명제 등재부, §15 two-line 표기. **추측 없음** (규약이 prior가 되지 않게 하는 방침) |
| `TRAJECTORY.md` | 궤적: 재현→채굴→구조 관찰→003 검증→일반화 1차전. 사실/관찰/가설 라벨 구분 |
| `theorem_d6_m19/` | T1 원 증명(PROOF.md), 정확 프레임(가우스 정수), certificate.json, 표준 시스템 .ms, 독립 검증기와 재실행 기록, `OUR_VERIFICATION.md`(4중 검증 요약) |
| `certificate_d4_m11_twoline/` | T2③ 프레임 JSON, 표준 시스템·Route G 시스템(.ms), Route G/C 판정 요약(fresh), M2 elimination 스크립트(퇴화 기록 포함), `NOTES.md` |
| `code/` | 자체완결 검증 코드 (원 레포 verifier/의 사본, miner 의존 제거·출력경로만 수정). `selftest.py`가 진입점 |
| `results/` | 바닥 관찰 표(`floor_observations.md`), 생존 원시 로그, 조립 시점 selftest 기록 |
| `open_problems.md` | 다음 스텝 6개 — 각각 첫 수(手)까지 |
| `CONJECTURES.md` | 자유투 추측 18개 (증명 없음, 상호 모순 허용, prior 아님 — 탐색 자극용) |
| `provenance/` | 핵심 세션 로그 3건 사본, MANIFEST.json(sha256·환경·git commit) |
| `companion/` | `d4_solutions_bundle_2026-08-02.zip` — \((4,11)\) 수치 승자 7,487개(8가족)·채굴 인증 프레임·quick_verify. 해집합 구조 연구용 동반 번들 |

## 진술 등급 (이 번들의 어휘)

- **사실/정리** — exact certificate가 있고 이 번들 안에서 재실행 가능한 것 (T1, T2③, L1, 패리티 합동식).
- **관찰** — 수치 결과. 반드시 탐색 파라미터(ζ 후보·s 격자·평가수·seed)와 함께 적었다. 하한 주장이 아니다.
- **가설/추측** — `CONJECTURES.md`에만 있다. 등급 어휘의 정본은 `CONVENTION.md` §16.5·§21.

## 다음 스텝 (요약 — 상세는 open_problems.md)

1. **문헌 대조**: d≥7의 "바닥 2"가 알려진 실-계수적 하한(Eremenko–Gabrielov류,
   Soprunova–Sottile류)과 일치하는가. 일치하면 "two-line 한계 정리"가 그 자체로 결과다.
2. **판별 실험**: 표준 시스템의 sin(kφ) 계수를 자유 실수로 풀어 무작위 절단의 최소
   실해를 측정 — 벽이 sin-구조 탓인지 Gr(2,d) 절단 일반의 것인지 갈린다.
3. **구성 확장**: 측정곡선(Vandermonde) 교체 자유도 — 실선점이 인증서에 안 들어오는
   비대칭이 출발점.
4. **d=6 인증영역 지도** + companion 번들의 해집합(군도) 연구 합류.
