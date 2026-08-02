# (4,11) two-line 프레임 — Vinzant 정리의 제3증명 (T2③)

## 구성

\(d=4\): 실선점 \(r=-3..3\) (7점), 회전선점 \(\zeta s\),
\(\zeta=(-7+24\mathrm i)/25\), \(s=(-3,-2,-1,1)\) (4점). 합계 11 = 4·4−5.
프레임 JSON(`frame_d4_m11_twoline.json`)은 열 스케일 자유로 정수화:
실선 열은 정수 그대로, 회전선 열은 ×25³ (가우스 정수).

## 인증 체인 (전부 이 번들에서 재실행 가능)

1. **표준 시스템** (`standard_system_d4.ms`, 4변수·4방정식):
   msolve → 0차원·실해 0. (`code/selftest.py` [2])
2. **Route G** — 프레임에서 직접: exact kernel(정수 LLL 기저, s_A=5) → 전 3×3
   minor 실·허부 17식 + 구면 → msolve → **0차원·REAL_COUNT=0**.
   (`system_routeG.ms`, `frame_d4_m11_twoline_kernelG_summary.json`)
3. **Route C** — 논리적으로 독립인 chart cover: principal 2×2 차트 6개 각각
   bordering minor + 구면 + 가역성 → **6/6 REAL_COUNT=0**.
   (`frame_d4_m11_twoline_charts_summary.json`)

음성 대조: 같은 s에 \(\zeta=4/5\) → 실해 2 (`code/selftest.py` [3]) — 판정기가
고무도장이 아님.

## 알려진 한계 기록

M2 elimination route(`twoline_d4_elimination_certificate.m2`)는 이 구조적
프레임에서 **고정 사영이 퇴화**한다(ELIMINANT_DEGREE=1; 다양체 자체는
CONE_DEGREE=20으로 정상). 무작위 프레임용으로 고른 고정 사영 방향이 이 프레임의
구조와 우연히 정렬된 탓 — 일반 위치 사영으로 바꾸면 해소될 것으로 보이나
하지 않았다. 인증은 Route G + Route C 두 독립 경로로 서 있다.

## 의미

- Vinzant(2015)·우리 채굴 프레임들(companion 번들)과 **셋째로 독립인** \((4,11)\)
  존재 증명.
- 인증서 차수 법칙의 d=4 확인점: eliminant 차수 = deg Gr(2,4) = Catalan(2) = 2.
- d=6 정리와 같은 기계의 출력 — 일반화 프로그램의 회귀 시험이기도 하다.
