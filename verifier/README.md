# Phase-retrieval exact verifier

> **로컬 실행 현황 (2026-08-02 갱신).** 이 폴더는 샌드박스에서 만든 패키지의
> 핵심 파일 dump다. 원 패키지의 `phaseverify/` 본체·`tests/`·`generated/`는
> 여기 없으므로 `generate_exact.py`·`verify_numeric.py`·chart 러너들은 이
> 폴더만으로는 돌지 않는다 (아래 "이 레포에서 실제 실행한 것" 참조).
> 대신 로컬에서 다음이 **실행되어 통과했다**:
>
> | 검사 | 도구 | 결과 |
> |---|---|---|
> | 인쇄본 eliminant Sturm | `vinzant_sturm.py` (sympy) | 실근 0 (exact) ✓ |
> | 원 논문 route 전체 재현 | `vinzant_elimination_reproduction.m2` (M2 1.26.06) | `STATUS=PASS_VINZANT_CERTIFICATE_REPRODUCED` ✓ |
> | Route G kernel, Vinzant | `run_msolve_kernel.py` (msolve 0.10.1) | 0차원, REAL_COUNT=0, 0.03s ✓ |
> | Route G 음성 대조 (φ₉ 부호 오염 프레임) | 같음 | 실해 **12개** 발견 ✓ — miner 호모토피의 실수 사영해 6개(×±구면)와 정량 일치 |
>
> 로컬 실행을 위해 추가·수정된 파일:
> - `macaulay2/vinzant_published_eliminant.m2` — 인쇄본 eliminant 동차화 생성
>   (`vinzant_sturm.py`의 계수에서, 스크립트가 load하는 파일이 dump에 없었음)
> - `vinzant_elimination_reproduction.m2` 수정 2건: `ii`→`jj` (M2 1.26에서 `ii`는
>   내장 허수단위라 변수 불가), `toString #x` → `toString(#x)` (인덱싱 파싱 함정)
> - `frameio.py` — algebra.py가 요구하는 ExactFrame의 최소 shim
> - `run_msolve_kernel.py` — Route G(kernel)를 algebra.py + msolve로 직접 실행하는
>   로컬 러너 (CONVENTION §21 형식과 phaseverify 형식 JSON 둘 다 읽음)
>
> 설치 기록: `brew install msolve` (0.10.1), `brew trust macaulay2/tap &&
> brew install M2` (1.26.06). 미해결: 원 `phaseverify` 패키지 본체 이식
> (→ chart route와 d6 generate가 로컬에서 돌려면 필요).

이 패키지는 주어진 측정벡터

\[
A=[a_1\;\cdots\;a_m]\in\mathbb C^{d\times m}
\]

가 모든 신호를 전역 위상까지 유일하게 구분하는지를 검증한다. 목표는 수치 최적화의 “그럴듯함”이 아니라, 마지막에 유리수 다항식 계산으로 끝나는 판정이다.

현재 두 기준 문제를 함께 다룬다.

1. Cynthia Vinzant의 `d=4, m=11` 프레임과 심볼릭 증명서를 재현한다.
2. 같은 구조를 임의의 exact `d=6, m=19` 후보에 적용한다.

수학·배열 규약은 먼저 `CONVENTION.md`를 본다. 가장 중요한 한 줄은 다음이다.

```text
NumPy frame A has shape (d,m); measurement vectors are columns.
```

## 증명과 수치검사의 경계

이 패키지는 결과를 다음처럼 구분한다.

- `NUMERICAL`: double precision 최적화다. 반례를 찾는 데 강하지만, 반례를 못 찾았다고 증명되지는 않는다.
- `HIGH-PRECISION`: 더 높은 정밀도의 수치계산이다. 여전히 모든 해를 셌다는 보장은 없다.
- `CERTIFIED-NUMERICAL`: 모든 복소해의 완전성까지 확보하고 각 근을 별도로 인증한 경우다. 이 패키지의 기본 경로는 아니다.
- `EXACT-CERTIFIED`: 유리수 다항식 ideal에 대한 exact 실근 개수 계산이 끝난 경우다. 최종 목표다.

`verify_numeric.py`가 `NO_COLLISION_FOUND_NOT_A_PROOF`를 출력하는 것은 통과증이 아니다. exact engine이 실근 0을 반환해야 끝난다.

## 판정 원리

Hermitian 행렬 공간 위의 실선형 사상

\[
[\mathcal L_A(Q)]_j=a_j^\dagger Q a_j,
\qquad Q=Q^\dagger
\]

를 둔다. 복소 phase retrieval의 필요충분조건은

\[
\ker\mathcal L_A\cap
\{Q\in\operatorname{Herm}(d):\operatorname{rank}Q\le2\}
=\{0\}
\]

이다. 두 신호가 같은 강도를 주면

\[
Q=xx^\dagger-yy^\dagger
\]

가 이 교집합에 들어간다. 역으로 0이 아닌 indefinite Hermitian rank-2 행렬은 이런 두 신호의 차로 분해된다.

## 두 개의 완전한 exact proof route

### Route G: global sphere system

모든 `3×3` minor, 모든 측정 선형식, 그리고

\[
\sum q_j^2=1
\]

을 한 ideal에 넣는다. sphere 식이 0행렬을 제거한다. 이 ideal이 0차원이고 exact real-root count가 0이면 바로 증명이다.

- 장점: 한 번만 풀며 rank 1과 rank 2를 동시에 덮는다.
- 단점: `d=6` ambient 표현은 36변수와 420식이다. kernel 표현은 17변수지만 400개의 cubic이 조밀해질 수 있다.

### Route C: principal `2×2` charts

프레임이 `C^d`를 span하면 nonzero Hermitian rank 1 kernel 행렬은 없다. rank 2 Hermitian 행렬에는 항상 가역인 principal `2×2` block이 하나 있다. 그 block을 `B`라 하면 한 chart 안에서

\[
\operatorname{rank}Q\le2
\]

는 `(d-2)^2`개의 bordering `3×3` minor가 0이라는 조건과 같다. 여기에

\[
\sum q_j^2=1,
\qquad t\det B-1=0
\]

을 붙인다.

`m=4d-5`일 때 각 chart는 square system이다.

```text
d=4,m=11:  6 principal charts
d=6,m=19: 15 principal charts
```

모든 chart의 exact real-root count가 0이면 증명이다. 완전성 증명은 `docs/WHY_CHARTS_ARE_COMPLETE.md`에 적었다.

두 route는 논리적으로 독립적인 동일 판정이다. 실제 `d=6` 계산에서는 global ambient, global kernel, principal-chart ambient, principal-chart kernel을 작은 시험으로 비교한 뒤 가장 빠른 표현을 주력으로 쓰는 편이 안전하다.

## 설치

Python:

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python -m unittest discover -s tests -v
```

macOS의 Macaulay2:

```bash
brew tap Macaulay2/tap
brew install M2
M2 --version
```

Macaulay2 안에서 package 확인:

```m2
needsPackage "RealRoots";
needsPackage "Msolve";
```

`Msolve` interface는 실행 가능한 `msolve` binary가 PATH에 있어야 한다. 설치에 포함되지 않았다면 msolve 공식 source/binary를 따로 준비한다.

환경 기록:

```bash
bash shell/capture_environment.sh results/software_environment.txt
```

## Vinzant `d=4,m=11` 재현

한 번에 실행:

```bash
bash shell/run_vinzant_reproduction.sh
```

이 명령은 exact 입력을 다시 생성하고, 논문에 인쇄된 degree-20 eliminant의 Sturm 검사를 수행하고, 두 수치 attack과 `m=10` negative control을 돌린다. `M2`가 있으면 원 논문의 elimination route와 독립적인 chart route까지 실행한다.

단계별 명령은 다음과 같다.

```bash
# exact frame, exact L_A, exact kernel basis, global system, 6 chart 생성
python scripts/generate_exact.py \
  frames/vinzant_d4_m11.json \
  generated/vinzant_d4_m11 \
  --coordinates kernel --include-global

# 논문 Figure 1의 f(x34,1)에 대한 exact Sturm count
python scripts/vinzant_sturm.py \
  --output results/vinzant_sturm.json

# ker(L_A) -> rank 2, rank 2 -> ker(L_A), 두 방향의 수치 공격
python scripts/verify_numeric.py frames/vinzant_d4_m11.json \
  --attack both --restarts 128 --steps 2000 --seed 20260801 \
  --output results/vinzant_numeric_11.json

# 마지막 측정 하나를 뺀 negative control
python scripts/verify_numeric.py frames/vinzant_d4_m11.json \
  --drop-last 1 --attack both --restarts 128 --steps 2000 --seed 20260801 \
  --output results/vinzant_numeric_10_negative_control.json

# Vinzant의 27식 ideal을 다시 만들고 elimination/Sturm/projective boundary를 재실행
M2 --script macaulay2/vinzant_elimination_reproduction.m2 \
  | tee results/vinzant_m2_exact.log

# 별도 global-system exact check
bash shell/run_m2_global.sh generated/vinzant_d4_m11 realroots
bash shell/run_m2_global.sh generated/vinzant_d4_m11 msolve

# 독립적인 6-chart exact check
bash shell/run_m2_charts.sh generated/vinzant_d4_m11 realroots
bash shell/run_m2_charts.sh generated/vinzant_d4_m11 msolve
```

원 논문 route의 성공 표시는 다음이다.

```text
PUBLISHED_ELIMINANT_MATCH_UP_TO_NONZERO_RATIONAL_SCALE=true
AFFINE_PATCH_REAL_ROOT_COUNT=0
Y34_ZERO_PATCH_FAILURE_COUNT=0
STATUS=PASS_VINZANT_CERTIFICATE_REPRODUCED
```

chart/global route의 성공 표시는 `PASS_NO_REAL_ROOTS`와 `ALL_CHARTS_PASS` 또는 `GLOBAL_SYSTEM_PASS`다.

## `d=6,m=19` 후보를 검증하는 실제 순서

### 1. 수치 후보를 두 방향에서 공격한다

후보 NumPy 행렬은 `A.shape == (6,19)`다.

```bash
python scripts/verify_numeric.py candidate.npy \
  --attack both --restarts 4096 --steps 4000 --batch-size 128 \
  --seed 1 --output results/candidate_seed1.json
```

seed를 여러 개 바꿔 반복한다. 기본적으로 각 측정 column을 unit norm으로 바꾼 뒤 계산한다. 이는 exact kernel을 바꾸지 않으면서 residual의 scale을 맞춘다.

두 attack은 서로 반대쪽에서 같은 집합을 찾는다.

- `kernel_to_rank2`: 수치적으로 정확한 `ker(L_A)` 안에서 rank 2에 가까운 행렬을 찾는다.
- `rank2_to_kernel`: 정확히 rank≤2인 Hermitian 행렬에서 측정 residual을 줄인다.

둘 다 `NUMERICAL_COLLISION_CANDIDATE`가 되면 후보는 거의 확실히 나쁘다. JSON 안에 `Q`, 고유값, 그리고 `Q≈xx†−yy†`를 만드는 `x,y`가 들어간다. 다만 최종 반증문에 쓰려면 residual을 더 높은 정밀도로 정제하거나 exact 실근을 추출한다.

### 2. float 후보를 exact 유리수 프레임으로 고정한다

```bash
python scripts/rationalize_frame.py candidate.npy \
  frames/candidate_d6_m19.json \
  --name candidate_d6_m19 \
  --gauge-first-nonzero \
  --max-denominator 1000
```

중요한 구분:

- nonzero **column scaling**은 injectivity를 바꾸지 않는다.
- rational rounding은 프레임 자체를 바꾼다.
- 최종 exact proof는 `candidate.npy`가 아니라 생성된 JSON에 대한 증명이다.

JSON float는 금지된다. 정수 또는 `"17/31"` 같은 문자열 유리수를 쓴다.

유리수화 뒤에는 같은 JSON을 다시 수치 공격한다. 작은 반올림이 후보를 나쁘게 만들 수 있기 때문이다.

```bash
python scripts/verify_numeric.py frames/candidate_d6_m19.json \
  --attack both --restarts 4096 --steps 4000 --seed 11 \
  --output results/candidate_rational_seed11.json
```

### 3. ambient와 kernel exact system을 모두 준비한다

```bash
python scripts/generate_exact.py \
  frames/candidate_d6_m19.json \
  generated/candidate_d6_m19_ambient \
  --coordinates ambient --include-global

python scripts/generate_exact.py \
  frames/candidate_d6_m19.json \
  generated/candidate_d6_m19_kernel \
  --coordinates kernel --include-global
```

구조는 다음과 같다.

```text
ambient chart: 37 variables / 37 equations
  19 measurement linears
  16 bordering-minor cubics
  1 sphere equation
  1 inverse equation

kernel chart: 18 variables / 18 equations
  16 substituted cubics
  1 sphere equation
  1 inverse equation
```

ambient는 변수는 많지만 sparse하고 계수가 작다. kernel은 변수는 적지만 cubic이 dense해지고 정수계수가 매우 커질 수 있다. 어느 쪽이 빠른지는 후보에 따라 달라진다.

### 4. global exact route를 먼저 시험한다

standalone msolve:

```bash
bash shell/run_msolve_global.sh \
  generated/candidate_d6_m19_ambient 16 \
  results/candidate_global_ambient

bash shell/run_msolve_global.sh \
  generated/candidate_d6_m19_kernel 16 \
  results/candidate_global_kernel
```

Macaulay2 interface:

```bash
bash shell/run_m2_global.sh \
  generated/candidate_d6_m19_ambient msolve \
  results/candidate_global_ambient_m2.log

bash shell/run_m2_global.sh \
  generated/candidate_d6_m19_ambient realroots \
  results/candidate_global_ambient_realroots.log
```

어느 하나가 0차원 ideal에 대해 exact `REAL_COUNT=0`을 반환하면 증명이 끝난다.

### 5. principal charts를 독립적으로 센다

```bash
bash shell/run_m2_charts.sh \
  generated/candidate_d6_m19_ambient realroots \
  results/candidate_charts_realroots

bash shell/run_m2_charts.sh \
  generated/candidate_d6_m19_ambient msolve \
  results/candidate_charts_msolve

bash shell/run_msolve_charts.sh \
  generated/candidate_d6_m19_ambient 16 \
  results/candidate_charts_standalone
```

최종 pass 조건은 다음 둘 중 하나다.

```text
Route G:
  exact frame rank = 6
  global ideal dimension = 0
  global REAL_COUNT = 0

Route C:
  exact frame rank = 6
  chart_12,...,chart_56 전부 dimension = 0
  전 chart REAL_COUNT = 0
```

가능하면 서로 다른 두 exact engine과 두 표현에서 같은 결론을 얻어 로그를 보존한다. 이것은 논리상 필수는 아니지만 계산 실수와 소프트웨어 의존성을 줄인다.

## 왜 `d=6`가 갑자기 무거워지는가

복소 `d×d` 행렬의 rank≤2 projective determinantal variety의 degree는

\[
\deg \mathcal D_{d,2}
=
\prod_{i=0}^{d-3}
\frac{(d+i)!\,i!}{(2+i)!\,(d-2+i)!}.
\]

따라서

```text
d=4: degree 20
d=6: degree 1764
```

이다. 일반적인 `m=4d-5` 선형 section은 복소 projective 해를 중복도까지 1764개 가질 수 있다. sphere 정규화를 쓰면 보통 각 projective line이 두 affine 점으로 갈라진다. 그래서 `d=4`의 “degree-20 한 변수 다항식 하나”를 그대로 `d=6`에 밀어붙이면 eliminant와 계수가 크게 불어날 수 있다.

principal charts는 논리를 바꾸는 요령이 아니라, 같은 real-algebraic emptiness 문제를 작은 구조화된 시스템들로 나누는 방법이다. 다만 chart들은 복소해를 많이 중복해서 포함하므로, global route가 더 빠를 수도 있다.

## exact 결과 해석

### 실근이 발견됨

후보는 phase retrievable이 아니다. `Msolve` 출력은 각 좌표의 exact rational isolating interval을 준다. 생성된 `verify_msolve.m2`는 첫 solution box도 출력한다. 그 midpoint로 `Q`를 복원해 다음을 확인한다.

```text
||L_A(Q)||
rank-2 tail
Q의 signature
Q = xx† - yy†
|A†x|^2 - |A†y|^2
```

### positive-dimensional

“후보가 통과했다”는 뜻도, “실근이 있다”는 뜻도 아니다. 그 표현의 복소해 집합이 0차원이 아니어서 해당 root-count routine으로는 미결정이라는 뜻이다. 다른 표현, 다른 chart, global system, 또는 일반 real-algebraic emptiness 도구로 넘어간다.

### 계산이 너무 큼

다음 순서로 줄인다.

1. 측정 column gauge로 계수를 줄인다.
2. 유리수 분모를 줄이되, 바뀐 exact 프레임을 다시 수치 공격한다.
3. ambient와 kernel 표현을 모두 시험한다.
4. global과 chart route를 바꾼다.
5. chart별 시간·메모리를 따로 기록하고 가장 어려운 chart만 분석한다.
6. 최신 msolve의 modular F4/RUR 경로를 우선 시험한다.
7. numerical homotopy로 복소해 구조와 실축 근접도를 먼저 조사한다.

마지막 단계는 훌륭한 진단이지만, 모든 경로가 완전하게 추적되었고 각 근이 인증되지 않으면 exact proof를 대신하지 않는다.

## 재현성 산출물

각 generated 폴더에는 다음이 들어간다.

- `generation_summary.json`
- exact `A` matrix와 exact measurement matrix `L_A`
- rational kernel basis
- 실제 kernel-coordinate 시스템에 사용한 integer/LLL kernel basis
- global system
- 각 chart의 standalone `msolve` 입력
- 각 chart의 `Macaulay2.RealRoots`와 `Macaulay2.Msolve` 스크립트
- 모든 생성 파일의 `SHA256SUMS`

무결성 확인:

```bash
bash shell/verify_sha256.sh generated/candidate_d6_m19_ambient
```

논문 보조자료에는 exact frame JSON, 생성기 zip hash 또는 git commit, `generation_summary.json`, `SHA256SUMS`, software version, CPU/RAM/OS, 모든 로그와 wall time을 함께 둔다.

## 이 샌드박스에서 실제로 확인한 Vinzant 결과

`results/SANDBOX_REPRODUCTION_REPORT.md`에 상세히 기록했다. 핵심은 다음이다.

- exact frame rank `4`, exact measurement-map rank `11`, kernel dimension `5`.
- 논문에 인쇄된 degree-20 `f(x34,1)`의 exact real-root count는 `0`.
- 20개 수치근은 10개의 켤레쌍이며 실축에 가장 가까운 허수부 절댓값은 약 `0.0587391`.
- 원래 11-vector frame에서는 두 수치 attack 모두 collision을 찾지 못했다. 이는 증거이지 증명은 아니다.
- 마지막 벡터를 뺀 10-vector control에서는 두 attack 모두 약 `10^-16` scale의 collision을 찾았다.
- 현재 샌드박스에는 `M2`와 `msolve`가 없어 full Gröbner replay는 생성만 하고 실행하지 못했다.

## 파일 지도

```text
CONVENTION.md                  수학·배열 규약
frames/                        exact frame JSON과 d=6 template
phaseverify/                   exact generator와 두 수치 attack
scripts/                       사용자용 Python 명령
macaulay2/                     Vinzant 원증명 현대 재현 및 역사적 코드
shell/                         batch runner, global runner, 환경 기록
charts/global generated files  CAS에 바로 넣는 exact 시스템
results/                       샌드박스 실행 결과
docs/                          chart 완전성 증명과 d=6 운영 계획
```
