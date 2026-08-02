# `d=6,m=19` exact verification runbook

## 목표

exact Gaussian-rational frame

\[
A=[a_1\;\cdots\;a_{19}]\in\mathbb C^{6\times19}
\]

에 대해

\[
\ker\mathcal L_A\cap
\{Q\in\operatorname{Herm}(6):\operatorname{rank}Q\le2\}
=\{0\}
\]

를 증명한다.

## Gate 0 — convention과 입력 무결성

- NumPy: `A.shape == (6,19)`.
- JSON: `columns[k] == a_(k+1)`.
- exact 계수만 허용한다. JSON float를 넣지 않는다.
- 원본 float 후보와 rationalized 후보를 같은 것으로 취급하지 않는다.

## Gate 1 — 빠른 수치 반례 탐색

두 attack을 여러 seed로 돌린다.

```bash
python scripts/verify_numeric.py candidate.npy \
  --attack both --restarts 4096 --steps 4000 --batch-size 128 \
  --seed 1 --output results/candidate_seed1.json
```

### Attack K: kernel to rank 2

수치 `hvec`-orthonormal basis에서 `ker(L_A)`를 구하고 `||z||=1`인

\[
Q(z)=\sum_\ell z_\ell B_\ell
\]

에 대해

\[
e_3(\lambda_1^2,\ldots,\lambda_6^2)
=\sum_{i<j<k}\lambda_i^2\lambda_j^2\lambda_k^2
\]

를 줄인다. 정확히 rank≤2일 때 0이다.

### Attack R: rank 2 to kernel

\[
Q_{\rm raw}=w_1w_1^\dagger-w_2w_2^\dagger,
\qquad Q=Q_{\rm raw}/\|Q_{\rm raw}\|_F
\]

로 rank≤2를 정확히 유지한 채 `||L_A(Q)||`를 줄인다.

둘 다 거의 0이면 후보를 폐기하는 쪽으로 판단한다. 양수 local minimum은 증명이 아니다.

반드시 negative control을 둔다. 측정 column을 하나 이상 빼거나, 이미 비유일하다고 아는 frame을 넣어 두 attack이 실제 collision을 찾는지 확인한다.

## Gate 2 — exact 후보 고정

```bash
python scripts/rationalize_frame.py candidate.npy \
  frames/candidate_d6_m19.json \
  --gauge-first-nonzero --max-denominator 1000
```

- nonzero column scaling은 injectivity 불변이다.
- rounding은 frame 변경이다.
- exact theorem은 출력 JSON에 대한 theorem이다.
- rationalization 뒤에 Gate 1을 다시 통과한다.

## Gate 3 — exact linear algebra

`generate_exact.py`가 다음을 exact QQ arithmetic으로 확인한다.

```text
rank(A)=6
rank(L_A)=19
kernel dimension=36-19=17
```

`rank(A)<6`이면 rank-1 kernel obstruction이 있으므로 즉시 탈락이다. `rank(L_A)<19`이면 자동 탈락은 아니지만 비일반성과 계산 난도가 커질 수 있으므로 별도로 기록한다.

## Gate 4 — 네 표현 생성

```bash
python scripts/generate_exact.py frames/candidate_d6_m19.json \
  generated/candidate_ambient --coordinates ambient --include-global

python scripts/generate_exact.py frames/candidate_d6_m19.json \
  generated/candidate_kernel --coordinates kernel --include-global
```

결과:

```text
Global ambient: 36 variables, 19 linears + 400 real minor equations + sphere
Global kernel:  17 variables, 400 substituted real minor equations + sphere
Chart ambient:  15 systems, each 37 variables / 37 equations
Chart kernel:   15 systems, each 18 variables / 18 equations
```

실제 후보에서 계수 크기, sparsity, 첫 chart 계산시간을 비교한다.

## Gate 5 — exact route G

먼저 standalone msolve 또는 Macaulay2.Msolve로 global system을 푼다.

```bash
bash shell/run_msolve_global.sh generated/candidate_ambient 16 results/global_ambient
bash shell/run_msolve_global.sh generated/candidate_kernel 16 results/global_kernel
```

0차원이고 `REAL_COUNT=0`이면 exact-certified pass다.

`RealRoots`로 독립 확인할 수 있다.

```bash
bash shell/run_m2_global.sh generated/candidate_ambient realroots results/global_rr.log
```

## Gate 6 — exact route C

principal pairs:

```text
12,13,14,15,16,
23,24,25,26,
34,35,36,
45,46,
56
```

```bash
bash shell/run_m2_charts.sh generated/candidate_ambient msolve results/charts_msolve
bash shell/run_m2_charts.sh generated/candidate_ambient realroots results/charts_realroots
bash shell/run_msolve_charts.sh generated/candidate_ambient 16 results/charts_direct
```

15개 모두 exact `REAL_COUNT=0`이면 pass다.

## Gate 7 — 산출물 고정

반드시 보존한다.

- exact frame JSON
- source SHA256
- `generation_summary.json`
- `SHA256SUMS`
- exact `A`, exact `L_A`, exact kernel bases
- 모든 global/chart input
- 모든 solver log
- software version, CPU, RAM, OS
- exit code, dimension, real count, wall time

```bash
bash shell/capture_environment.sh results/software_environment.txt
bash shell/verify_sha256.sh generated/candidate_ambient
```

## 실패 형태

### exact 실근 발견

frame은 non-injective다. isolating box에서 `Q`를 복원하고 eigendecomposition으로

\[
Q=xx^\dagger-yy^\dagger
\]

를 만든 뒤 intensity collision을 기록한다.

### positive-dimensional complex ideal

해당 root-count routine으로는 미결정이다. 다른 표현이나 일반 real-algebraic emptiness algorithm으로 간다. 가까운 다른 rationalization을 고르는 것은 계산 전략일 수 있지만, 원하는 결론을 만들기 위해 후보를 임의로 바꾸면 안 된다.

### 메모리·시간 폭발

ambient/kernel, global/chart를 바꿔 본다. 계수 gauge를 줄이고 여러 prime의 modular Gröbner preflight로 난도를 비교한다. numerical homotopy는 구조 파악에 쓰되 completeness/root certification 없이 proof로 부르지 않는다.

## 복소 degree 1764

rank≤2인 복소 `6×6` 행렬의 projective determinantal variety degree는

\[
\prod_{i=0}^{3}
\frac{(6+i)!i!}{(2+i)!(4+i)!}=1764.
\]

일반적인 19-hyperplane section은 중복도를 포함해 1764개의 복소 projective 교점을 갖는다. 이것이 `d=4`의 degree 20 재현보다 훨씬 무거운 근본 이유다.
