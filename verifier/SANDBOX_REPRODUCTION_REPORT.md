# 이 샌드박스에서 수행한 Vinzant 재현 보고

실행일: 2026-08-01

## 실행환경의 한계

이 샌드박스에는 `M2`, standalone `msolve`, Singular, Sage, Julia가 설치되어 있지 않았고 외부 package repository에 대한 DNS 접근도 막혀 있었다. 따라서 다음 두 부류를 구분한다.

1. 이 환경에서 실제 실행해 확인한 Python exact/numerical 결과.
2. 로컬 M2/msolve에서 실행하도록 생성했지만 여기서는 실행하지 못한 full Gröbner 결과.

## exact linear algebra

`frames/vinzant_d4_m11.json`은 측정벡터를 column으로 저장하며

```text
A.shape = (4,11)
exact complex rank(A) = 4
exact real rank(L_A) = 11
exact kernel dimension = 16 - 11 = 5
```

를 확인했다.

생성된 exact 산출물:

```text
generated/vinzant_d4_m11/linear_data/frame_matrix_A_d_by_m.tsv
generated/vinzant_d4_m11/linear_data/measurement_matrix_L.tsv
generated/vinzant_d4_m11/linear_data/kernel_basis_rational.json
generated/vinzant_d4_m11/linear_data/kernel_basis_integer_lll.json
```

## 논문에 인쇄된 eliminant의 exact Sturm 검사

논문 Figure 1의 homogeneous degree-20 eliminant에 `y34=1`을 대입한 정수계수 다항식 `f(x34,1)`을 그대로 입력했다. SymPy의 exact Sturm/root-count 결과:

```text
degree = 20
coefficient content gcd = 1
exact real-root count = 0
Sturm sequence length = 21
```

50자리 수치근 계산은 20개의 근을 10개의 켤레쌍으로 돌려주었다.

```text
minimum |Im(root)| = 0.05873906877283818
closest root = 4.91032541277917 ± 0.05873906877283818 i
paper 예시와 대응하는 근 = 1.9502652826838214 ± 2.0776547512940993 i
```

따라서 **논문에 인쇄된 affine eliminant 자체에는 실근이 없음**은 exact하게 재현했다.

이것만으로 원 증명 전체가 끝나지는 않는다. 다음 두 계산은 full Gröbner replay가 필요하다.

1. frame ideal에서 다시 elimination하여 얻은 polynomial이 인쇄된 polynomial과 nonzero rational scale까지 같은지.
2. projective boundary `y34=0`에 nonzero solution이 없는지.

`macaulay2/vinzant_elimination_reproduction.m2`는 이 두 항목까지 검사하도록 만들었다.

## 두 방향 numerical verifier

모든 측정 column을 unit norm으로 바꾼 뒤 계산했다. column scaling은 exact kernel을 바꾸지 않는다. 설정:

```text
restarts = 128
steps = 2000
batch size = 64
seed = 20260801
dtype = float64 / complex128
```

### 원래 11-vector frame

#### kernel → rank 2 attack

```text
best e3 objective = 2.7581998949916123e-7
distance to rank≤2 in Frobenius norm = 1.050374141150322e-3
measurement residual = numerical-kernel precision
best eigenvalues ≈
[-0.7077676579, 0.0003239971, 0.0009991555, 0.7064445053]
```

#### rank 2 → kernel attack

```text
RMS measurement residual = 3.288458830697719e-4
L2 measurement residual = 1.0906584079955187e-3
best eigenvalues ≈
[-0.7076175255, 0, 0, 0.7065956677]
```

두 attack 모두 collision을 찾지 못했다.

```text
NUMERICAL_VERDICT = NO_COLLISION_FOUND_NOT_A_PROOF
```

이는 좋은 수치 증거지만 exact proof가 아니다.

### 마지막 측정 column을 제거한 `m=10` negative control

#### kernel → rank 2 attack

```text
best e3 objective = 5.138177301829788e-34
distance to rank≤2 = 6.206335383118183e-17
best eigenvalues ≈ [-1/sqrt(2), 0, 0, 1/sqrt(2)]
```

#### rank 2 → kernel attack

```text
RMS measurement residual = 3.0892437410028004e-17
L2 measurement residual = 9.769046468988147e-17
best eigenvalues ≈ [-1/sqrt(2), 0, 0, 1/sqrt(2)]
```

두 독립적인 parameterization이 같은 collision 구조를 기계정밀도 수준에서 찾았다.

```text
NUMERICAL_VERDICT = STRONG_COUNTEREXAMPLE_CANDIDATE_TWO_ATTACKS_AGREE
```

각 JSON에는 `Q`, 고유값, `Q=xx†−yy†` factorization, 두 intensity vector가 들어 있다.

## exact system 생성 점검

### Vinzant `d=4,m=11`

kernel-coordinate representation:

```text
6 principal charts
6 variables / 6 equations per chart
4 rank cubics + sphere + inverse equation
```

global representation:

```text
5 kernel variables
16 real rank-minor equations + sphere
```

### `d=6,m=19` format template

ambient representation:

```text
15 principal charts
37 variables / 37 equations per chart
19 measurement linears + 16 rank cubics + sphere + inverse
```

global representation:

```text
36 variables
19 measurement linears + 400 real minor equations + sphere
```

rank≤2 projective section degree는 exact formula로 `1764`를 얻었다.

## unit tests와 hash

```text
5 unit tests passed
SHA256SUMS verification passed for both generated folders
```

검사 항목은 degree formula, Vinzant exact linear map, column layout, rank-2 chart equations, float JSON rejection, standalone msolve output parser다.

## 로컬에서 남은 full exact 실행

```bash
M2 --script macaulay2/vinzant_elimination_reproduction.m2

bash shell/run_m2_global.sh generated/vinzant_d4_m11 realroots
bash shell/run_m2_global.sh generated/vinzant_d4_m11 msolve

bash shell/run_m2_charts.sh generated/vinzant_d4_m11 realroots
bash shell/run_m2_charts.sh generated/vinzant_d4_m11 msolve
```

원 논문 route의 최종 성공 표시는

```text
STATUS=PASS_VINZANT_CERTIFICATE_REPRODUCED
```

이다. 이 단계가 로컬에서 성공하면 frame ideal 재구성, published eliminant exact match, Sturm count, projective boundary, 그리고 독립적인 chart/global real-root count까지 모두 닫힌다.
