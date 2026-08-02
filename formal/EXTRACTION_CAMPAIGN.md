# EXTRACTION CAMPAIGN — 인수인계 계약서 (L5 → SC: 프로젝트-내부 공리 완전 소거)

> **이 문서 하나로 cold-start 에이전트가 마무리까지 갈 수 있도록 쓴 계약서다.**
> 읽는 순서: §0 임무 → §1 환경 → §2 재고 → §3–§5 캠페인 A → §6 캠페인 B →
> §7 규칙 → §8 수용 기준. 모든 수학적 유도(부호 포함)는 본문에 완결적으로
> 적어 두었다 — 재유도가 필요 없다. 각 단계 완료 시 이 문서의 상태표를 갱신하라.

## §0. 임무와 종료 상태

**임무**: `formal/`의 커스텀 assumption 4개 중 프로젝트-내부 2개를 **정리로
대체·삭제**한다.

| assumption | tier | 처분 |
|---|---|---|
| `ax_escape_extraction` | 프로젝트 내부 (해석) | **캠페인 A로 삭제** (L5–L8) |
| `ax_strong_completion` | 프로젝트 내부 (기하) | **캠페인 B로 삭제** (SC-1–4) |
| `ax_odd_catalan_real_section` | 문헌 패키지 | 유지 (출판 고전 정리) |
| `ax_parity_kernel` | 문헌 패키지 | 유지 (출판 고전 정리) |

**종료 상태**: `lake build` GREEN, `bash audit.sh` PASS,
`#print axioms PhaseRetrieval.classification` =
`[propext, Classical.choice, PhaseRetrieval.ax_parity_kernel, Quot.sound]`,
`#print axioms PhaseRetrieval.separator_existence` = 위 + `ax_odd_catalan_real_section`.
`sorry`·`admit`·`native_decide`·새 axiom 절대 금지 (커밋 단위로도 금지).

## §1. 환경 부트스트랩

1. Lean 툴체인: `elan` 설치 후 이 디렉토리의 `lean-toolchain`(v4.32.2)이
   자동 적용된다. PATH에 `~/.elan/bin` 필요.
2. **mathlib 캐시 필수**: `cd formal && lake exe cache get` (없으면 mathlib
   전체 빌드에 수 시간). 그 후 `lake build` (첫 빌드 ~수 분).
3. 검증 루프: 단일 파일은 `lake env lean PhaseRetrieval/<파일>.lean`
   (수 초–수십 초), 전체는 `lake build`, 최종 감사는 `bash audit.sh`
   (17개 정리 의존성 자동판정, ~15분; 다른 빌드와 **동시 실행 금지** —
   olean 경합으로 헛 실패함).
4. 논문 PDF는 참조용 (라벨 기준: `thm:evenescape` = §4 정리; 증명 Steps 0–5).

## §2. 현재 재고 (전부 GREEN, 공리 0·sorry 0으로 컴파일됨)

### Extraction.lean (~1000줄; 이 캠페인의 작업 파일 — L5–L8은 여기에 이어서)

- `polyVec (x : Fin d → ℝ) : Polynomial ℝ` + `polyVec_natDegree_le`(≤ d−1),
  `polyVec_coeff_lt/ge`, `polyVec_injective_on`, `evalC_polyVec`.
- **브리지** `delta_exp_eq_sinSum` / `delta_eq_sinSum`:
  `Delta (exp(φi)·s) (polyVec x) (polyVec y) = sinSum φ x y s`
  where `sinSum φ x y s = ∑∑ x_k y_l s^{k+l} sin((k−l)φ)`.
- `resVal`(= E₀ = sinSum(π/2)), `jetCoeff`(= D), `resPoly`, `Rpoly`:
  `resVal_eq_mul : resVal x y s = s * (Rpoly x y).eval (s^2)`,
  `Rpoly_natDegree_le : (Rpoly x y).natDegree ≤ d − 2`,
  `Rpoly_coeff : (Rpoly x y).coeff n = (resPoly x y).coeff (2n+1)` (연속성용).
- **균등 1차 전개** `sinSum_first_order` (hd : 1 ≤ d):
  |coeffs| ≤ 1, |s| ≤ d, |δ|·d ≤ 1 ⟹
  `|sinSum (π/2 − δ) x y s − resVal x y s + δ * jetCoeff x y s| ≤ d^{2d+2}·δ²`.
  (즉 val(π/2−δ) = E₀ − δ·D + O(δ²). 부호 주의: **+δ·D를 더해서** 작아진다.)
- 초등 부등식: `abs_cos_sub_one_le : |cos u − 1| ≤ u²/2`,
  `abs_sin_sub_self_le (|u| ≤ 1) : |sin u − u| ≤ u²/2`, `sin_shift_bound`.
- **evalC 도구상자**(전부 public): `evalC_mul/add/sub/X/comp/comp_neg_X/
  comp_X_sq/ofReal/zero_poly`, `im_ofReal_mul_exp`, `conj_exp_ofReal_mul_I`,
  `exp_pi_div_two_mul_I : exp((π/2)i) = I`.
- `eq_zero_of_forall_evalC_I_mul : (∀ s:ℝ, evalC (I·s) P = 0) → P = 0`
  (무한근; 캠페인 B에서도 재사용).
- `resVal_eq_delta_I : resVal x y s = Delta (I·s) (polyVec x) (polyVec y)`;
  `halfTurn_of_resVal_zero : (∀s, resVal = 0) → U·V∘(−X) = U∘(−X)·V`.
- `exists_even_odd_split : p = pe(X²) + X·po(X²)` (차수 장부 포함),
  `exists_norm_poly (hp ≠ 0) : ∃ N, N ≠ 0 ∧ deg N ≤ deg hp ∧ (0≤t → 0≤N(t))
   ∧ ∀ s, N.eval (s²) = normSq (evalC (I·s) hp)`.
- **`kernel_data`**: 독립쌍 + (∀s, resVal x y s = 0) ⟹
  ∃ hp E F N: 인수분해 2식(polyVec x = hp·E∘X², …), `IsCoprime E F`,
  `LinearIndependent ℝ ![E,F]`, `deg hp + 2·max(deg E, deg F) ≤ d−1`,
  N의 4속성.

### EvenEscape.lean (소비자 계약 — 변경 금지)

- **`escape_algebraic`** (커스텀 공리 0): 서명 —
  `(d hd hev) (b k : ℕ) (N E F Rt : Polynomial ℝ)
   (hbk : b + 2k ≤ d−1) (hNne : N ≠ 0) (hNdeg : N.natDegree ≤ b)
   (hNnn : ∀ x ≥ 0, 0 ≤ N.eval x) (hE : E.natDegree ≤ k) (hF) (hcop) (hlin)
   (hRt : Rt.natDegree ≤ d−2)
   (hjet : ∀ m : ℕ, 1 ≤ m → m ≤ d−3 →
     (m·Rt(m²) + 2m²·N(m²)·(wronskian E F)(−m²) = 0)
     ∧ (−m·Rt(m²) + 2m²·N(m²)·(wronskian E F)(−m²) = 0)) : False`.
  주의: `Polynomial.wronskian E F = E·F′ − E′·F` (mathlib) = **−G**,
  G := E′F − EF′ (논문 방향).
- `zeta (c : ℝ) : ℂ = ⟨c, √(1−c²)⟩`, `zeta_im_pos`, `escapePattern d`
  (음수 −1..−(d−1), 양수 1..d−3; `escapePattern_ne_zero/_injective`),
  `escapePoint_im_ne_zero`, `escapePoint_distinct`.

### 그 외

- ZeroFlip: `halfTurn_kernel`, `coeff_comp_neg_X`,
  `exists_comp_sq_of_comp_neg_eq_self`, `evalC_conj`(public),
  `delta_eq_zero_forall_dependent`, `deltaC_eq_zero_forall_dependent`,
  비주기성 도구 `eq_C_of_nonzero_period`·`constant_of_opposite_taylor`(private —
  캠페인 B에서 필요하면 public 전환 가능, DEVIATIONS에 기록).
- Doubling: **`delta_sq_factor`**(public으로 전환됨):
  `Delta z (hp·E∘X²) (hp·F∘X²) = normSq (evalC z hp) · Delta (z²) E F` —
  **L5의 첫 재료가 이미 증명돼 있다.**
- Classification: 삭제 대상 `ax_escape_extraction`(서명 §5에 재록),
  소비자 `even_escape_separator`(공리 호출 1곳만 정리 호출로 교체하면 됨).
- Frame/Parity/SpinorArithmetic: 이 캠페인에서 손대지 않는다.

## §3. 캠페인 A — L5: jet 항등식 (부호 최종 확정본; 재유도 불필요)

**목표 정리** (Extraction.lean에 추가):
```
theorem jet_identity {d : ℕ} (x y : Fin d → ℝ)
    (hx : ∀ k, |x k| ≤ 1) (hy : ∀ l, |y l| ≤ 1)
    (hp E F N : Polynomial ℝ)
    (hfx : polyVec x = hp * E.comp (Polynomial.X ^ 2))
    (hfy : polyVec y = hp * F.comp (Polynomial.X ^ 2))
    (hNval : ∀ s : ℝ, N.eval (s ^ 2) = Complex.normSq (evalC (Complex.I * s) hp))
    (s : ℝ) :
    jetCoeff x y s
      = -2 * s ^ 2 * N.eval (s ^ 2)
        * (Polynomial.derivative E * F - E * Polynomial.derivative F).eval (-(s ^ 2))
```
(우변의 마지막 인자는 G := E′F − EF′; `= −(wronskian E F)`.)

**유도 (완결)** — 고정 (x, y, s); 편의상 U := polyVec x 등:

1. **E₀ 자동 소멸**: Delta at 실수점은 0
   (보조정리 `delta_ofReal_zero : Delta ((r:ℝ):ℂ) U V = 0` — `evalC_ofReal`
   두 번 + 실수곱의 im = 0; conj(↑r) = ↑r). `delta_sq_factor`로
   `resVal x y s = Delta (I·s) U V = normSq(evalC (I·s) hp) · Delta ((I·s)²) E F`
   이고 (I·s)² = ↑(−s²) 실수 ⟹ **resVal ≡ 0** (별도 가정 불필요).
2. **val의 두 전개**: val(δ) := sinSum (π/2 − δ) x y s.
   - (i) `sinSum_first_order` + 1 ⟹ |val(δ) + δ·D| ≤ K₁δ², K₁ := d^{2d+2},
     D := jetCoeff x y s. (0 < δ, |δ|·d ≤ 1 구간.)
   - (ii) 브리지 + `delta_sq_factor`(z := exp((π/2−δ)i)·s):
     val(δ) = A(δ)·B(δ), A(δ) := normSq(evalC (exp((π/2−δ)i)·s) hp),
     B(δ) := Delta (exp((π−2δ)i)·↑(s²)) E F
     (z² = exp(2(π/2−δ)i)·s²; ↑(s²) 캐스트 정리 필요: (↑s)² = ↑(s²)).
3. **B의 전개**: E, F를 좌표벡터로 (xE := fun i : Fin d => E.coeff i — deg E
   ≤ (d−1)/2 < d ⟹ `polyVec xE = E`; 보조정리 `polyVec_coeff_of_natDegree_lt`
   방향 왕복 필요: p.natDegree < d → polyVec (fun i => p.coeff i) = p —
   ext + polyVec_coeff_lt/ge로 신규 작성). 그러면
   `B(δ) = sinSum (π − 2δ) xE xF (s²)` (브리지를 φ := π−2δ로 적용).
   per-term: sin((a−b)(π−2δ)) = sin((a−b)π)cos(2(a−b)δ) − cos((a−b)π)sin(2(a−b)δ)
   = **−(−1)^{a−b}·sin(2(a−b)δ)** (`Real.sin_int_mul_pi`,
   `Real.cos_int_mul_pi : cos(n·π) = (−1)^n`, n : ℤ — 캐스트는
   `sin_half_pi_mul_eq_zero_of_even`의 패턴을 복제).
   ⟹ |B(δ) − δ·L_B| ≤ K₂δ² with
   **L_B := ∑∑ E_aF_b (s²)^{a+b} · (−1)^{a−b+1} · 2(a−b)**
   (per-term: |sin(2mδ) − 2mδ| ≤ (2mδ)²/2 — `abs_sin_sub_self_le`; K₂는
   E,F 계수 절댓값 합으로 명시; |2mδ| ≤ 1 되도록 δ 구간 제한).
   또한 |B(δ)| ≤ |δ|·(|L_B| + K₂|δ|) — 뒤의 곱 전개에 필요.
4. **L_B의 폐형** (재색인 항등식; 신규 보조정리):
   `L_B = 2·t·G.eval(−t)`, t := s², G := E′F − EF′.
   증명: `Polynomial.derivative` 전개(E′ = Σ_a a·E_a X^{a−1};
   `Polynomial.derivative_C_mul_X_pow` 계열 + `Finset.sum_mul_sum`) ⟹
   2t·G(−t) = 2·Σ_{a,b}(a−b)E_aF_b·(−1)^{a+b−1}·t^{a+b}; L_B의 항
   (−1)^{a−b+1}·2(a−b)·t^{a+b}와 (−1)^{a−b+1} = (−1)^{a+b−1} (지수차 2b−2 짝수)
   로 항별 일치. a+b = 0 항은 (a−b) = 0이라 안전; ℕ-뺄셈 a+b−1은
   해당 항 계수가 0이므로 케이스 처리.
5. **A의 Lipschitz** (신규 보조정리): |A(δ) − A(0)| ≤ K₃|δ|.
   경로: evalC(z_φ·s) hp = Σ_{a ≤ deg hp} hp_a·(z_φ·s)^a
   (`Polynomial.aeval_eq_sum_range` + map, 혹은 hp를 polyVec로 변환해
   `evalC_polyVec` 재사용 — **후자 권장**: xh := coeffs of hp, 단 deg hp ≤ d−1
   보장 필요 — kernel_data의 예산에서 deg hp ≤ d−1 ✓).
   ‖w(δ) − w(0)‖ ≤ Σ|hp_a| s^a·‖exp(ia(π/2−δ)) − exp(ia·π/2)‖ 그리고
   ‖exp(iθ)−exp(iθ′)‖² = (cosθ−cosθ′)² + (sinθ−sinθ′)² ≤ 2(θ−θ′)²
   (`Real.abs_sin_sub_sin_le`, cos-Lipschitz는 `Real.lipschitzWith_cos` ⟹
   `LipschitzWith.dist_le_mul` + `Real.dist_eq`).
   |normSq w − normSq w′| = |‖w‖²−‖w′‖²| ≤ (‖w‖+‖w′‖)·‖w−w′‖
   (`abs_norm_sub_norm_le`, `Complex.normSq_eq_norm_sq`? 이름은
   `Complex.normSq_eq_abs`/`Complex.sq_abs` 계열 — 컴파일로 확정);
   ‖w(δ)‖ ≤ M := Σ|hp_a|·|s|^a (‖exp(iθ)‖ = 1: `Complex.norm_exp_ofReal_mul_I`).
6. **곱과 계수 대조**: val(δ) = A(δ)B(δ) ⟹
   |val(δ) − δ·A(0)·L_B| ≤ |A(δ)−A(0)|·|B| + A(0)·|B − δL_B|
   ≤ K₃|δ|·|δ|(|L_B|+K₂|δ|) + A(0)K₂δ² =: K₄δ² (구간 |δ| ≤ δ₀ := 1/(2d)).
   (i)와 결합: |δ·(A(0)·L_B + D)| ≤ (K₁+K₄)δ² ∀ 0 < δ ≤ δ₀ ⟹
   **1차계수 유일성** (신규 초등 보조정리:
   `∀ δ ∈ (0, δ₀], |δ·c| ≤ Kδ² → c = 0` — by_contra 후
   δ := min(δ₀, |c|/(2K)) 대입; 극한 불필요):
   **D = −A(0)·L_B = −N(s²)·2s²·G(−s²)** (A(0) = N(s²)는 hNval + zeta... 주의:
   A(0) = normSq(evalC (exp((π/2)i)·s) hp) = normSq(evalC (I·s) hp)
   (`exp_pi_div_two_mul_I`) = N(s²) ✓). **QED.**

## §4. 캠페인 A — L6·L7: Vandermonde 정량 역 + 컴팩트 극한

### L6 (신규 보조정리 묶음)

```
lemma coeff_bound_of_values {d : ℕ} (hd : 4 ≤ d) :
    ∃ C > 0, ∀ (R : Polynomial ℝ), R.natDegree ≤ d - 2 →
      ∀ i : Fin (d-1), |R.eval ((((i:ℕ)+1 : ℕ) : ℝ)^2)| ≤ ε →  -- ε-형태보단
      -- 권장 형태: ‖계수벡터‖ ≤ C · max_i |R.eval((i+1)²)|
```
구현 조언: 행렬 `V : Matrix (Fin (d−1)) (Fin (d−1)) ℝ := fun i j =>
(((i:ℕ)+1)^2 : ℝ)^(j:ℕ)` = `Matrix.vandermonde (fun i => ((i+1):ℝ)^2)`;
`Matrix.det_vandermonde` = ∏_{i<j}(x_j − x_i) ≠ 0 (노드 (i+1)² 순증가).
가역 ⟹ `Matrix.toLin'`/`Matrix.mulVecLin`의 `LinearEquiv`
(`Matrix.toLinearEquiv'`? 이름은 컴파일로: det ≠ 0 ⟹ `IsUnit V.det` ⟹
`Matrix.nonsingInvUnit`/`Matrix.toLinearEquiv`). 유한차원 ⟹ 연속
(`LinearMap.continuous_of_finiteDimensional`) ⟹ opNorm C 존재
(`ContinuousLinearMap.le_opNorm`). 좌표계: R ↦ (fun j => R.coeff j) ∈
Fin (d−1) → ℝ; eval = mulVec 관계 보조정리(`Polynomial.eval_eq_sum_range` +
natDegree ≤ d−2 < d−1).

### L7 (신규 보조정리 묶음)

1. `delta_transform` : Δ_z(aU+bV, cU+eV) = (ae−bc)·Δ_z(U,V) —
   Delta의 ℝ-쌍선형(evalC_add/mul + `Complex.add_im` 등) + 교대성
   (`Delta z U U = 0`: evalC_conj로 w·conj w 실수) ⟹ 4항 전개.
2. 2-벡터 Gram–Schmidt (좌표공간 `Fin d → ℝ`, 내적 Σx_iy_i 직접 정의 권장 —
   EuclideanSpace 인스턴스 마찰 회피):
   `gs : (x y) → (x' y')` with ‖x'‖=‖y'‖=1, ⟪x',y'⟫=0, 그리고
   (x',y') = (α·x, β·x + γ·y) 꼴 (α,γ ≠ 0) ⟹ `delta_transform`으로
   방정식 보존 + `polyVec` 독립성 왕복. 분모 ≠ 0 ⟸ 독립성.
   좌표 상한: |x' k| ≤ ‖x'‖ = 1 (Σ 제곱 ≥ 항).
3. 컴팩트: K := {(x,y) : ‖x‖=1 ∧ ‖y‖=1 ∧ ⟪x,y⟫=0} ⊆ (Fin d → ℝ)² —
   닫힘(연속함수 등위집합) + 유계 ⟹ `IsCompact`
   (`Metric.isCompact_of_isClosed_isBounded`? 유한차원 Pi—`isCompact_closedBall`
   + `IsCompact.of_isClosed_subset`). 추출: `IsCompact.tendsto_subseq`
   (Topology/Sequences; `∃ a ∈ s, ∃ φ, StrictMono φ ∧ Tendsto (x∘φ) atTop (𝓝 a)`).
4. 수열 구성: hfail(ε := 1/(j+1))로 (c_j, U_j, V_j); δ_j := π/2 − arccos c_j
   (`Real.cos_arccos`(−1≤c≤1), `Real.sin_arccos`, `Real.continuous_arccos`;
   신규: `zeta_eq_exp : 0 ≤ c → c ≤ 1 → zeta c = exp(arccos c · i)` —
   re/im 대조). c_j → 0 ⟹ arccos c_j → arccos 0 = π/2 (`Real.arccos_zero`)
   ⟹ δ_j → 0, δ_j > 0 (c_j < 1... c_j > 0 ⟹ arccos c_j < π/2 ✓).
5. 극한 연쇄 (모든 함수는 좌표 다항식 ⟹ `Continuous`; `Finset.sum` 연속성):
   - val_j := sinSum(π/2 − δ_j)(pair_j)(s) = 0 (hfail의 Δ-소멸 + 브리지 +
     `zeta_eq_exp`; s := escapePattern 값들 — **주의**: hfail의 점은
     `zeta c * escapePattern d j`, 브리지의 점은 `exp(φi)·s` — zeta_eq_exp로 동일시).
   - (i)식 ⟹ |E₀(pair_j)(s)| ≤ δ_j(|D(pair_j)(s)| + K₁δ_j); D는 pair-연속 +
     K-컴팩트 ⟹ 유계 ⟹ |E₀(pair_j)(s)| ≤ C₀δ_j.
   - s := −(i+1) (i : Fin (d−1); 전부 패턴에 있음) ⟹
     |R_j.eval((i+1)²)| ≤ C₀δ_j (resVal_eq_mul; |−(i+1)| ≥ 1로 나눔) ⟹
     L6 ⟹ ‖R_j 계수‖ ≤ C₂δ_j ⟹ T_j := δ_j⁻¹·(R_j 계수) ∈ closedBall(0, C₂)
     ⟹ 둘째 추출 T_{j'} → T∞; R̃ := Σ T∞ i · X^i (deg ≤ d−2).
   - pair 추출: (pair_j) ⊆ K ⟹ pair_{j''} → (x∞, y∞) ∈ K (독립 ✓ —
     직교정규 ⟹ polyVec 독립: 신규 소보조정리).
   - 극한 등식 (각 s ∈ 패턴): 0 = val_j/δ_j = s·(T_j-eval)(s²)·… →
     **s·R̃(s²) = D(x∞,y∞)(s)** (jetCoeff 연속성 + Rem/δ_j → 0).
   - E₀(x∞,y∞)(s) = 0 ∀ s ∈ ℝ: |E₀(pair_j)(s)| ≤ C(s)·δ_j → 0 + 연속성
     (임의 실수 s에서; C(s)는 s-의존 허용). ⟹ `halfTurn_of_resVal_zero` ⟹
     `kernel_data` (독립성 ✓) ⟹ (hp, E, F, N).
6. **조립 열쇠 (부호·소멸)**: L5의 jet_identity ⟹
   D(x∞,y∞)(s) = −2s²N(s²)G(−s²) (∀ s). 극한 등식을 s = +m과 s = −m
   (m = 1..d−3; 둘 다 패턴에 있음)에 적용:
   m·R̃(m²) = D(m) = −2m²NG(−m²), −m·R̃(m²) = D(−m) = −2m²NG(−m²)
   (D는 위 폐형으로 s-짝함수). 두 식을 더하고/빼면:
   **R̃(m²) = 0 그리고 N(m²)·G(−m²) = 0** (m ≥ 1 ⟹ m ≠ 0).
   따라서 `escape_algebraic`의 hjet은 **Rt := R̃로 양쪽 다 각 항이 0**이 되어
   성립 (wronskian E F = −G ⟹ 2m²·N·(wronskian E F)(−m²) = −2m²NG(−m²) = 0).

## §5. 캠페인 A — L8: 조립·삭제·재배선

1. Extraction.lean 말미에 최종 정리 — **서명은 공리와 축자 동일**:
```
theorem escape_extraction (d : ℕ) (hd : 4 ≤ d) (hev : Even d)
    (hfail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1 ∧
      ∃ U V : Polynomial ℝ, U.natDegree ≤ d - 1 ∧ V.natDegree ≤ d - 1 ∧
        LinearIndependent ℝ ![U, V] ∧
        ∀ j, Delta ((zeta c) * (escapePattern d j : ℂ)) U V = 0) :
    ∃ (b k : ℕ) (N E F Rt : Polynomial ℝ), … (Classification.lean의
      ax_escape_extraction 결론 블록을 그대로 복사) …
```
   내부: §4의 파이프라인. b := hp.natDegree, k := max (deg E) (deg F).
   (U,V) → 좌표 → GS 직교화(방정식 보존; polyVec 왕복은
   `polyVec_coeff_of_natDegree_lt` 신규 보조정리).
2. Classification.lean: `axiom ax_escape_extraction …` 블록 삭제;
   `even_escape_separator` 증명의 `ax_escape_extraction d hd hev hfail` →
   `escape_extraction d hd hev hfail` (한 곳). doc-string을 "정리로 대체됨
   (캠페인 A)"로 갱신. 헤더의 tier 설명에서 analytic 항목 제거.
3. audit.sh: `expected_axioms`에서 `ax_escape_extraction` 제거(3개);
   `audit_theorem` 기대집합에서 해당 이름 제거
   (classification: parity+strong; separator_existence: +odd_catalan;
   even_escape_separator: **기대 공리 없음** — 인자 없이 호출);
   `escape_extraction`을 공리-0 검사 목록에 추가.
4. AxiomAudit.lean: `#print axioms PhaseRetrieval.escape_extraction` 추가.
5. 문서: AXIOMS.md(행 삭제 + v1.2 변경 요약), DEVIATIONS.md(교체 기록),
   README.md, LEAN_HANDOFF.md §8. **논문(paper/)은 건드리지 말 것** —
   메인 라인(claude-code)이 반영한다.
6. `lake build` + `bash audit.sh` PASS 확인 후 커밋.

## §6. 캠페인 B — `ax_strong_completion` 소거

목표 정리 (서명 축자):
`theorem strong_completion (n) (hn : 2 ≤ n) (Z) (hZ : IsSeparator n Z) :
  ∃ Z', IsStrongSeparator n Z'`.

### SC-1. 분리자 열림성

`separator_open : IsSeparator n Z → ∃ ε > 0, ∀ Z', (∀ j, ‖Z' j − Z j‖ < ε) →
 (부수조건 서로다름·비켤레·비실 포함) → IsSeparator n Z'`.
증명: 귀류 — Z'_m → Z 실패열이면 각 m의 위반쌍 (U_m, V_m)을 직교정규화
(L7의 GS 재사용) ⟹ K-컴팩트 추출 ⟹ 극한쌍이 Z의 분리자성 위반.
(L7 기계 재사용; Delta의 (z, 계수) 결합 연속성 필요 — evalC를 좌표 합으로.)

### SC-2. 선 witness (전 하위계 동시 공집합)

`line_strong : 0 < c → c < 1 → ∀ k, 1 ≤ k → k < n → ∀ (σ : Fin (2k−1) → ℝ),
 (σ 양수·서로다름) → ∀ U V : Polynomial ℂ, natDegree ≤ k →
 (∀ j, DeltaC (zeta c · σ j) U V = 0) → ¬ LinearIndependent ℂ ![U, V]`.
증명 설계:
- `Wline (ζ) (U V) : Polynomial ℂ` := (여기서 ζ := zeta c) —
  `U.comp(C ζ · X) * V.comp(C ζ̄ · X) − U.comp(C ζ̄ · X) * V.comp(C ζ · X)`;
  값: Wline.eval t = 2i·DeltaC(ζt)(U,V)-류 (DeltaC 정의 대조; DeltaC z U V =
  U(z)V(z̄) − U(z̄)V(z), z̄ := conj z — 여기서 실 t에 대해 (ζt)‾ = ζ̄t).
- 차수: natDegree Wline ≤ 2k, 최고항 (a=b=k) 소거 ⟹ ≤ 2k−1;
  Wline.eval 0 = 0. 2k−1개 서로 다른 양의 근 + 근 0 ⟹ 근 2k개 > 차수 ⟹
  Wline = 0.
- **복소 비공명 line-BPF** (신규; 캠페인 B의 수학적 핵심):
  `Wline = 0 → ζ² 비실(0<c<1이면 im(ζ²) = 2c·√(1−c²) > 0) → ¬LinIndep`.
  증명 아이디어(논문 Appendix A, Lemma `lem:linebpf`): U(ζt)V(ζ̄t) =
  U(ζ̄t)V(ζt) (다항식 항등) ⟹ t ↦ ζt 치환 반복으로
  U(ζ²t)V(t)·(…) 관계 ⟹ 근집합이 ζ² 곱으로 불변 ⟹ |ζ²| = 1 &
  비실 ⟹ 무한 궤도 ⟹ U, V는 단항식·상수 배 관계로 붕괴.
  구현: ZeroFlip의 `eq_C_of_nonzero_period`/`constant_of_opposite_taylor`
  (private — public 전환 후 재사용, DEVIATIONS 기록)와
  `deltaC_eq_zero_forall_dependent`의 증명 내부 구조를 먼저 정독하라 —
  같은 기계가 쓰였을 가능성이 높다. **여기가 캠페인 B에서 유일하게
  증명 발명이 필요한 지점**; 논문 Appendix A(Thm `thm:oneline` 증명,
  base-point 보조정리)가 산문 원본이다.
- witness 구성: Z¹ := (zeta c)·τ_j, τ_j 서로 다른 양수 2n−2개 (예: j+1).
  모든 (k, I): I의 점들은 선 위 2k−1점 ⟹ `line_strong` ⟹ 공집합 ✓.
  (Z¹이 분리자일 필요는 **없다** — witness는 강조건 쪽만 담당.)

### SC-3. decoupled 경로 + Macaulay 소거 (선형대수만)

- 좌표: Np := Nat.choose (k+1) 2 … 대신 **쌍-좌표가 단순**: p : Fin (k+1) ×
  Fin (k+1) → ℂ를 반대칭 좌표로 쓰지 말고, Plücker 대신 **(U,V) 좌표 자체**로
  사영화하는 편이 Lean에서 훨씬 싸다: 미지수 = (U, V)의 계수 2(k+1)개,
  동차조건 = 스칼라 (U,V) ↦ (aU+bV, cU+eV) 불변이 아니라서… → **권장 정식화**:
  변수 w : Fin (2(k+1)) → ℂ (U ⊕ V 계수), 시스템 =
  {DeltaCC-형식 (아래) = 0} ∪ {독립성 부정 대신}: 사영 공집합 증명 대상은
  "비자명 해 없음"이 아니라 "**모든 해가 종속쌍**"이므로 그대로는 사영
  공집합이 아니다! **교정**: 종속쌍은 언제나 해가 된다(전 형식 소멸? 아님 —
  DeltaCC(z,w)(U,V)는 종속쌍에서 0 ✓ 쌍선형·교대성). 따라서 사영 언어로는
  "해집합 = 종속 궤적(Segre-형 닫힌 집합)" ⟹ 공집합 논법을 그대로 못 쓴다.
  **해결(Plücker로 복귀)**: 미지수 p_{ab} (a < b ≤ k), 선형계
  M(u)·p = 0 (DeltaCC는 p의 선형형식 ✓) + Plücker 2차식들, 사영 공집합 ⟺
  독립쌍 해 없음 ✓ (p ↔ 평면 일대일; 종속쌍 ⟺ p = 0). k ≤ 4까지는
  Plücker 관계가 적고(k=2: 0개, k=3: 1개, k=4: 5개), **일반 k**는
  Gr(2, k+1) 관계 p_{ab}p_{ce} − p_{ac}p_{be} + p_{ae}p_{bc} = 0 전 조합.
  mathlib에 Grassmannian/Plücker가 없으므로 "p 분해가능 ⟺ 관계식" 은
  **자체 증명 필요**(방향 하나만: 관계 만족 ∧ p ≠ 0 ⟹ 분해가능 —
  고전 구성: 최대 좌표 p_{a₀b₀} ≠ 0로 U := Σ p_{a b₀}-열, V := Σ p_{a₀ b}-열;
  ~150줄 추정). 반대 방향(분해 ⟹ 관계)은 전개 계산.
- DeltaCC (decoupled): `DeltaCC (z w : ℂ) (U V) := U(z)V(w) − U(w)V(z)`;
  실 u에서 w_j(u) = conj (z_j(u))이면 DeltaCC = DeltaC ✓. 경로:
  z_j(u) := (1−u)·Z⁰_j + u·Z¹_j, w_j(u) := (1−u)·conj(Z⁰_j) + u·conj(Z¹_j).
- 이데알 I(u) ⊆ MvPolynomial (Fin Np) ℂ := span {선형형식 rows} ∪ {Plücker}.
  **차수-D 조각 사상**: Φ_D(u) : (rows × mon_{D−1}) ⊕ (plü × mon_{D−2}) →
  mon_D (mon_e := 차수 e 단항식 계수공간; 전부 유한 Finset — 
  `MvPolynomial.restrictDegree`? API 마찰 시 직접 `Finset (Fin Np →₀ ℕ)`
  필터로 구성). 성분은 u-다항식 (rows의 계수가 z_j(u), w_j(u)의 다항식).
- u = 1에서: SC-2 공집합 + **아핀 Nullstellensatz**
  (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, ℂ = 대수적으로 닫힘):
  zeroLocus I(1) ⊆ {0} ⟹ 각 좌표함수 X_i ∈ radical ⟹ X_i^{D_i} ∈ I(1)
  ⟹ D := max D_i + (동차 재배열: I(1) 동차 이데알 ⟹ 동차성분 분리로
  X_i^{D}가 차수-D 조각의 상에 속함) ⟹ **Φ_D(1) 전사**.
- 전사 ⟹ 정방 소행렬식 ≠ 0 at u=1 ⟹ 그 소행렬식 det(u)는 u-다항식 ≢ 0 ⟹
  근 유한 ⟹ cofinite u에서 Φ_D(u) 전사 ⟹ 그 u에서 사영 공집합:
  p ≠ 0 해가 있다면 p_i ≠ 0인 좌표의 X_i^D ∈ I(u)를 p에서 평가 —
  좌변 p_i^D ≠ 0, 우변 0 (생성원들이 p에서 소멸) ⟹ 모순.
- **honest ⟸ decoupled**: 실 u에서 honest 해는 decoupled 해 ⟹ decoupled
  공집합 ⟹ honest 공집합 ✓.

### SC-4. 조립

Z⁰ := 주어진 분리자. 유한 족 {(k, I)} 각각에 det_{k,I}(u) ≢ 0 ⟹ 나쁜 u
유한 합집합 ⟹ ∃ u* ∈ (0, ε_open) 좋음 (ε_open: SC-1의 열림 반경과 경로
연속성으로 Z(u*)가 분리자이도록; 부수조건 — 서로다름·비켤레·비실 — 은
Z⁰에서 열린 조건이므로 u 작게). Z' := Z(u*) ⟹ IsStrongSeparator ✓.
그 후 §5와 동일한 재배선(공리 삭제, audit 2개, 문서, 커밋).

### 리스크와 폴백 마일스톤

- 최고 리스크: SC-3의 MvPolynomial 차수-조각 API와 Plücker 분해성(일반 k).
- **부분 마일스톤(그 자체로 커밋 가치)**: SC-2까지 완료되면, 짝수 d 존재성은
  분리자→선-강분리자 경로로 재배선해 **완전 무공리**가 된다(문서화 후 커밋).
- 막히면: 이 문서에 스톨 지점·시도 로그를 남기고 다음 항목으로. 절대로
  sorry 커밋으로 우회하지 말 것.

## §7. 불변 규칙 (머지 게이트)

1. **statement 충실성**: Defs.lean의 정의(`IsSeparator`·`IsStrongSeparator`·
   `Delta`·`DeltaC`·`PR`)와 기존 정리 서명은 절대 변경 금지. 불가피한 약화는
   DEVIATIONS.md에 기록 후 진행.
2. sorry/admit/native_decide/새 axiom 금지 — 커밋 단위로도.
3. 각 스테이지: `lake build` GREEN → (전체 배터리는 스테이지 말) →
   커밋(메시지에 스테이지 번호) → 이 문서 상태표 갱신.
4. 기존 파일 수정 범위: Extraction.lean(주 작업장), Classification.lean
   (공리 삭제·호출 교체만), audit.sh/AxiomAudit(L8·SC-4 시점만),
   ZeroFlip(private→public 전환만; 증명 변경 금지), 신규 파일
   StrongCompletion.lean 권장. **그 외 파일·paper/·등재부(CONVENTION.md)는
   건드리지 않는다.**
5. mathlib 이름이 문서와 다르면(버전 차) grep으로 현지 확인 —
   `.lake/packages/mathlib/Mathlib/` 검색이 1차 수단.

## §8. 수용 기준 (완료 판정)

- [ ] A 완료: `axiom ax_escape_extraction` 부재; audit whitelist 3;
  `even_escape_separator` 의존 = mathlib 3종만;
  `classification` 의존 = {strong_completion, parity_kernel} + 3종.
- [ ] B 완료: `axiom ax_strong_completion` 부재; whitelist 2;
  `classification` 의존 = {parity_kernel} + 3종;
  `separator_existence` 의존 = {parity_kernel?, odd_catalan…} — 정확히:
  {odd_catalan_real_section} + 3종( parity는 separator쪽 아님 — 실행 후
  `#print axioms` 실측으로 기대집합 갱신).
- [ ] `bash audit.sh` 전체 PASS + `audit-logs/` 보존, 커밋·푸시 완료.

## 상태표 (갱신하며 진행)

| 단계 | 상태 | 커밋 |
|---|---|---|
| L1–L2 (전개·잉여) | 완료 | c687df1 |
| L3–L4 (kernel·N_h) | 완료 | c687df1 |
| L5 (jet 항등식) | 완료 (codex JetIdentity.lean; ε-δ 대신 도함수 유일성) | ef62c95 |
| L6 (Vandermonde) | 완료 (Lagrange 명시 상수판, VandermondeBound.lean) | ef62c95 |
| L7 (컴팩트 극한) | 완료 (2차 추출 포함, ExtractionLimit.lean) | ef62c95 |
| L8 (조립·공리 삭제) | 완료 — `escape_extraction` 정리화, 공리 삭제 | ef62c95 |
| SC-1 (열림성) | 완료 (SeparatorOpen.lean) | 1e14be5 |
| SC-2 (선 witness) | 완료 (LineBPF.lean; **서명 교정** — §6의 비실-만 가설은 반례로 거짓, 논문 가설(비멱근)로 정정. DEVIATIONS 참조) | 1e14be5 |
| SC-3 (Macaulay) | 완료 (PluckerDecomp + PolyMatrixSurj + MvSliceMatrix) | af8e061 |
| SC-4 (조립·삭제) | 완료 — `strong_completion` 정리화, 공리 삭제 | (본 커밋) |

**캠페인 A·B 완결 (2026-08-03).** 종료 상태 §0 달성 — 커널 실측:
`classification` = {parity} + mathlib 3종, `separator_existence` =
{odd_catalan} + 3종, `even_escape_separator`·`propagation`·
`escape_extraction`·`strong_completion` = 3종만. §8 수용 기준 전 항목 충족,
`bash audit.sh` PASS.
