# AXIOMS.md — v2.0 assumption whitelist와 인증 근거

> 원칙: **assumption = 현재 Lean trust boundary 밖에 둔 명제.**
>
> **v2.0 (형식화 캠페인 A·B 완결): 프로젝트-내부 assumption이 0개가 되었다.**
> 남은 assumption은 정확히 두 개, 모두 **[문헌 패키지]** — 출판 문헌의
> 정리(들)를 가설 전부와 함께 포장한 것으로, 사용 지점에서 Lean 증명이
> 적용 조건(홀짝·차원·서로소·컴팩트)을 방출해야 하도록 서술한다.
>
> 소거 이력:
> - `ax_escape_extraction` (프로젝트 내부, 해석; v1.1) → **정리**
>   `escape_extraction` (ExtractionLimit.lean, 캠페인 A): Stiefel 컴팩트
>   추출·균등 1차 전개·Lagrange 계수 유계·2차 부분열·패턴 점 극한
>   jet-관계를 전부 기계증명. 논문 Theorem `thm:evenescape`는 이제
>   `even_escape_separator`로 **끝까지 무공리** 기계검증된다.
> - `ax_strong_completion` (프로젝트 내부, 기하) → **정리**
>   `strong_completion` (StrongCompletion.lean, 캠페인 B): 비공명 witness
>   선(`lineWitnessPoint`, line-BPF)·Plücker 분해성·Macaulay 조각 소거
>   (`ParamSystem.cofinite_sol_trivial`)·분리자 성질의 컴팩트 지속성으로
>   증명. 논문 증명(incidence 차원셈)과 다른 구성적 경로지만 **문장은
>   등재부의 것 그대로**다 (약한 따름형; DEVIATIONS D3 유지).

merge 게이트: 프로젝트가 선언하는 커스텀 assumption은 아래 2개뿐이어야 하고, 각
`#print axioms` 출력은 이 목록의 부분집합 + mathlib 표준 3종(`propext`,
`Classical.choice`, `Quot.sound`)이어야 한다. 커널 실측 (2026-08-03):
`classification`은 `ax_parity_kernel`만, `separator_existence`는
`ax_odd_catalan_real_section`만 사용한다. `even_escape_separator`·
`propagation`·`escape_extraction`·`strong_completion`·`line_bpf`·
`plucker_decompose`·`escape_algebraic`와 산술 코어 전체는 커스텀 assumption
0개에 의존한다(`audit.sh`가 자동 판정). `native_decide` 금지. 새 assumption은
이 문서 개정 합의 후에만.

## 분류 사슬 (Classification.lean)

| assumption | tier | 원천 | 프로젝트 인증 근거 |
|---|---|---|---|
| `ax_odd_catalan_real_section` | 문헌 패키지 + 논문 특수화 | ① Plücker 차수 `deg Gr(2,n+1)=C_{n−1}` (고전 Schubert) ② split real structure의 홀수차 실 절단 원리 — **논문 Lemma `lem:oddreal`의 자족 증명** (임의 antiholomorphic involution 금지: ℂP¹ 사원수 반례) ③ `Δ_z`가 Plücker 실 선형형식이라는 특수화(논문 §2 직접 계산) | `theory/PARITY_2Q1_LOWER_BOUND.md` Lemma D; 등재 T7 경로 |
| ~~`ax_escape_extraction`~~ | ~~프로젝트 내부 (해석)~~ → **정리로 소거** | 캠페인 A: `escape_extraction` (ExtractionLimit.lean) + 하위 계층 JetIdentity·VandermondeBound·Orthonormalization·StiefelCompact·FailureSequence·ExtractionContinuity·ExtractionAssembly | `#print axioms` = mathlib 3종만. 논문 `thm:evenescape`가 `even_escape_separator`로 무공리 기계검증 |
| ~~`ax_strong_completion`~~ | ~~프로젝트 내부 (기하)~~ → **정리로 소거** | 캠페인 B: `strong_completion` (StrongCompletion.lean) + LineBPF·PluckerDecomp·SeparatorOpen·PolyMatrixSurj·MvSliceMatrix. 논문과 다른 구성적 증명 경로(비공명 선 + Macaulay 소거)로 **같은 문장**을 인증 (DEVIATIONS D3의 약한 따름형 유지) | `#print axioms` = mathlib 3종만 |
| `ax_parity_kernel` | 문헌 패키지 + 논문 극한 논증 | ① rank-2 Hermitian kernel 판정 (CEHV Prop 3.1) ② dyadic 하한 경로 (CEHV Prop 5.4/Lemma 5.5) ③ 고전 행렬식 차수 공식 ④ 비일반 절단 극한 처리(논문 Lemma `lem:oddreal`의 섭동+콤팩트성) | Δ_d 상수 5건 교차(20·1764·19404·226512·2760615) + T7 등재 검증 경로 |

가설 게이트가 우리 증명 의무인 지점:
- `ax_odd_catalan_real_section`의 `Odd (catalan (n−1))` ← **우리가 증명**하는
  `catalan_odd_iff_pow2` (Kummer)로만 발동.
- `ax_parity_kernel`의 `Odd (detDegree d)` ← **우리가 증명**하는 `detDegree_odd_iff`.

## Review-facing assumption inventory (English)

This package is a **conditional formalization over exactly two classical
inputs**: Lean checks every deduction from the following two published
literature packages, but does not prove these inputs.  Both former
project-internal assumptions (the analytic extraction and the strong
completion) are now theorems with empty custom-axiom footprint; the entire
even-dimensional existence pipeline is machine-checked outright.  Paper
references use stable LaTeX labels because displayed theorem numbers can
move between revisions.

1. `ax_odd_catalan_real_section` — [literature package + paper
   specialization]  For the split real structure induced by coefficientwise
   complex conjugation, an odd-degree complementary real section of the
   Plücker Grassmannian has a real point; specialized to the secant-form
   system and gated by oddness of the Catalan degree.  Three packaged
   inputs: the classical Plücker degree, the odd-degree real-section
   principle (paper Lemma `lem:oddreal`, self-contained proof there), and
   the linear-form specialization (paper §2).  Deliberately **not** a
   statement about arbitrary antiholomorphic involutions; the quaternionic
   real structure on `ℂP¹` is fixed-point-free.
2. `ax_parity_kernel` — [literature theorem package + paper limiting
   argument]  If the determinantal degree is odd, every family of at most
   `4d−5` measurements has a nonzero Hermitian rank-at-most-two kernel
   element, hence is not phase retrievable.  Packages the rank-2 kernel
   criterion (CEHV Prop. 3.1), the dyadic route (CEHV Prop. 5.4 /
   Lemma 5.5), the classical determinantal degree formula, and the
   non-generic-section limiting argument (paper Lemma `lem:oddreal`).
   Lean independently proves the degree parity/valuation that decides when
   this input applies.

The Wang--Xu lower bound (paper T10) is intentionally excluded from v1.  It
is not needed by the current classification assembly, and axiomatizing it
would expand the four-entry whitelist.

Discharged since v1.1 (both now theorems, custom-axiom-free):
- the analytic extraction (former `ax_escape_extraction`) — theorem
  `escape_extraction`, Campaign A;
- the strong completion (former `ax_strong_completion`) — theorem
  `strong_completion`, Campaign B, by a constructive route (non-resonant
  witness line + Plücker–Macaulay slice elimination + compactness
  persistence) certifying the registered statement.

NOT FORMALIZED anywhere in this package (paper must not claim otherwise):
the geometric and K-theoretic construction of the spinor obstruction
(paper §7.1–7.3) — of the spinor argument only the coefficient arithmetic
(Proposition `prop:integrality`, all `s`) is formalized, in
`SpinorArithmetic.lean`; the Wronski geometry of paper §8; and the
computational certificate pipeline of the appendices.

## T9 스피너 장애 — 3층 설계 (Layer 1–2는 로드맵이며 현재 패키지에 없음)

Section "spinor obstruction"(논문)·T9(등재부)의 형식화는 다음 3층으로 한다.
**현재 포함된 것은 Layer 0뿐이다** (008/review4 M1 정정: 이전 문구 "Layers 1–2
are axiomatized separately"는 오독 유발 — 그런 공리는 v1.1에 존재하지 않는다).

- **Layer 0 (공리 0개; v1 포함, `SpinorArithmetic.lean`)**: Θ_d 계수 산술 전체.
  짝수 `d≥4`에서 최고차 아래 계수는 모두 정수이고, 최고차의 분수부는
  `−(d−3)·C(2(d−2),d−2)/4`로 붕괴한다. 따라서 최고차 및 전체
  `j<d−1` 절단의 정수성은 각각 `binaryDigitSum (d−2) ≥ 2`, 즉 `d−2`가
  2의 거듭제곱이 아님과 동치다. 기존 `thetaTop_not_integral`은 이 exact iff의
  따름정리다. 파이썬 검증기(s≤12 사례)를 넘어 전 짝수 차수의 일반 정리.
- **Layer 1 (문헌 공리 인터페이스; v1.5 로드맵)**: K⁰(ℂPⁿ)=ℤ[μ]/(μ^{n+1}),
  ch 반스피너 공식, Σ(W_ℝ)=(det W)^{−1/2}Λ•W, Σ 곱셈성, Gysin 소멸, Whitney,
  w₂=c₁ mod 2, spin 유일성(H¹=0) — 각각 **가설 포함** 공리로 선언하고 적용
  사슬을 Lean 증명으로 방출.
- **Layer 2 (구성 기하; v1.5~v2 로드맵)**: 강도 사상 미분 계산의 구체 선형대수
  형식화 + "컴팩트 단사 immersion ⟹ 임베딩/normal 분해"만 교과서 공리로.

## 산술 항등식의 이중 접지

Layer 0·`Parity.lean`의 모든 상수는 파이썬 exact 검증기와 값이 교차된다:
`detDegree_values`(20·1764·19404·226512·2760615), `thetaCoeff_d4`(Θ₄=1−μ²/2),
Huang d=4 재현. Lean 정의가 프로젝트 정의와 어긋나면 이 pin 정리들이 먼저 깨진다.
008/review4의 독립 exact 재계산(§7)과도 전 값 일치(Δ_d 5건; Θ_d 최고차 9건 —
분모 2의 출현이 `d−2 = 2^s`와 정확히 일치).
