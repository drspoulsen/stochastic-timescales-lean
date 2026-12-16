import StochTimeScale.Chapter3
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 3.4 & Theorem 3.3: Curvature of `∂𝒮̃` at the Origin

This module formalizes **Lemma 3.4** and **Theorem 3.3** (Poulsen 2015, pp. 51–52),
incorporating the two dissertation errata corrections:
1. Positive neighborhood radius `1 / (2 * M)` (correcting the printed `-1 / (2 * M)`).
2. The factor of `1 / 2` in `h(x, y, m) = (1 / 2) * log ((1 + m * x)^2 + (m * y)^2)`,
   yielding `g_x(0, 0) = 𝔼[μ]`, `g_y(0, 0) = 0`, `g_xx(0, 0) = -𝔼[μ²]`,
   `g_yy(0, 0) = 𝔼[μ²]`, and `g_xy(0, 0) = g_yx(0, 0) = 0`.

Substituting these partial derivatives into Grey's implicit curvature formula
(**Theorem 3.3**) gives `κ = 𝔼[μ²] / 𝔼[μ]`, matching the curvature of the
osculating Hilger circle `ℋ_{𝔼[μ²]/𝔼[μ]}`.
-/

namespace StochTimeScale

open Filter MeasureTheory Topology

/-- Quadratic denominator `(1 + m * x)^2 + (m * y)^2 = ‖1 + m * (x + i y)‖^2`. -/
def logNormDenom (x y m : ℝ) : ℝ :=
  (1 + m * x) ^ 2 + (m * y) ^ 2

/-- Pointwise integrand `h(x, y, m) = (1 / 2) * log ((1 + m * x)^2 + (m * y)^2)`. -/
noncomputable def logNormIntegrand (x y m : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (logNormDenom x y m)

/-- First partial derivative `h_x(x, y, m)`. -/
noncomputable def logNormIntegrandDx (x y m : ℝ) : ℝ :=
  m * (1 + m * x) / logNormDenom x y m

/-- First partial derivative `h_y(x, y, m)`. -/
noncomputable def logNormIntegrandDy (x y m : ℝ) : ℝ :=
  m ^ 2 * y / logNormDenom x y m

/-- Second partial derivative `h_xx(x, y, m)`. -/
noncomputable def logNormIntegrandDxx (x y m : ℝ) : ℝ :=
  m ^ 2 * ((m * y) ^ 2 - (1 + m * x) ^ 2) / logNormDenom x y m ^ 2

/-- Second partial derivative `h_yy(x, y, m)`. -/
noncomputable def logNormIntegrandDyy (x y m : ℝ) : ℝ :=
  m ^ 2 * ((1 + m * x) ^ 2 - (m * y) ^ 2) / logNormDenom x y m ^ 2

/-- Mixed second partial derivative `h_xy(x, y, m) = h_yx(x, y, m)`. -/
noncomputable def logNormIntegrandDxy (x y m : ℝ) : ℝ :=
  -(2 * m ^ 3 * y * (1 + m * x)) / logNormDenom x y m ^ 2

/-- Implicit stability boundary function `g(x, y) = 𝔼[h(x, y, μ)]`. -/
noncomputable def implicitStabilityFn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Ω → ℝ) (x y : ℝ) : ℝ :=
  ∫ ω, logNormIntegrand x y (μ ω) ∂P

/-- Implicit curve curvature formula (**Theorem 3.3**, Grey; Poulsen 2015, p. 51). -/
noncomputable def implicitCurvature (gx gy gxx gxy gyy : ℝ) : ℝ :=
  (gxx * gy ^ 2 - 2 * gxy * gx * gy + gyy * gx ^ 2) /
    (gx ^ 2 + gy ^ 2) ^ (3 / 2 : ℝ)

section PointwiseBounds

/-- Membership in the open ball `B_{1/(2M)}(0, 0)` implies `|x| < 1/(2M)` and
`|y| < 1/(2M)`. -/
lemma abs_lt_of_mem_ball_origin {M x y : ℝ}
    (hmem : (x, y) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / (2 * M))) :
    |x| < 1 / (2 * M) ∧ |y| < 1 / (2 * M) := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem
  simpa [Real.dist_eq] using hmem

/-- On `|x| < 1 / (2 * M)` and `m ∈ [0, M]`, `1 + m * x ∈ [1/2, 3/2]`. -/
lemma one_add_mul_bounds {M x m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    (1 / 2 : ℝ) ≤ 1 + m * x ∧ 1 + m * x ≤ (3 / 2 : ℝ) := by
  have h1 : |m * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hm0]
    have hmul : m * |x| ≤ M * (1 / (2 * M)) :=
      mul_le_mul hmM hx.le (abs_nonneg x) hM.le
    have hEq : M * (1 / (2 * M)) = 1 / 2 := by
      field_simp [hM.ne']
    linarith
  have h2 := abs_le.mp h1
  constructor <;> linarith

/-- On `|y| < 1 / (2 * M)` and `m ∈ [0, M]`, `|m * y| ≤ 1/2`. -/
lemma abs_mul_le_half {M y m : ℝ} (hM : 0 < M)
    (hy : |y| < 1 / (2 * M)) (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |m * y| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_nonneg hm0]
  have hmul : m * |y| ≤ M * (1 / (2 * M)) :=
    mul_le_mul hmM hy.le (abs_nonneg y) hM.le
  have hEq : M * (1 / (2 * M)) = 1 / 2 := by
    field_simp [hM.ne']
  linarith

/-- On `|x| < 1 / (2 * M)`, `|y| < 1 / (2 * M)`, and `m ∈ [0, M]`,
`(1 + m * x)^2 + (m * y)^2 ∈ [1/4, 5/2]`. -/
lemma logNormDenom_bounds {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    (1 / 4 : ℝ) ≤ logNormDenom x y m ∧ logNormDenom x y m ≤ (5 / 2 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := one_add_mul_bounds hM hx hm0 hmM
  have hmy := abs_le.mp (abs_mul_le_half hM hy hm0 hmM)
  unfold logNormDenom
  constructor <;> nlinarith

lemma logNormDenom_pos {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    0 < logNormDenom x y m := by
  linarith [(logNormDenom_bounds hM hx hy hm0 hmM).1]

lemma abs_logNormIntegrand_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrand x y m| ≤
      (1 / 2 : ℝ) * max |Real.log (1 / 4 : ℝ)| |Real.log (5 / 2 : ℝ)| := by
  obtain ⟨hlo, hhi⟩ := logNormDenom_bounds hM hx hy hm0 hmM
  have hpos : 0 < logNormDenom x y m := by linarith
  have hlog_lo : Real.log (1 / 4 : ℝ) ≤ Real.log (logNormDenom x y m) :=
    Real.log_le_log (by norm_num) hlo
  have hlog_hi : Real.log (logNormDenom x y m) ≤ Real.log (5 / 2 : ℝ) :=
    Real.log_le_log hpos hhi
  have habs_log :
      |Real.log (logNormDenom x y m)| ≤
        max |Real.log (1 / 4 : ℝ)| |Real.log (5 / 2 : ℝ)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (1 / 4 : ℝ)),
        le_max_left |Real.log (1 / 4 : ℝ)| |Real.log (5 / 2 : ℝ)|]
    · linarith [le_abs_self (Real.log (5 / 2 : ℝ)),
        le_max_right |Real.log (1 / 4 : ℝ)| |Real.log (5 / 2 : ℝ)|]
  unfold logNormIntegrand
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

lemma abs_logNormIntegrandDx_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrandDx x y m| ≤ 6 * M := by
  obtain ⟨hlo, hhi⟩ := one_add_mul_bounds hM hx hm0 hmM
  have hD : (1 / 4 : ℝ) ≤ logNormDenom x y m :=
    (logNormDenom_bounds hM hx hy hm0 hmM).1
  have hDpos : 0 < logNormDenom x y m := by linarith
  unfold logNormIntegrandDx
  rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos, abs_mul,
    abs_of_nonneg hm0, abs_of_pos (by linarith : 0 < 1 + m * x)]
  nlinarith

lemma abs_logNormIntegrandDy_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrandDy x y m| ≤ 2 * M := by
  have hmy : |m * y| ≤ 1 / 2 := abs_mul_le_half hM hy hm0 hmM
  have hD : (1 / 4 : ℝ) ≤ logNormDenom x y m :=
    (logNormDenom_bounds hM hx hy hm0 hmM).1
  have hDpos : 0 < logNormDenom x y m := by linarith
  unfold logNormIntegrandDy
  rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  have hnum : |m ^ 2 * y| ≤ M / 2 := by
    have heq : m ^ 2 * y = m * (m * y) := by ring
    rw [heq, abs_mul, abs_of_nonneg hm0]
    nlinarith [abs_nonneg (m * y)]
  nlinarith

lemma abs_logNormIntegrandDxx_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrandDxx x y m| ≤ 40 * M ^ 2 := by
  obtain ⟨hlo, hhi⟩ := one_add_mul_bounds hM hx hm0 hmM
  have hmy := abs_le.mp (abs_mul_le_half hM hy hm0 hmM)
  have hD : (1 / 4 : ℝ) ≤ logNormDenom x y m :=
    (logNormDenom_bounds hM hx hy hm0 hmM).1
  have hD2 : (1 / 16 : ℝ) ≤ logNormDenom x y m ^ 2 := by nlinarith
  have hD2pos : 0 < logNormDenom x y m ^ 2 := by positivity
  unfold logNormIntegrandDxx
  rw [abs_div, abs_of_pos hD2pos, div_le_iff₀ hD2pos, abs_mul,
    abs_of_nonneg (sq_nonneg m)]
  have hdiff : |(m * y) ^ 2 - (1 + m * x) ^ 2| ≤ 5 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hm2 : m ^ 2 ≤ M ^ 2 := by nlinarith
  have h1 : m ^ 2 * |(m * y) ^ 2 - (1 + m * x) ^ 2| ≤ M ^ 2 * (5 / 2 : ℝ) :=
    mul_le_mul hm2 hdiff (abs_nonneg _) (sq_nonneg M)
  have h2 : M ^ 2 * (5 / 2 : ℝ) ≤ 40 * M ^ 2 * logNormDenom x y m ^ 2 := by
    nlinarith [sq_nonneg M, hD2]
  linarith

lemma abs_logNormIntegrandDyy_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrandDyy x y m| ≤ 40 * M ^ 2 := by
  have heq : logNormIntegrandDyy x y m = -logNormIntegrandDxx x y m := by
    unfold logNormIntegrandDyy logNormIntegrandDxx
    ring
  rw [heq, abs_neg]
  exact abs_logNormIntegrandDxx_le hM hx hy hm0 hmM

lemma abs_logNormIntegrandDxy_le {M x y m : ℝ} (hM : 0 < M)
    (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M))
    (hm0 : 0 ≤ m) (hmM : m ≤ M) :
    |logNormIntegrandDxy x y m| ≤ 24 * M ^ 2 := by
  obtain ⟨hlo, hhi⟩ := one_add_mul_bounds hM hx hm0 hmM
  have hmy : |m * y| ≤ 1 / 2 := abs_mul_le_half hM hy hm0 hmM
  have hD : (1 / 4 : ℝ) ≤ logNormDenom x y m :=
    (logNormDenom_bounds hM hx hy hm0 hmM).1
  have hD2 : (1 / 16 : ℝ) ≤ logNormDenom x y m ^ 2 := by nlinarith
  have hD2pos : 0 < logNormDenom x y m ^ 2 := by positivity
  unfold logNormIntegrandDxy
  rw [abs_div, abs_of_pos hD2pos, div_le_iff₀ hD2pos, abs_neg]
  have hnum : |2 * m ^ 3 * y * (1 + m * x)| ≤ (3 / 2 : ℝ) * M ^ 2 := by
    have heq : 2 * m ^ 3 * y * (1 + m * x) =
        (2 * m ^ 2 * (1 + m * x)) * (m * y) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m ^ 2 * (1 + m * x))]
    have hm2 : m ^ 2 ≤ M ^ 2 := by nlinarith
    have hleft : 2 * m ^ 2 * (1 + m * x) ≤ 3 * M ^ 2 := by nlinarith
    have hmul :
        2 * m ^ 2 * (1 + m * x) * |m * y| ≤ (3 * M ^ 2) * (1 / 2 : ℝ) :=
      mul_le_mul hleft hmy (abs_nonneg (m * y)) (by positivity)
    linarith
  have h2 : (3 / 2 : ℝ) * M ^ 2 ≤ 24 * M ^ 2 * logNormDenom x y m ^ 2 := by
    nlinarith [sq_nonneg M, hD2]
  linarith

end PointwiseBounds

section PointwiseDerivatives

lemma hasDerivAt_logNormDenom_x (x y m : ℝ) :
    HasDerivAt (fun u ↦ logNormDenom u y m) (2 * m * (1 + m * x)) x := by
  unfold logNormDenom
  have h1 : HasDerivAt (fun u ↦ 1 + m * u) m x := by
    have hmul : HasDerivAt (fun u ↦ m * u) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    exact hmul.const_add (1 : ℝ)
  have h2 : HasDerivAt (fun u ↦ (1 + m * u) ^ 2) (2 * (1 + m * x) ^ 1 * m) x :=
    h1.pow 2
  have h3 := h2.add (hasDerivAt_const x ((m * y) ^ 2))
  convert h3 using 1
  ring

lemma hasDerivAt_logNormDenom_y (x y m : ℝ) :
    HasDerivAt (fun v ↦ logNormDenom x v m) (2 * m ^ 2 * y) y := by
  unfold logNormDenom
  have h1 : HasDerivAt (fun v ↦ m * v) m y := by
    simpa using (hasDerivAt_id y).const_mul m
  have h2 : HasDerivAt (fun v ↦ (m * v) ^ 2) (2 * (m * y) ^ 1 * m) y :=
    h1.pow 2
  have h3 := (hasDerivAt_const y ((1 + m * x) ^ 2)).add h2
  convert h3 using 1
  ring

lemma hasDerivAt_logNormIntegrand_x {x y m : ℝ} (hD : logNormDenom x y m ≠ 0) :
    HasDerivAt (fun u ↦ logNormIntegrand u y m) (logNormIntegrandDx x y m) x := by
  unfold logNormIntegrand logNormIntegrandDx
  have hlog :
      HasDerivAt (fun u ↦ Real.log (logNormDenom u y m))
        ((2 * m * (1 + m * x)) / logNormDenom x y m) x :=
    (hasDerivAt_logNormDenom_x x y m).log hD
  convert hlog.const_mul (1 / 2 : ℝ) using 1
  ring

lemma hasDerivAt_logNormIntegrand_y {x y m : ℝ} (hD : logNormDenom x y m ≠ 0) :
    HasDerivAt (fun v ↦ logNormIntegrand x v m) (logNormIntegrandDy x y m) y := by
  unfold logNormIntegrand logNormIntegrandDy
  have hlog :
      HasDerivAt (fun v ↦ Real.log (logNormDenom x v m))
        ((2 * m ^ 2 * y) / logNormDenom x y m) y :=
    (hasDerivAt_logNormDenom_y x y m).log hD
  convert hlog.const_mul (1 / 2 : ℝ) using 1
  ring

lemma hasDerivAt_logNormIntegrandDx_x {x y m : ℝ} (hD : logNormDenom x y m ≠ 0) :
    HasDerivAt (fun u ↦ logNormIntegrandDx u y m) (logNormIntegrandDxx x y m) x := by
  unfold logNormIntegrandDx logNormIntegrandDxx
  have hnum : HasDerivAt (fun u ↦ m * (1 + m * u)) (m ^ 2) x := by
    have h1 : HasDerivAt (fun u ↦ 1 + m * u) m x := by
      have hmul : HasDerivAt (fun u ↦ m * u) m x := by
        simpa using (hasDerivAt_id x).const_mul m
      exact hmul.const_add (1 : ℝ)
    convert h1.const_mul m using 1
    ring
  have hdiv := hnum.div (hasDerivAt_logNormDenom_x x y m) hD
  convert hdiv using 1
  unfold logNormDenom
  ring

lemma hasDerivAt_logNormIntegrandDy_y {x y m : ℝ} (hD : logNormDenom x y m ≠ 0) :
    HasDerivAt (fun v ↦ logNormIntegrandDy x v m) (logNormIntegrandDyy x y m) y := by
  unfold logNormIntegrandDy logNormIntegrandDyy
  have hnum : HasDerivAt (fun v ↦ m ^ 2 * v) (m ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (m ^ 2)
  have hdiv := hnum.div (hasDerivAt_logNormDenom_y x y m) hD
  convert hdiv using 1
  unfold logNormDenom
  ring

lemma hasDerivAt_logNormIntegrandDx_y {x y m : ℝ} (hD : logNormDenom x y m ≠ 0) :
    HasDerivAt (fun v ↦ logNormIntegrandDx x v m) (logNormIntegrandDxy x y m) y := by
  unfold logNormIntegrandDx logNormIntegrandDxy
  have hdiv := (hasDerivAt_const y (m * (1 + m * x))).div
    (hasDerivAt_logNormDenom_y x y m) hD
  convert hdiv using 1
  ring

end PointwiseDerivatives

section Measurability

private lemma measurable_logNormDenom (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormDenom x y m := by
  unfold logNormDenom
  exact ((measurable_const.add (measurable_id.mul_const x)).pow_const 2).add
    ((measurable_id.mul_const y).pow_const 2)

private lemma measurable_logNormIntegrand (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrand x y m := by
  unfold logNormIntegrand
  exact (Real.measurable_log.comp (measurable_logNormDenom x y)).const_mul (1 / 2 : ℝ)

private lemma measurable_logNormIntegrandDx (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrandDx x y m := by
  unfold logNormIntegrandDx
  exact (measurable_id.mul
    (measurable_const.add (measurable_id.mul_const x))).div
    (measurable_logNormDenom x y)

private lemma measurable_logNormIntegrandDy (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrandDy x y m := by
  unfold logNormIntegrandDy
  exact ((measurable_id.pow_const 2).mul_const y).div
    (measurable_logNormDenom x y)

private lemma measurable_logNormIntegrandDxx (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrandDxx x y m := by
  unfold logNormIntegrandDxx
  exact ((measurable_id.pow_const 2).mul
    (((measurable_id.mul_const y).pow_const 2).sub
      ((measurable_const.add (measurable_id.mul_const x)).pow_const 2))).div
    ((measurable_logNormDenom x y).pow_const 2)

private lemma measurable_logNormIntegrandDyy (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrandDyy x y m := by
  unfold logNormIntegrandDyy
  exact ((measurable_id.pow_const 2).mul
    (((measurable_const.add (measurable_id.mul_const x)).pow_const 2).sub
      ((measurable_id.mul_const y).pow_const 2))).div
    ((measurable_logNormDenom x y).pow_const 2)

private lemma measurable_logNormIntegrandDxy (x y : ℝ) :
    Measurable fun m : ℝ ↦ logNormIntegrandDxy x y m := by
  unfold logNormIntegrandDxy
  exact (((((measurable_id.pow_const 3).const_mul (2 : ℝ)).mul_const y).mul
    (measurable_const.add (measurable_id.mul_const x))).neg).div
    ((measurable_logNormDenom x y).pow_const 2)

end Measurability

section Lemma34

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_logNormIntegrand
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    {x y : ℝ} (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M)) :
    Integrable (fun ω ↦ logNormIntegrand x y (μ ω)) P := by
  refine Integrable.mono'
    (integrable_const
      ((1 / 2 : ℝ) * max |Real.log (1 / 4 : ℝ)| |Real.log (5 / 2 : ℝ)|))
    ((measurable_logNormIntegrand x y).comp_aemeasurable hμ_meas).aestronglyMeasurable ?_
  filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩
  rw [Real.norm_eq_abs]
  exact abs_logNormIntegrand_le hM hx hy h0 hle

private lemma integrable_logNormIntegrandDx
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    {x y : ℝ} (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M)) :
    Integrable (fun ω ↦ logNormIntegrandDx x y (μ ω)) P := by
  refine Integrable.mono' (integrable_const (6 * M))
    ((measurable_logNormIntegrandDx x y).comp_aemeasurable hμ_meas).aestronglyMeasurable ?_
  filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩
  rw [Real.norm_eq_abs]
  exact abs_logNormIntegrandDx_le hM hx hy h0 hle

private lemma integrable_logNormIntegrandDy
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    {x y : ℝ} (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M)) :
    Integrable (fun ω ↦ logNormIntegrandDy x y (μ ω)) P := by
  refine Integrable.mono' (integrable_const (2 * M))
    ((measurable_logNormIntegrandDy x y).comp_aemeasurable hμ_meas).aestronglyMeasurable ?_
  filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩
  rw [Real.norm_eq_abs]
  exact abs_logNormIntegrandDy_le hM hx hy h0 hle

/-- First partial derivative `∂g/∂x` on `|x|, |y| < 1 / (2 * M)`. -/
theorem hasDerivAt_implicitStabilityFn_x
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    {x y : ℝ} (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M)) :
    HasDerivAt (fun u ↦ implicitStabilityFn P μ u y)
      (∫ ω, logNormIntegrandDx x y (μ ω) ∂P) x := by
  let r : ℝ := 1 / (2 * M)
  have hmem : Set.Ioo (-r) r ∈ 𝓝 x :=
    Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω ↦ logNormIntegrand u y (μ ω))
    (F' := fun u ω ↦ logNormIntegrandDx u y (μ ω))
    (bound := fun _ ↦ 6 * M)
    hmem
    (Eventually.of_forall fun u ↦
      ((measurable_logNormIntegrand u y).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    (integrable_logNormIntegrand P hM hμ_meas hμ_bdd hx hy)
    ((measurable_logNormIntegrandDx x y).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (by
      filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩ u hu
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDx_le hM (abs_lt.mpr hu) hy h0 hle)
    (integrable_const (6 * M))
    (by
      filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩ u hu
      exact hasDerivAt_logNormIntegrand_x
        (logNormDenom_pos hM (abs_lt.mpr hu) hy h0 hle).ne')
  exact h.2

/-- First partial derivative `∂g/∂y` on `|x|, |y| < 1 / (2 * M)`. -/
theorem hasDerivAt_implicitStabilityFn_y
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    {x y : ℝ} (hx : |x| < 1 / (2 * M)) (hy : |y| < 1 / (2 * M)) :
    HasDerivAt (fun v ↦ implicitStabilityFn P μ x v)
      (∫ ω, logNormIntegrandDy x y (μ ω) ∂P) y := by
  let r : ℝ := 1 / (2 * M)
  have hmem : Set.Ioo (-r) r ∈ 𝓝 y :=
    Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ logNormIntegrand x v (μ ω))
    (F' := fun v ω ↦ logNormIntegrandDy x v (μ ω))
    (bound := fun _ ↦ 2 * M)
    hmem
    (Eventually.of_forall fun v ↦
      ((measurable_logNormIntegrand x v).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    (integrable_logNormIntegrand P hM hμ_meas hμ_bdd hx hy)
    ((measurable_logNormIntegrandDy x y).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (by
      filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩ v hv
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDy_le hM hx (abs_lt.mpr hv) h0 hle)
    (integrable_const (2 * M))
    (by
      filter_upwards [hμ_bdd] with ω ⟨h0, hle⟩ v hv
      exact hasDerivAt_logNormIntegrand_y
        (logNormDenom_pos hM hx (abs_lt.mpr hv) h0 hle).ne')
  exact h.2

/-- `g(0, 0) = 0`. -/
theorem implicitStabilityFn_zero (P : Measure Ω) (μ : Ω → ℝ) :
    implicitStabilityFn P μ 0 0 = 0 := by
  unfold implicitStabilityFn logNormIntegrand logNormDenom
  simp

/-- `g_x(0, 0) = 𝔼[μ]`. -/
theorem hasDerivAt_implicitStabilityFn_x_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun u ↦ implicitStabilityFn P μ u 0) (∫ ω, μ ω ∂P) 0 := by
  have h0 : |(0 : ℝ)| < 1 / (2 * M) := by
    rw [abs_zero]
    positivity
  have h := hasDerivAt_implicitStabilityFn_x P hM hμ_meas hμ_bdd h0 h0
  simpa [logNormIntegrandDx, logNormDenom] using h

/-- `g_y(0, 0) = 0`. -/
theorem hasDerivAt_implicitStabilityFn_y_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun v ↦ implicitStabilityFn P μ 0 v) 0 0 := by
  have h0 : |(0 : ℝ)| < 1 / (2 * M) := by
    rw [abs_zero]
    positivity
  have h := hasDerivAt_implicitStabilityFn_y P hM hμ_meas hμ_bdd h0 h0
  simpa [logNormIntegrandDy, logNormDenom] using h

/-- `g_xx(0, 0) = -𝔼[μ²]`. -/
theorem hasDerivAt_implicitStabilityFn_xx_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x)
      (-(∫ ω, μ ω ^ 2 ∂P)) 0 := by
  let r : ℝ := 1 / (2 * M)
  have h0 : |(0 : ℝ)| < r := by
    dsimp [r]
    rw [abs_zero]
    positivity
  have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (abs_lt.mp h0).1 (abs_lt.mp h0).2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω ↦ logNormIntegrandDx u 0 (μ ω))
    (F' := fun u ω ↦ logNormIntegrandDxx u 0 (μ ω))
    (bound := fun _ ↦ 40 * M ^ 2)
    hmem
    (Eventually.of_forall fun u ↦
      ((measurable_logNormIntegrandDx u 0).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    (integrable_logNormIntegrandDx P hM hμ_meas hμ_bdd h0 h0)
    ((measurable_logNormIntegrandDxx 0 0).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ u hu
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDxx_le hM (abs_lt.mpr hu) h0 hlo hle)
    (integrable_const (40 * M ^ 2))
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ u hu
      exact hasDerivAt_logNormIntegrandDx_x
        (logNormDenom_pos hM (abs_lt.mpr hu) h0 hlo hle).ne')
  have hval :
      (∫ ω, logNormIntegrandDxx 0 0 (μ ω) ∂P) = -(∫ ω, μ ω ^ 2 ∂P) := by
    have hpt : ∀ ω, logNormIntegrandDxx 0 0 (μ ω) = -(μ ω ^ 2) := by
      intro ω
      unfold logNormIntegrandDxx logNormDenom
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_neg]
  have heq :
      (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ ∫ ω, logNormIntegrandDx x 0 (μ ω) ∂P := by
    filter_upwards [hmem] with x hx
    exact (hasDerivAt_implicitStabilityFn_x P hM hμ_meas hμ_bdd
      (abs_lt.mpr hx) h0).deriv
  have hderiv :
      HasDerivAt (fun x ↦ ∫ ω, logNormIntegrandDx x 0 (μ ω) ∂P)
        (-(∫ ω, μ ω ^ 2 ∂P)) 0 := by
    simpa [hval] using h.2
  exact hderiv.congr_of_eventuallyEq heq

/-- `g_yy(0, 0) = 𝔼[μ²]`. -/
theorem hasDerivAt_implicitStabilityFn_yy_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y)
      (∫ ω, μ ω ^ 2 ∂P) 0 := by
  let r : ℝ := 1 / (2 * M)
  have h0 : |(0 : ℝ)| < r := by
    dsimp [r]
    rw [abs_zero]
    positivity
  have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (abs_lt.mp h0).1 (abs_lt.mp h0).2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ logNormIntegrandDy 0 v (μ ω))
    (F' := fun v ω ↦ logNormIntegrandDyy 0 v (μ ω))
    (bound := fun _ ↦ 40 * M ^ 2)
    hmem
    (Eventually.of_forall fun v ↦
      ((measurable_logNormIntegrandDy 0 v).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    (integrable_logNormIntegrandDy P hM hμ_meas hμ_bdd h0 h0)
    ((measurable_logNormIntegrandDyy 0 0).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ v hv
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDyy_le hM h0 (abs_lt.mpr hv) hlo hle)
    (integrable_const (40 * M ^ 2))
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ v hv
      exact hasDerivAt_logNormIntegrandDy_y
        (logNormDenom_pos hM h0 (abs_lt.mpr hv) hlo hle).ne')
  have hval :
      (∫ ω, logNormIntegrandDyy 0 0 (μ ω) ∂P) = ∫ ω, μ ω ^ 2 ∂P := by
    apply integral_congr_ae
    refine Eventually.of_forall fun ω ↦ ?_
    unfold logNormIntegrandDyy logNormDenom
    ring
  have heq :
      (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y) =ᶠ[𝓝 (0 : ℝ)]
        fun y ↦ ∫ ω, logNormIntegrandDy 0 y (μ ω) ∂P := by
    filter_upwards [hmem] with y hy
    exact (hasDerivAt_implicitStabilityFn_y P hM hμ_meas hμ_bdd
      h0 (abs_lt.mpr hy)).deriv
  have hderiv :
      HasDerivAt (fun y ↦ ∫ ω, logNormIntegrandDy 0 y (μ ω) ∂P)
        (∫ ω, μ ω ^ 2 ∂P) 0 := by
    simpa [hval] using h.2
  exact hderiv.congr_of_eventuallyEq heq

/-- `g_xy(0, 0) = 0`. -/
theorem hasDerivAt_implicitStabilityFn_xy_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0 0 := by
  let r : ℝ := 1 / (2 * M)
  have h0 : |(0 : ℝ)| < r := by
    dsimp [r]
    rw [abs_zero]
    positivity
  have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (abs_lt.mp h0).1 (abs_lt.mp h0).2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ logNormIntegrandDx 0 v (μ ω))
    (F' := fun v ω ↦ logNormIntegrandDxy 0 v (μ ω))
    (bound := fun _ ↦ 24 * M ^ 2)
    hmem
    (Eventually.of_forall fun v ↦
      ((measurable_logNormIntegrandDx 0 v).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    (integrable_logNormIntegrandDx P hM hμ_meas hμ_bdd h0 h0)
    ((measurable_logNormIntegrandDxy 0 0).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ v hv
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDxy_le hM h0 (abs_lt.mpr hv) hlo hle)
    (integrable_const (24 * M ^ 2))
    (by
      filter_upwards [hμ_bdd] with ω ⟨hlo, hle⟩ v hv
      exact hasDerivAt_logNormIntegrandDx_y
        (logNormDenom_pos hM h0 (abs_lt.mpr hv) hlo hle).ne')
  have hval : (∫ ω, logNormIntegrandDxy 0 0 (μ ω) ∂P) = 0 := by
    simp [logNormIntegrandDxy]
  have heq :
      (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun y ↦ ∫ ω, logNormIntegrandDx 0 y (μ ω) ∂P := by
    filter_upwards [hmem] with y hy
    exact (hasDerivAt_implicitStabilityFn_x P hM hμ_meas hμ_bdd
      h0 (abs_lt.mpr hy)).deriv
  have hderiv :
      HasDerivAt (fun y ↦ ∫ ω, logNormIntegrandDx 0 y (μ ω) ∂P) 0 0 := by
    simpa [hval] using h.2
  exact hderiv.congr_of_eventuallyEq heq

/-- `g_yx(0, 0) = 0`. -/
theorem hasDerivAt_implicitStabilityFn_yx_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M) :
    HasDerivAt (fun x ↦ deriv (fun v ↦ implicitStabilityFn P μ x v) 0) 0 0 := by
  let r : ℝ := 1 / (2 * M)
  have h0 : |(0 : ℝ)| < r := by
    dsimp [r]
    rw [abs_zero]
    positivity
  have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (abs_lt.mp h0).1 (abs_lt.mp h0).2
  have heq :
      (fun x ↦ deriv (fun v ↦ implicitStabilityFn P μ x v) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [hmem] with x hx
    have hd := (hasDerivAt_implicitStabilityFn_y P hM hμ_meas hμ_bdd
      (abs_lt.mpr hx) h0).deriv
    simpa [logNormIntegrandDy] using hd
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq

/-- **Lemma 3.4 & Theorem 3.3** (Poulsen 2015, pp. 51–52, with errata corrected):
For a bounded random graininess `0 ≤ μ ≤ M` a.e. with strictly positive mean
`𝔼[μ] > 0`, the implicit stability boundary `g(x, y) = 𝔼[½ ln((1+μx)² + (μy)²)]`
has curvature `κ = 𝔼[μ²] / 𝔼[μ]` at the origin `(0, 0)`, matching the curvature
of the osculating Hilger circle `ℋ_{𝔼[μ²]/𝔼[μ]}`. -/
theorem lemma_3_4
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ} {M : ℝ}
    (hM : 0 < M) (hμ_meas : AEMeasurable μ P)
    (hμ_bdd : ∀ᵐ ω ∂P, 0 ≤ μ ω ∧ μ ω ≤ M)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P) :
    implicitCurvature
      (deriv (fun u ↦ implicitStabilityFn P μ u 0) 0)
      (deriv (fun v ↦ implicitStabilityFn P μ 0 v) 0)
      (deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) 0)
      (deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0)
      (deriv (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y) 0) =
      (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) := by
  have hgx := (hasDerivAt_implicitStabilityFn_x_zero P hM hμ_meas hμ_bdd).deriv
  have hgy := (hasDerivAt_implicitStabilityFn_y_zero P hM hμ_meas hμ_bdd).deriv
  have hgxx := (hasDerivAt_implicitStabilityFn_xx_zero P hM hμ_meas hμ_bdd).deriv
  have hgxy := (hasDerivAt_implicitStabilityFn_xy_zero P hM hμ_meas hμ_bdd).deriv
  have hgyy := (hasDerivAt_implicitStabilityFn_yy_zero P hM hμ_meas hμ_bdd).deriv
  rw [hgx, hgy, hgxx, hgxy, hgyy]
  unfold implicitCurvature
  set a : ℝ := ∫ ω, μ ω ∂P
  set b : ℝ := ∫ ω, μ ω ^ 2 ∂P
  have hpow : (a ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
    have hsq : a ^ 2 + (0 : ℝ) ^ 2 = a ^ (2 : ℕ) := by ring
    rw [hsq, ← Real.rpow_natCast a 2, ← Real.rpow_mul hmean_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hpow]
  have hnum : -b * (0 : ℝ) ^ 2 - 2 * 0 * a * 0 + b * a ^ 2 = b * a ^ 2 := by ring
  rw [hnum]
  field_simp [hmean_pos.ne']

end Lemma34

section FiniteSecondMoment

/-!
## Refinement of Lemma 3.4: Dropping Boundedness of Graininess

Along the imaginary axis `x = 0`, the denominator `1 + (μ y)² ≥ 1` never vanishes,
so `g_y(0, 0) = 0` and `g_yy(0, 0) = 𝔼[μ²]` require only finite second moment
`Integrable (fun ω ↦ μ ω ^ 2) P` (no boundedness of `μ`). Moreover, because
`g_y(0, 0) = 0`, the second derivatives `g_xx(0, 0)` and `g_xy(0, 0)` drop out of
Grey's implicit curvature formula.

Consequently:
1. `lemma_3_4_of_hasDerivAt_x` proves the two-sided curvature formula under only
   `Integrable (fun ω ↦ μ ω ^ 2) P`, `0 < 𝔼[μ]`, and `HasDerivAt (g · 0) 𝔼[μ] 0`.
2. `lemma_3_4_right` proves the curvature formula using the right-hand derivative
   `derivWithin (g · 0) (Set.Ici 0) 0` under only `0 ≤ᵐ[P] μ`,
   `Integrable (fun ω ↦ μ ω ^ 2) P`, and `0 < 𝔼[μ]`, with no boundedness or
   density hypothesis whatsoever.
-/

lemma logNormDenom_zero_x_ge_one (y m : ℝ) : 1 ≤ logNormDenom 0 y m := by
  unfold logNormDenom
  nlinarith [sq_nonneg (m * y)]

lemma abs_logNormIntegrand_zero_x_le (y m : ℝ) :
    |logNormIntegrand 0 y m| ≤ |m| * |y| := by
  have hD : 1 ≤ logNormDenom 0 y m := logNormDenom_zero_x_ge_one y m
  have hlog_nonneg : 0 ≤ Real.log (logNormDenom 0 y m) := Real.log_nonneg hD
  unfold logNormIntegrand
  rw [abs_of_nonneg (by positivity)]
  have hsq : logNormDenom 0 y m ≤ (1 + |m| * |y|) ^ 2 := by
    unfold logNormDenom
    have hmy : (m * y) ^ 2 = (|m| * |y|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [abs_nonneg m, abs_nonneg y]
  have hlog_le : Real.log (logNormDenom 0 y m) ≤ Real.log ((1 + |m| * |y|) ^ 2) :=
    Real.log_le_log (by linarith) hsq
  have hlog_pow : Real.log ((1 + |m| * |y|) ^ 2) = 2 * Real.log (1 + |m| * |y|) := by
    rw [Real.log_pow]
    ring
  have hlog_lin : Real.log (1 + |m| * |y|) ≤ |m| * |y| := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |m| * |y| by positivity)
    linarith
  linarith

lemma abs_logNormIntegrandDy_zero_x_le (y m : ℝ) :
    |logNormIntegrandDy 0 y m| ≤ |m| / 2 := by
  have hD : 0 < logNormDenom 0 y m := by linarith [logNormDenom_zero_x_ge_one y m]
  unfold logNormIntegrandDy
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hnum : |m ^ 2 * y| = |m| * |m * y| := by
    rw [abs_mul, abs_mul, sq, abs_mul]
    ring
  rw [hnum]
  have h2 : 2 * |m * y| ≤ logNormDenom 0 y m := by
    unfold logNormDenom
    nlinarith [sq_nonneg (|m * y| - 1), sq_abs (m * y)]
  have hmul : |m| * (2 * |m * y|) ≤ |m| * logNormDenom 0 y m :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg m)
  linarith

lemma abs_logNormIntegrandDyy_zero_x_le (y m : ℝ) :
    |logNormIntegrandDyy 0 y m| ≤ m ^ 2 := by
  have hD : 1 ≤ logNormDenom 0 y m := logNormDenom_zero_x_ge_one y m
  have hD2 : 0 < logNormDenom 0 y m ^ 2 := by positivity
  unfold logNormIntegrandDyy
  rw [abs_div, abs_of_pos hD2, div_le_iff₀ hD2, abs_mul, abs_of_nonneg (sq_nonneg m)]
  have h1 : |(1 + m * 0) ^ 2 - (m * y) ^ 2| ≤ logNormDenom 0 y m := by
    unfold logNormDenom
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (m * y)]
  have h2 : logNormDenom 0 y m ≤ logNormDenom 0 y m ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg m)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Differentiating `v ↦ g(0, v)` at any `y ∈ ℝ` requires only `Integrable μ P`. -/
theorem hasDerivAt_implicitStabilityFn_y_at_zero_x
    (P : Measure Ω) {μ : Ω → ℝ}
    (hμ_int : Integrable μ P) (y : ℝ) :
    HasDerivAt (fun v ↦ implicitStabilityFn P μ 0 v)
      (∫ ω, logNormIntegrandDy 0 y (μ ω) ∂P) y := by
  have hμ_meas : AEMeasurable μ P := hμ_int.aestronglyMeasurable.aemeasurable
  have hbound : Integrable (fun ω ↦ |μ ω| / 2) P := hμ_int.norm.div_const 2
  have hF_int : Integrable (fun ω ↦ logNormIntegrand 0 y (μ ω)) P := by
    refine Integrable.mono' (hμ_int.norm.mul_const |y|)
      ((measurable_logNormIntegrand 0 y).comp_aemeasurable hμ_meas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrand_zero_x_le y (μ ω)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ logNormIntegrand 0 v (μ ω))
    (F' := fun v ω ↦ logNormIntegrandDy 0 v (μ ω))
    (bound := fun ω ↦ |μ ω| / 2)
    (Filter.univ_mem : Set.univ ∈ 𝓝 y)
    (Eventually.of_forall fun v ↦
      ((measurable_logNormIntegrand 0 v).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    hF_int
    ((measurable_logNormIntegrandDy 0 y).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω v _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDy_zero_x_le v (μ ω))
    hbound
    (Eventually.of_forall fun ω v _ ↦
      hasDerivAt_logNormIntegrand_y (by linarith [logNormDenom_zero_x_ge_one v (μ ω)]))
  exact h.2

/-- `g_y(0, 0) = 0` under only `Integrable μ P` (no boundedness of `μ`). -/
theorem hasDerivAt_implicitStabilityFn_y_zero_of_integrable
    (P : Measure Ω) {μ : Ω → ℝ}
    (hμ_int : Integrable μ P) :
    HasDerivAt (fun v ↦ implicitStabilityFn P μ 0 v) 0 0 := by
  have h := hasDerivAt_implicitStabilityFn_y_at_zero_x P hμ_int 0
  simpa [logNormIntegrandDy] using h

/-- `g_yy(0, 0) = 𝔼[μ²]` under only finite second moment `Integrable (μ²) P`. -/
theorem hasDerivAt_implicitStabilityFn_yy_zero_of_sq_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ}
    (hμ_meas : AEMeasurable μ P)
    (hμ2_int : Integrable (fun ω ↦ μ ω ^ 2) P) :
    HasDerivAt (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y)
      (∫ ω, μ ω ^ 2 ∂P) 0 := by
  have hμ_int : Integrable μ P := by
    refine Integrable.mono' (hμ2_int.add (integrable_const (1 : ℝ)))
      hμ_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|μ ω| - 1), sq_abs (μ ω)]
  have hF_int : Integrable (fun ω ↦ logNormIntegrandDy 0 0 (μ ω)) P := by
    simp [logNormIntegrandDy]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ logNormIntegrandDy 0 v (μ ω))
    (F' := fun v ω ↦ logNormIntegrandDyy 0 v (μ ω))
    (bound := fun ω ↦ μ ω ^ 2)
    (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun v ↦
      ((measurable_logNormIntegrandDy 0 v).comp_aemeasurable hμ_meas).aestronglyMeasurable)
    hF_int
    ((measurable_logNormIntegrandDyy 0 0).comp_aemeasurable hμ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω v _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_logNormIntegrandDyy_zero_x_le v (μ ω))
    hμ2_int
    (Eventually.of_forall fun ω v _ ↦
      hasDerivAt_logNormIntegrandDy_y (by linarith [logNormDenom_zero_x_ge_one v (μ ω)]))
  have hval : (∫ ω, logNormIntegrandDyy 0 0 (μ ω) ∂P) = ∫ ω, μ ω ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [logNormIntegrandDyy, logNormDenom]
  have heq :
      (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y) =
        fun y ↦ ∫ ω, logNormIntegrandDy 0 y (μ ω) ∂P := by
    funext y
    exact (hasDerivAt_implicitStabilityFn_y_at_zero_x P hμ_int y).deriv
  rw [heq]
  simpa [hval] using h.2

/-- Right-hand derivative `g_x⁺(0, 0) = 𝔼[μ]` under only `0 ≤ᵐ[P] μ` and
`Integrable μ P` (no boundedness and no density required). -/
theorem hasDerivWithinAt_implicitStabilityFn_x_zero_Ici
    (P : Measure Ω) {μ : Ω → ℝ}
    (hμ_nonneg : ∀ᵐ ω ∂P, 0 ≤ μ ω)
    (hμ_int : Integrable μ P) :
    HasDerivWithinAt (fun u ↦ implicitStabilityFn P μ u 0)
      (∫ ω, μ ω ∂P) (Set.Ici 0) 0 := by
  have hμ_meas : AEMeasurable μ P := hμ_int.aestronglyMeasurable.aemeasurable
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq :
      ∀ᶠ u in 𝓝[Set.Ici (0 : ℝ) \ {0}] 0,
        slope (fun t ↦ implicitStabilityFn P μ t 0) 0 u =
          ∫ ω, u⁻¹ * logNormIntegrand u 0 (μ ω) ∂P := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field, implicitStabilityFn_zero, sub_zero, sub_zero, div_eq_inv_mul]
    unfold implicitStabilityFn
    rw [← integral_const_mul]
  refine Tendsto.congr' (hslope_eq.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ μ ω) ?_ ?_ hμ_int ?_
  · refine Eventually.of_forall fun u ↦ ?_
    exact (((measurable_logNormIntegrand u 0).comp_aemeasurable hμ_meas).const_mul u⁻¹).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu.2)
    filter_upwards [hμ_nonneg] with ω hω
    rw [Real.norm_eq_abs]
    have h1 : 1 ≤ 1 + μ ω * u := by nlinarith
    have hlog_eq : logNormIntegrand u 0 (μ ω) = Real.log (1 + μ ω * u) := by
      unfold logNormIntegrand logNormDenom
      rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.log_pow]
      ring
    rw [hlog_eq]
    have hnn : 0 ≤ u⁻¹ * Real.log (1 + μ ω * u) :=
      mul_nonneg (inv_nonneg.mpr hu_pos.le) (Real.log_nonneg h1)
    rw [abs_of_nonneg hnn]
    have hlog_le : Real.log (1 + μ ω * u) ≤ μ ω * u := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + μ ω * u by linarith)
      linarith
    calc
      u⁻¹ * Real.log (1 + μ ω * u) ≤ u⁻¹ * (μ ω * u) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hu_pos.le)
      _ = μ ω := by field_simp [hu_pos.ne']
  · filter_upwards [hμ_nonneg] with ω _
    have hd : HasDerivAt (fun t ↦ logNormIntegrand t 0 (μ ω)) (μ ω) 0 := by
      have h := hasDerivAt_logNormIntegrand_x (x := 0) (y := 0) (m := μ ω)
        (by simp [logNormDenom])
      simpa [logNormIntegrandDx, logNormDenom] using h
    have htend := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (show Set.Ici (0 : ℝ) \ {0} ⊆ {0}ᶜ from fun _ h ↦ h.2))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    rw [slope_def_field, div_eq_inv_mul, sub_zero]
    simp [logNormIntegrand, logNormDenom]

/-- **Refined Lemma 3.4 (two-sided)**: drops boundedness of `μ` completely,
requiring only finite second moment `𝔼[μ²] < ∞`, positive mean `𝔼[μ] > 0`, and
differentiability of `u ↦ g(u, 0)` at `0` with derivative `𝔼[μ]`. -/
theorem lemma_3_4_of_hasDerivAt_x
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ}
    (hμ_meas : AEMeasurable μ P)
    (hμ2_int : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P)
    (hgx : HasDerivAt (fun u ↦ implicitStabilityFn P μ u 0) (∫ ω, μ ω ∂P) 0) :
    implicitCurvature
      (deriv (fun u ↦ implicitStabilityFn P μ u 0) 0)
      (deriv (fun v ↦ implicitStabilityFn P μ 0 v) 0)
      (deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) 0)
      (deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0)
      (deriv (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y) 0) =
      (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) := by
  have hμ_int : Integrable μ P := by
    refine Integrable.mono' (hμ2_int.add (integrable_const (1 : ℝ)))
      hμ_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|μ ω| - 1), sq_abs (μ ω)]
  have hgx' := hgx.deriv
  have hgy := (hasDerivAt_implicitStabilityFn_y_zero_of_integrable P hμ_int).deriv
  have hgyy := (hasDerivAt_implicitStabilityFn_yy_zero_of_sq_integrable P hμ_meas hμ2_int).deriv
  rw [hgx', hgy, hgyy]
  unfold implicitCurvature
  set a : ℝ := ∫ ω, μ ω ∂P
  set b : ℝ := ∫ ω, μ ω ^ 2 ∂P
  have hpow : (a ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
    have hsq : a ^ 2 + (0 : ℝ) ^ 2 = a ^ (2 : ℕ) := by ring
    rw [hsq, ← Real.rpow_natCast a 2, ← Real.rpow_mul hmean_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hpow]
  have hnum :
      deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) 0 * (0 : ℝ) ^ 2 -
        2 * deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0 * a * 0 +
        b * a ^ 2 = b * a ^ 2 := by ring
  rw [hnum]
  field_simp [hmean_pos.ne']

/-- **Refined Lemma 3.4 (right-hand derivative, weakest moment condition)**:
holds for **every** nonnegative random graininess `μ` with finite second moment
`𝔼[μ²] < ∞` and `𝔼[μ] > 0` (including unbounded discrete or continuous
distributions), using the right-hand derivative `g_x⁺(0, 0)` along `u ≥ 0`. -/
theorem lemma_3_4_right
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → ℝ}
    (hμ_meas : AEMeasurable μ P)
    (hμ_nonneg : ∀ᵐ ω ∂P, 0 ≤ μ ω)
    (hμ2_int : Integrable (fun ω ↦ μ ω ^ 2) P)
    (hmean_pos : 0 < ∫ ω, μ ω ∂P) :
    implicitCurvature
      (derivWithin (fun u ↦ implicitStabilityFn P μ u 0) (Set.Ici 0) 0)
      (deriv (fun v ↦ implicitStabilityFn P μ 0 v) 0)
      (deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) 0)
      (deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0)
      (deriv (fun y ↦ deriv (fun v ↦ implicitStabilityFn P μ 0 v) y) 0) =
      (∫ ω, μ ω ^ 2 ∂P) / (∫ ω, μ ω ∂P) := by
  have hμ_int : Integrable μ P := by
    refine Integrable.mono' (hμ2_int.add (integrable_const (1 : ℝ)))
      hμ_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|μ ω| - 1), sq_abs (μ ω)]
  have hgx := (hasDerivWithinAt_implicitStabilityFn_x_zero_Ici P hμ_nonneg hμ_int).derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hgy := (hasDerivAt_implicitStabilityFn_y_zero_of_integrable P hμ_int).deriv
  have hgyy := (hasDerivAt_implicitStabilityFn_yy_zero_of_sq_integrable P hμ_meas hμ2_int).deriv
  rw [hgx, hgy, hgyy]
  unfold implicitCurvature
  set a : ℝ := ∫ ω, μ ω ∂P
  set b : ℝ := ∫ ω, μ ω ^ 2 ∂P
  have hpow : (a ^ 2 + (0 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
    have hsq : a ^ 2 + (0 : ℝ) ^ 2 = a ^ (2 : ℕ) := by ring
    rw [hsq, ← Real.rpow_natCast a 2, ← Real.rpow_mul hmean_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hpow]
  have hnum :
      deriv (fun x ↦ deriv (fun u ↦ implicitStabilityFn P μ u 0) x) 0 * (0 : ℝ) ^ 2 -
        2 * deriv (fun y ↦ deriv (fun u ↦ implicitStabilityFn P μ u y) 0) 0 * a * 0 +
        b * a ^ 2 = b * a ^ 2 := by ring
  rw [hnum]
  field_simp [hmean_pos.ne']

end FiniteSecondMoment

end StochTimeScale
