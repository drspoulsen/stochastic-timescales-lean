import TimeScales

namespace StochTimeScale

open Complex Real Set Filter

/-- The open Hilger disc of radius `1 / γ`, centred at `-1 / γ`. -/
def hilgerDisc (γ : ℝ) : Set ℂ :=
  if γ = 0 then {z | z.re < 0} else {z | ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹}

/-- Equivalent characterization of membership in the Hilger disc (`γ > 0`)
via `2 * Re(λ) + ‖λ‖² γ < 0` (Lemma 5.1). -/
lemma mem_hilgerDisc_iff {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    z ∈ hilgerDisc γ ↔ 2 * z.re + ‖z‖ ^ 2 * γ < 0 := by
  simp only [hilgerDisc, if_neg (ne_of_gt hγ)]
  have hnorm :
      ‖z + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * z.re / γ + γ⁻¹ ^ 2 := by
    have hcenter : (γ⁻¹ : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]
    rw [hcenter, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  have hsq :
      ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔
        ‖z + (γ⁻¹ : ℂ)‖ ^ 2 < γ⁻¹ ^ 2 := by
    have hn : 0 ≤ ‖z + (γ⁻¹ : ℂ)‖ := norm_nonneg _
    have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
    constructor <;> intro h <;> nlinarith
  change ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔ _
  rw [hsq, hnorm]
  field_simp [hγ.ne']
  constructor <;> intro h <;> nlinarith

/-- The closed Hilger-circle boundary. -/
def hilgerCircle (γ : ℝ) : Set ℂ :=
  {z | ‖z + (γ⁻¹ : ℂ)‖ = γ⁻¹}

lemma mem_hilgerCircle_iff {γ : ℝ} (hγ : 0 < γ) {z : ℂ} :
    z ∈ hilgerCircle γ ↔ 2 * z.re + ‖z‖ ^ 2 * γ = 0 := by
  have hnorm :
      ‖z + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * z.re / γ + γ⁻¹ ^ 2 := by
    have hcenter : (γ⁻¹ : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]
    rw [hcenter, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  change ‖z + (γ⁻¹ : ℂ)‖ = γ⁻¹ ↔ _
  have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
  constructor
  · intro h
    have hs := congrArg (fun x : ℝ => x ^ 2) h
    rw [hnorm] at hs
    field_simp [hγ.ne'] at *
    nlinarith
  · intro h
    have hs : ‖z + (γ⁻¹ : ℂ)‖ ^ 2 = (γ⁻¹)^2 := by
      rw [hnorm]
      field_simp [hγ.ne']
      nlinarith
    nlinarith [norm_nonneg (z + (γ⁻¹ : ℂ))]

/-- The average graininess from (5.1). -/
noncomputable def avgGraininess (T : TimeScale) (t₀ : ℝ) : ℝ :=
  limsup (fun u ↦ (T.deltaIntegral T.μ t₀ u) / (u - t₀)) atTop

/-- The exponential-stability region from Definition 2.12, expressed using
the real part of the cylinder transform. -/
noncomputable def expStabilityComplex (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  {z | limsup (fun u ↦ T.deltaIntegral
    (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u /
    (u - t₀)) atTop < 0}

def expStabilityReal (T : TimeScale) : Set ℝ :=
  {z | ∀ t ∈ (T : Set ℝ), ∃ u ∈ (T : Set ℝ), t < u ∧ 1 + T.μ u * z = 0}

noncomputable def expStability (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  expStabilityComplex T t₀ ∪ (Complex.ofReal '' expStabilityReal T)

noncomputable def Hδ (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  hilgerDisc (avgGraininess T t₀)

/-- The algebraic identity behind the estimate in Theorem 5.1. -/
lemma log_growth_bound {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x :=
  by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)

/-- The quadratic expression used in Lemma 5.2. -/
noncomputable def quadratic (z : ℂ) (μ : ℝ) : ℝ := ‖1 + (μ : ℂ) * z‖ ^ 2

lemma quadratic_eq (z : ℂ) (μ : ℝ) :
    quadratic z μ = 1 + 2 * z.re * μ + ‖z‖ ^ 2 * μ ^ 2 := by
  simp [quadratic, Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.mul_re]
  ring

lemma quadratic_nonneg (z : ℂ) (μ : ℝ) : 0 ≤ quadratic z μ :=
  sq_nonneg ‖(1 + (μ : ℂ) * z)‖

lemma mem_hilgerCircle_norm_sq {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : z ∈ hilgerCircle γ) : ‖z‖ ^ 2 = -(2 / γ) * z.re := by
  rw [mem_hilgerCircle_iff hγ] at hz
  field_simp [hγ.ne'] at hz ⊢
  nlinarith

lemma quadratic_bounds {μmin μ μmax γ : ℝ}
    (hmin : 0 ≤ μmin) (hμ : μmin ≤ μ) (hmax : μ ≤ μmax)
    (hγ : 0 < γ) {z : ℂ} (hz : z ∈ hilgerCircle γ)
    (hbelow : μmin < γ) (habove : γ < μmax) :
    (1 - (z.re / ‖z‖) ^ 2) ≤ quadratic z μ ∧
      quadratic z μ ≤ quadratic z μmax := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  have hrel : 2 * z.re = -‖z‖ ^ 2 * γ := by nlinarith [hnorm]
  by_cases hz0 : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst z
    simp [quadratic]
  · constructor
    · rw [quadratic_eq]
      field_simp [hz0]
      nlinarith [sq_nonneg (z.re + ‖z‖ ^ 2 * μ)]
    · rw [quadratic_eq, quadratic_eq]
      have hμ : 0 ≤ μ := le_trans hmin hμ
      have hfactor : 0 ≤ μmax + μ - γ := by linarith
      have hprod : 0 ≤ ‖z‖ ^ 2 * (μmax - μ) * (μmax + μ - γ) :=
        mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hmax)) hfactor
      nlinarith [hprod, hrel]

lemma m_sub_M {μmin γ μmax : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hz : z ∈ hilgerCircle γ) :
    (1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax =
      ((2 * μmax - γ) ^ 2 / (2 * γ)) * z.re := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  by_cases hz0 : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst z
    simp [quadratic]
  · rw [quadratic_eq]
    field_simp [hz0, hγ.ne']
    nlinarith [hnorm]

noncomputable def IsMeanStationary (T : TimeScale) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v ≤ K

lemma meanStationary_iff {T : TimeScale} {t₀ δ : ℝ}
    (hδ : δ = avgGraininess T t₀) :
    IsMeanStationary T δ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
        T.deltaIntegral T.μ u v - δ * (v - u) ≤ K := by
  sorry

def IsPeriodic (T : TimeScale) (P : ℝ) : Prop :=
  0 < P ∧ (∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)) ∧
    ∀ t ∈ (T : Set ℝ), T.μ (t + P) = T.μ t

lemma isMeanStationary_of_periodic {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) :
    IsMeanStationary T (avgGraininess T t₀) := by
  sorry

def IsUniformlyExponentiallyStable (T : TimeScale) (z : ℂ) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ t₀ t : ℝ, t₀ ∈ T → t ∈ T → t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ z) t t₀‖ ≤ M * Real.exp (-α * (t - t₀))

noncomputable def US (T : TimeScale) : Set ℂ :=
  {z | IsUniformlyExponentiallyStable T z}

theorem hilgerDisc_subset_expStability {T : TimeScale} {t₀ : ℝ}
    (havg : 0 ≤ avgGraininess T t₀) :
    Hδ T t₀ ⊆ expStability T t₀ := by
  sorry

theorem hilgerDisc_subset_uniformStability {T : TimeScale} {t₀ : ℝ}
    (hmean : IsMeanStationary T (avgGraininess T t₀)) :
    Hδ T t₀ ⊆ US T := by
  sorry

end StochTimeScale
