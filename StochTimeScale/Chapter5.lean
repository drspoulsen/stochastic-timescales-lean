import TimeScales

namespace StochTimeScale

open Complex Real Set Filter

/-- The open Hilger disc of radius `1 / γ`, centred at `-1 / γ`. -/
def hilgerDisc (γ : ℝ) : Set ℂ :=
  {λ | ‖λ + (γ⁻¹ : ℂ)‖ < γ⁻¹}

/- The notation used in the dissertation for this disc. -/
notation "H[" γ "]" => hilgerDisc γ

/-- Equivalent characterization of membership in the Hilger disc (`γ > 0`)
via `2 * Re(λ) + ‖λ‖² γ < 0` (Lemma 5.1). -/
lemma mem_hilgerDisc_iff {γ : ℝ} (hγ : 0 < γ) (λ : ℂ) :
    λ ∈ H[γ] ↔ 2 * λ.re + ‖λ‖ ^ 2 * γ < 0 := by
  have hnorm :
      ‖λ + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖λ‖ ^ 2 + 2 * λ.re / γ + γ⁻¹ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero, zero_add]
    ring
  have hsq :
      ‖λ + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔
        ‖λ + (γ⁻¹ : ℂ)‖ ^ 2 < γ⁻¹ ^ 2 := by
    have hn : 0 ≤ ‖λ + (γ⁻¹ : ℂ)‖ := norm_nonneg _
    have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
    constructor <;> intro h <;> nlinarith
  change ‖λ + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔ _
  rw [hsq, hnorm]
  field_simp [hγ.ne']
  constructor <;> intro h <;> nlinarith

/-- The closed Hilger-circle boundary. -/
def hilgerCircle (γ : ℝ) : Set ℂ :=
  {λ | ‖λ + (γ⁻¹ : ℂ)‖ = γ⁻¹}

lemma mem_hilgerCircle_iff {γ : ℝ} (hγ : 0 < γ) {λ : ℂ} :
    λ ∈ hilgerCircle γ ↔ 2 * λ.re + ‖λ‖ ^ 2 * γ = 0 := by
  have hnorm :
      ‖λ + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖λ‖ ^ 2 + 2 * λ.re / γ + γ⁻¹ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero, zero_add]
    ring
  change ‖λ + (γ⁻¹ : ℂ)‖ = γ⁻¹ ↔ _
  have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
  constructor
  · intro h
    rw [h, hnorm] at *
    field_simp [hγ.ne'] at *
    nlinarith
  · intro h
    have hs : ‖λ + (γ⁻¹ : ℂ)‖ ^ 2 = (γ⁻¹)^2 := by
      rw [hnorm]
      field_simp [hγ.ne']
      nlinarith
    nlinarith [norm_nonneg (λ + (γ⁻¹ : ℂ))]

/-- The average graininess from (5.1). -/
noncomputable def avgGraininess (T : TimeScale) (t₀ : ℝ) : ℝ :=
  limsup (fun u ↦ (T.deltaIntegral T.μ t₀ u) / (u - t₀)) atTop

/-- The exponential-stability region from Definition 2.12, expressed using
the real part of the cylinder transform. -/
noncomputable def expStabilityComplex (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  {λ | limsup (fun u ↦ T.deltaIntegral
    (fun t ↦ (TimeScale.cylinder (T.μ t) λ).re) t₀ u /
    (u - t₀)) atTop < 0}

def expStabilityReal (T : TimeScale) : Set ℝ :=
  {λ | ∀ t ∈ (T : Set ℝ), ∃ u ∈ (T : Set ℝ), t < u ∧ 1 + T.μ u * λ = 0}

noncomputable def expStability (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  expStabilityComplex T t₀ ∪ (Complex.ofReal '' expStabilityReal T)

noncomputable def Hδ (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  H[avgGraininess T t₀]

/-- The algebraic identity behind the estimate in Theorem 5.1. -/
lemma log_growth_bound {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x :=
  Real.log_le_sub_one_of_pos (by linarith)

/-- The quadratic expression used in Lemma 5.2. -/
def quadratic (λ : ℂ) (μ : ℝ) : ℝ := ‖1 + (μ : ℂ) * λ‖ ^ 2

lemma quadratic_eq (λ : ℂ) (μ : ℝ) :
    quadratic λ μ = 1 + 2 * λ.re * μ + ‖λ‖ ^ 2 * μ ^ 2 := by
  simp [quadratic, Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.mul_re, Complex.mul_im]
  ring

lemma quadratic_nonneg (λ : ℂ) (μ : ℝ) : 0 ≤ quadratic λ μ :=
  sq_nonneg ‖(1 + (μ : ℂ) * λ)‖

lemma mem_hilgerCircle_norm_sq {γ : ℝ} (hγ : 0 < γ) {λ : ℂ}
    (hλ : λ ∈ hilgerCircle γ) : ‖λ‖ ^ 2 = -(2 / γ) * λ.re := by
  rw [mem_hilgerCircle_iff hγ] at hλ
  nlinarith

lemma quadratic_bounds {μmin μ μmax γ : ℝ}
    (hmin : 0 ≤ μmin) (hμ : μmin ≤ μ) (hmax : μ ≤ μmax)
    (hγ : 0 < γ) (hλ : λ ∈ hilgerCircle γ)
    (hbelow : μmin < γ) (habove : γ < μmax) :
    (1 - (λ.re / ‖λ‖) ^ 2) ≤ quadratic λ μ ∧
      quadratic λ μ ≤ quadratic λ μmax := by
  sorry

lemma m_sub_M {μmin γ μmax : ℝ} {λ : ℂ}
    (hγ : 0 < γ) (hλ : λ ∈ hilgerCircle γ) :
    (1 - (λ.re / ‖λ‖) ^ 2) - quadratic λ μmax =
      ((2 * μmax - γ) ^ 2 / (2 * γ)) * λ.re := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hλ
  rw [quadratic_eq]
  by_cases hz : ‖λ‖ = 0
  · have hλ0 : λ = 0 := norm_eq_zero.mp hz
    subst λ
    simp
  · field_simp [hz, hγ.ne']
    nlinarith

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
  0 < P ∧ ∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)

lemma isMeanStationary_of_periodic {T : TimeScale} {P t₀ : ℝ} (hP : 0 < P)
    (hper : ∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)) :
    IsMeanStationary T (avgGraininess T t₀) := by
  sorry

def IsUniformlyExponentiallyStable (T : TimeScale) (λ : ℂ) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ t₀ t : ℝ, t₀ ∈ T → t ∈ T → t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ λ) t t₀‖ ≤ M * Real.exp (-α * (t - t₀))

noncomputable def US (T : TimeScale) : Set ℂ :=
  {λ | IsUniformlyExponentiallyStable T λ}

theorem hilgerDisc_subset_expStability {T : TimeScale} {t₀ : ℝ}
    (havg : 0 ≤ avgGraininess T t₀) :
    Hδ T t₀ ⊆ expStability T t₀ := by
  sorry

theorem hilgerDisc_subset_uniformStability {T : TimeScale} {t₀ : ℝ}
    (hmean : IsMeanStationary T (avgGraininess T t₀)) :
    Hδ T t₀ ⊆ US T := by
  sorry

end StochTimeScale
