import TimeScales

namespace StochTimeScale

open Complex Real Set Filter MeasureTheory Topology TimeScale

private lemma deltaIntegral_mu_mono_bounded {T : TimeScale} {a x y b : ℝ}
    (ha : a ∈ (T : Set ℝ)) (hb : b ∈ (T : Set ℝ))
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    T.deltaIntegral T.μ a x ≤ T.deltaIntegral T.μ a y := by
  have hsubset : Ico a y ⊆ Ico a b := by
    rintro z ⟨haz, hzy⟩
    exact ⟨haz, lt_of_lt_of_le hzy hyb⟩
  have hfi : IntegrableOn T.μ (Ico a y) T.deltaMeasure :=
    (T.isRdContinuous_mu.integrableOn_Ico ha hb).mono_set hsubset
  have hnonneg : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico a y)] T.μ := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with z hz
    exact T.mu_nonneg z
  have hinterval : Ico a x ≤ᵐ[T.deltaMeasure] Ico a y := by
    exact (Ico_subset_Ico_right hxy).eventuallySubset
  rw [T.deltaIntegral_of_le T.μ hax, T.deltaIntegral_of_le T.μ (hax.trans hxy)]
  exact setIntegral_mono_set hfi hnonneg hinterval

/-- The open Hilger disc of radius `1 / γ`, centred at `-1 / γ`. -/
noncomputable def hilgerDisc (γ : ℝ) : Set ℂ :=
  if γ = 0 then {z | z.re < 0} else {z | ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹}

/-- Equivalent characterization of membership in the Hilger disc (`γ > 0`)
via `2 * Re(λ) + ‖λ‖² γ < 0` (Lemma 5.1). -/
lemma mem_hilgerDisc_iff {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    z ∈ hilgerDisc γ ↔ 2 * z.re + ‖z‖ ^ 2 * γ < 0 := by
  simp only [hilgerDisc, ite_eq_right (ne_of_gt hγ)]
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
  limsup (fun u : T ↦
    (T.deltaIntegral T.μ t₀ (u : ℝ)) / ((u : ℝ) - t₀)) atTop

set_option linter.style.haveILetI false in
private lemma tendsto_coe_atTop {T : TimeScale}
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t) :
    Tendsto (fun t : T ↦ (t : ℝ)) atTop atTop := by
  obtain ⟨t, ht, _⟩ := hUnbounded 0
  letI : Nonempty T := ⟨⟨t, ht⟩⟩
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨t, ht, hbt⟩ := hUnbounded b
  refine Filter.eventually_atTop.2 ⟨⟨t, ht⟩, ?_⟩
  intro u hu
  exact hbt.trans hu

/-- The exponential-stability region from Definition 2.12, expressed using
the real part of the cylinder transform. -/
noncomputable def expStabilityComplex (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  {z | limsup (fun u : T ↦ T.deltaIntegral
    (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
    ((u : ℝ) - t₀)) atTop < 0}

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

private lemma cylinder_real_le_quadratic {T : TimeScale} {z : ℂ} {t : ℝ}
    (hreg : T.IsRegressive (fun _ ↦ z)) (ht : t ∈ T) :
    (TimeScale.cylinder (T.μ t) z).re ≤
      z.re + ‖z‖ ^ 2 * T.μ t / 2 := by
  by_cases hμ : T.μ t = 0
  · simp [hμ]
  · have hμpos : 0 < T.μ t :=
      lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
    have hne : 1 + (T.μ t : ℂ) * z ≠ 0 := by
      simpa only [Complex.real_smul] using hreg.one_add_mu_smul_ne_zero ht
    have hnormpos : 0 < ‖1 + (T.μ t : ℂ) * z‖ :=
      norm_pos_iff.mpr hne
    let q := 2 * z.re * T.μ t + ‖z‖ ^ 2 * T.μ t ^ 2
    have hquad :
        ‖1 + (T.μ t : ℂ) * z‖ ^ 2 =
          1 + 2 * z.re * T.μ t + ‖z‖ ^ 2 * T.μ t ^ 2 := by
      simpa [quadratic] using (quadratic_eq z (T.μ t))
    have hnorm_sq : 1 + q = ‖1 + (T.μ t : ℂ) * z‖ ^ 2 := by
      rw [hquad]
      dsimp [q]
      ring
    have hq : -1 < q := by
      have h := sq_pos_of_pos hnormpos
      rw [← hnorm_sq] at h
      dsimp [q]
      linarith
    have hlog := log_growth_bound hq
    have hlog_eq : Real.log (1 + q) =
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ := by
      rw [hnorm_sq, Real.log_pow]
      norm_num
    have hlog_bound :
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ ≤ q := by
      calc
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ = Real.log (1 + q) :=
          hlog_eq.symm
        _ ≤ q := hlog
    have hdiv :
        Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t ≤ q / (2 * T.μ t) := by
      apply (div_le_div_iff₀ hμpos (mul_pos (by norm_num) hμpos)).2
      nlinarith [hlog_bound]
    calc
      (TimeScale.cylinder (T.μ t) z).re =
          TimeScale.hilgerGrowthRate (T.μ t) z := rfl
      _ = Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t :=
        TimeScale.hilgerGrowthRate_of_ne_zero hμ z
      _ ≤ q / (2 * T.μ t) := hdiv
      _ = z.re + ‖z‖ ^ 2 * T.μ t / 2 := by
        dsimp [q]
        field_simp [hμpos.ne']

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
    (_hbelow : μmin < γ) (habove : γ < μmax) :
    (1 - (z.re / ‖z‖) ^ 2) ≤ quadratic z μ ∧
      quadratic z μ ≤ quadratic z μmax := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  have hrel : 2 * z.re = -‖z‖ ^ 2 * γ := by
    field_simp [hγ.ne'] at hnorm ⊢
    nlinarith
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

lemma m_sub_M {_μmin γ μmax : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hz : z ∈ hilgerCircle γ) :
    (1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax =
      ((2 * μmax - γ) ^ 2 / (2 * γ)) * z.re := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  by_cases hz0 : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst z
    simp [quadratic]
  · have hnorm' : ‖z‖ ^ 2 = -(2 * z.re) / γ := by
      field_simp [hγ.ne'] at hnorm ⊢
      nlinarith
    have hnorm_re := congrArg (fun r : ℝ ↦ r * z.re) hnorm
    have hratio : (z.re / ‖z‖) ^ 2 = -(z.re * γ) / 2 := by
      field_simp [hz0, hγ.ne']
      field_simp [hγ.ne'] at hnorm_re
      nlinarith [hnorm_re]
    rw [quadratic_eq, hratio, hnorm']
    field_simp [hγ.ne']
    ring

/-- The strict growth numerator in the quantitative local-exclusion argument
for circles with curvature below the average graininess. -/
theorem hilgerCircle_local_exclusion_numerator
    {γ δ μmax ε : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hδ : γ < δ) (hmax : δ ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hd : 0 < 2 * μmax * (1 - δ / γ) +
      (2 * μmax - γ) ^ 2 / (2 * γ))
    (hεsmall : ε <
      (δ / γ - 1) /
        ((μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))))
    (hx : -ε < z.re) :
    0 < quadratic z μmax * (2 * z.re + ‖z‖ ^ 2 * δ) +
      ((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) *
        (2 * z.re + ‖z‖ ^ 2 * μmax) := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  have hzNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hxneg : z.re < 0 := by
    rw [mem_hilgerCircle_iff hγ] at hz
    nlinarith [sq_pos_of_pos hzNorm]
  have hγδ : 1 < δ / γ := by
    rw [lt_div_iff₀ hγ]
    linarith
  have hγmax : 1 < μmax / γ := by
    have hδmax : γ < μmax := hδ.trans_le hmax
    rw [lt_div_iff₀ hγ]
    linarith
  have hnorm' : ‖z‖ ^ 2 = -2 * z.re / γ := by
    rw [hnorm]
    ring
  have hM :
      quadratic z μmax =
        1 + 2 * z.re * μmax * (1 - μmax / γ) := by
    rw [quadratic_eq, hnorm']
    field_simp [hγ.ne']
    ring
  have hdiff := m_sub_M (_μmin := (0 : ℝ)) (μmax := μmax) hγ hz
  have hnum :
      quadratic z μmax * (2 * z.re + ‖z‖ ^ 2 * δ) +
          ((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) *
            (2 * z.re + ‖z‖ ^ 2 * μmax) =
        2 * z.re *
          ((1 - δ / γ) + z.re * (1 - μmax / γ) *
            (2 * μmax * (1 - δ / γ) +
              (2 * μmax - γ) ^ 2 / (2 * γ))) := by
    rw [hnorm', hdiff, hM]
    ring
  rw [hnum]
  have hden : 0 <
      (μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) :=
    mul_pos (sub_pos.mpr hγmax) hd
  have hsmall :
      ε * ((μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))) <
        δ / γ - 1 := by
    simpa using (lt_div_iff₀ hden).mp hεsmall
  have hxsmall : -z.re < ε := by linarith
  have hratio :
      (-z.re) * (μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) <
          δ / γ - 1 := by
    calc
      (-z.re) * (μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))
          < ε * ((μmax / γ - 1) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))) := by
              simpa [mul_assoc] using
                mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_right hxsmall (sub_pos.mpr hγmax)) hd
      _ < δ / γ - 1 := hsmall
  have hbracket :
      (1 - δ / γ) + z.re * (1 - μmax / γ) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) < 0 := by
    have hfactor :
        z.re * (1 - μmax / γ) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) =
          (-z.re) * (μmax / γ - 1) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) := by ring
    rw [hfactor]
    linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hxneg) hbracket

/-- Quantitative local exclusion on an osculating Hilger circle, together
with the quadratic bounds for graininess in `[μmin, μmax]`. -/
theorem hilgerCircle_local_exclusion
    {μmin γ δ μmax ε : ℝ} {z : ℂ}
    (hμmin : 0 ≤ μmin) (hbelow : μmin < γ) (hγ : 0 < γ)
    (hγδ : γ < δ) (hδmax : δ ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hd : 0 < 2 * μmax * (1 - δ / γ) +
      (2 * μmax - γ) ^ 2 / (2 * γ))
    (hεsmall : ε <
      (δ / γ - 1) /
        ((μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))))
    (hx : -ε < z.re) :
    (1 - (z.re / ‖z‖) ^ 2 ≤ quadratic z δ ∧
      quadratic z δ ≤ quadratic z μmax) ∧
      (1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax =
        ((2 * μmax - γ) ^ 2 / (2 * γ)) * z.re ∧
      0 < quadratic z μmax * (2 * z.re + ‖z‖ ^ 2 * δ) +
        ((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) *
          (2 * z.re + ‖z‖ ^ 2 * μmax) := by
  have hquad := quadratic_bounds hμmin (le_of_lt (hbelow.trans hγδ))
    hδmax hγ hz hbelow (hγδ.trans_le hδmax)
  have hmM := m_sub_M (_μmin := μmin) (μmax := μmax) hγ hz
  refine ⟨hquad, hmM, ?_⟩
  exact hilgerCircle_local_exclusion_numerator hγ hγδ hδmax hz hz0 hd hεsmall hx

private lemma local_quadratic_ratio_lower {m M q a b : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hmq : m ≤ q) (hqM : q ≤ M)
    (hmM : m ≤ M) (hab : a ≤ b) (hb : 0 ≤ b) :
    a / q ≥ a / m + ((m - M) / (m * M)) * b := by
  have hq : 0 < q := lt_of_lt_of_le hm hmq
  have hk : (m - M) / (m * M) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact sub_nonpos.mpr hmM
    · exact mul_nonneg hm.le hM.le
  by_cases ha : 0 ≤ a
  · have hdiv : a / M ≤ a / q :=
      (div_le_div_iff₀ hM hq).2 (mul_le_mul_of_nonneg_left hqM ha)
    have hidentity :
        a / M = a / m + ((m - M) / (m * M)) * a := by
      field_simp [hm.ne', hM.ne']
      ring
    have hreplace : ((m - M) / (m * M)) * b ≤
        ((m - M) / (m * M)) * a :=
      mul_le_mul_of_nonpos_left hab hk
    linarith
  · have hdiv : a / m ≤ a / q :=
      (div_le_div_iff₀ hm hq).2
        (mul_le_mul_of_nonpos_left hmq (le_of_lt (lt_of_not_ge ha)))
    have hcorrection : ((m - M) / (m * M)) * b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hk hb
    linarith

private lemma cylinder_real_local_lower_bound {T : TimeScale} {z : ℂ} {t γ μmin μmax : ℝ}
    (hreg : T.IsRegressive (fun _ ↦ z)) (ht : t ∈ (T : Set ℝ))
    (hμmin : 0 ≤ μmin) (hμminγ : μmin < γ) (hγ : 0 < γ)
    (hγmax : γ < μmax)
    (hμ : μmin ≤ T.μ t ∧ T.μ t ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) :
    2 * (TimeScale.cylinder (T.μ t) z).re ≥
      (2 * z.re + ‖z‖ ^ 2 * T.μ t) /
          (1 - (z.re / ‖z‖) ^ 2) +
        (((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) /
          ((1 - (z.re / ‖z‖) ^ 2) * quadratic z μmax)) *
          (2 * z.re + ‖z‖ ^ 2 * μmax) := by
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let q := quadratic z (T.μ t)
  let a := 2 * z.re + ‖z‖ ^ 2 * T.μ t
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let k := (m - M) / (m * M)
  have hquadmax := quadratic_bounds hμmin
    (le_of_lt (hμminγ.trans hγmax)) le_rfl hγ hz hμminγ hγmax
  have hM : 0 < M := lt_of_lt_of_le hm hquadmax.1
  have hmb : m ≤ M := hquadmax.1
  have hqbounds : m ≤ q ∧ q ≤ M := by
    simpa [m, M, q] using
      quadratic_bounds hμmin hμ.1 hμ.2 hγ hz hμminγ hγmax
  have hγcircle := (mem_hilgerCircle_iff hγ).mp hz
  have hbEq : b = ‖z‖ ^ 2 * (μmax - γ) := by
    dsimp [b]
    nlinarith [hγcircle]
  have hb : 0 ≤ b := by
    rw [hbEq]
    exact mul_nonneg (sq_nonneg ‖z‖)
      (le_of_lt (sub_pos.mpr hγmax))
  have hμprod := mul_le_mul_of_nonneg_left hμ.2 (sq_nonneg ‖z‖)
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [hμprod]
  have hratio :
      a / q ≥ a / m + k * b := by
    exact local_quadratic_ratio_lower hm hM hqbounds.1 hqbounds.2 hmb hab hb
  by_cases hμzero : T.μ t = 0
  · have hqzero : q = 1 := by simp [q, quadratic, hμzero]
    have hazero : a = 2 * z.re := by simp [a, hμzero]
    have hczero : (TimeScale.cylinder (T.μ t) z).re = z.re := by
      simp [TimeScale.cylinder, hμzero]
    rw [hqzero, hazero] at hratio
    simpa [m, M, k, b, hczero, hμzero] using hratio
  · have hμpos : 0 < T.μ t :=
      lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμzero)
    have hne : 1 + (T.μ t : ℂ) * z ≠ 0 := by
      simpa only [Complex.real_smul] using hreg.one_add_mu_smul_ne_zero ht
    have hnormpos : 0 < ‖1 + (T.μ t : ℂ) * z‖ :=
      norm_pos_iff.mpr hne
    have hqpos : 0 < q := lt_of_lt_of_le hm hqbounds.1
    have hqnorm :
        q = ‖1 + (T.μ t : ℂ) * z‖ ^ 2 := by
      simp [q, quadratic]
    have hqexp : 1 + T.μ t * a = q := by
      calc
        1 + T.μ t * a =
            1 + 2 * z.re * T.μ t + ‖z‖ ^ 2 * (T.μ t) ^ 2 := by
              dsimp [a]
              ring
        _ = quadratic z (T.μ t) := (quadratic_eq z (T.μ t)).symm
        _ = q := rfl
    have hinv := log_growth_bound
      (x := q⁻¹ - 1) (by have := inv_pos.mpr hqpos; linarith)
    have hlog : 1 - q⁻¹ ≤ Real.log q := by
      rw [show 1 + (q⁻¹ - 1) = q⁻¹ by ring, Real.log_inv] at hinv
      linarith
    have hlogmul : q - 1 ≤ q * Real.log q := by
      have h := mul_le_mul_of_nonneg_left hlog hqpos.le
      have hcancel : q * q⁻¹ = 1 := mul_inv_cancel₀ hqpos.ne'
      nlinarith
    have hlograte : a / q ≤ Real.log q / T.μ t := by
      apply (div_le_div_iff₀ hqpos hμpos).2
      nlinarith [hlogmul, hqexp]
    have hlognorm :
        Real.log q = 2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ := by
      rw [hqnorm, Real.log_pow]
      norm_num
    have hcyl :
        (TimeScale.cylinder (T.μ t) z).re =
          Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t := by
      calc
        _ = TimeScale.hilgerGrowthRate (T.μ t) z := rfl
        _ = _ := TimeScale.hilgerGrowthRate_of_ne_zero hμzero z
    have hraw :
        a / q ≤ 2 * (TimeScale.cylinder (T.μ t) z).re := by
      calc
        a / q ≤ Real.log q / T.μ t := hlograte
        _ = 2 * (TimeScale.cylinder (T.μ t) z).re := by
          rw [hlognorm, hcyl]
          ring
    exact hratio.trans hraw

private lemma deltaIntegral_cylinder_local_lower
    {T : TimeScale} {t₀ u γ μmin μmax : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ)) (hu : u ∈ (T : Set ℝ)) (htu : t₀ ≤ u)
    (hreg : T.IsRegressive (fun _ ↦ z))
    (hμmin : 0 ≤ μmin) (hμminγ : μmin < γ) (hγ : 0 < γ)
    (hγmax : γ < μmax)
    (hμ : ∀ t ∈ (T : Set ℝ), μmin ≤ T.μ t ∧ T.μ t ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) :
    let m := 1 - (z.re / ‖z‖) ^ 2
    let M := quadratic z μmax
    let b := 2 * z.re + ‖z‖ ^ 2 * μmax
    2 * T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u ≥
      (2 * z.re / m + ((m - M) / (m * M)) * b) * (u - t₀) +
        (‖z‖ ^ 2 / m) * T.deltaIntegral T.μ t₀ u := by
  dsimp only
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let c := 2 * z.re / m + ((m - M) / (m * M)) * b
  let d := ‖z‖ ^ 2 / m
  have hcyl : T.IsRdContinuous
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) :=
    (T.isRdContinuous_cylinder hreg.rdContinuous).comp_continuous
      Complex.continuous_re
  have hdouble : T.IsRdContinuous
      (fun t ↦ 2 * (TimeScale.cylinder (T.μ t) z).re) :=
    (isRdContinuous_const T _).mul hcyl
  have hscale : T.IsRdContinuous (fun t ↦ d * T.μ t) :=
    (isRdContinuous_const T _).mul T.isRdContinuous_mu
  have hlinear : T.IsRdContinuous (fun t ↦ c + d * T.μ t) :=
    (isRdContinuous_const T _).add hscale
  have hmono := T.deltaIntegral_mono hlinear hdouble ht₀ hu htu (by
    intro t ht
    have hpoint := cylinder_real_local_lower_bound hreg ht.1 hμmin hμminγ hγ
      hγmax (hμ t ht.1) hz hz0 hm
    have hsplit :
        (2 * z.re + ‖z‖ ^ 2 * T.μ t) /
            (1 - (z.re / ‖z‖) ^ 2) =
          2 * z.re / (1 - (z.re / ‖z‖) ^ 2) +
            (‖z‖ ^ 2 / (1 - (z.re / ‖z‖) ^ 2)) * T.μ t := by
      field_simp [hm.ne']
    rw [hsplit] at hpoint
    dsimp [c, d, m, M, b]
    nlinarith [hpoint])
  have hlinear_integral :
      T.deltaIntegral (fun t ↦ c + d * T.μ t) t₀ u =
        c * (u - t₀) + d * T.deltaIntegral T.μ t₀ u := by
    rw [T.deltaIntegral_add (isRdContinuous_const T _) hscale ht₀ hu,
      T.deltaIntegral_const ht₀ hu c,
      T.deltaIntegral_const_mul d T.μ t₀ u]
    simp only [smul_eq_mul]
    ring
  have hdouble_integral :
      T.deltaIntegral
        (fun t ↦ 2 * (TimeScale.cylinder (T.μ t) z).re) t₀ u =
        2 * T.deltaIntegral
          (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u := by
    exact T.deltaIntegral_const_mul 2
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u
  rw [hlinear_integral, hdouble_integral] at hmono
  simpa [c, d, m, M, b] using hmono

noncomputable def IsMeanStationary (T : TimeScale) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v ≤ K

private lemma deltaIntegral_mu_sub_const {T : TimeScale} {δ u v : ℝ}
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) :
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v =
      T.deltaIntegral T.μ u v - δ * (v - u) := by
  rw [T.deltaIntegral_sub T.isRdContinuous_mu (isRdContinuous_const T δ) hu hv,
    T.deltaIntegral_const hu hv δ]
  simp only [smul_eq_mul]
  ring

private lemma deltaIntegral_cylinder_le {T : TimeScale} {z : ℂ}
    (hreg : T.IsRegressive (fun _ ↦ z)) {u v : ℝ}
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) (huv : u ≤ v) :
    T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v ≤
      z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v := by
  have hcyl : T.IsRdContinuous (fun s ↦ TimeScale.cylinder (T.μ s) z) :=
    T.isRdContinuous_cylinder hreg.rdContinuous
  have hreal : T.IsRdContinuous (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) :=
    hcyl.comp_continuous Complex.continuous_re
  have hlinear : T.IsRdContinuous
      (fun s ↦ z.re + (‖z‖ ^ 2 / 2) * T.μ s) :=
    (isRdContinuous_const T _).add
      ((isRdContinuous_const T _).mul T.isRdContinuous_mu)
  have hscale : T.IsRdContinuous
      (fun s ↦ (‖z‖ ^ 2 / 2) * T.μ s) :=
    (isRdContinuous_const T _).mul T.isRdContinuous_mu
  have hmono := T.deltaIntegral_mono hreal hlinear hu hv huv (by
    intro s ⟨hsT, _⟩
    have hs := cylinder_real_le_quadratic hreg hsT
    nlinarith)
  have hsplit :
      T.deltaIntegral (fun s ↦ z.re + (‖z‖ ^ 2 / 2) * T.μ s) u v =
        z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v := by
    rw [T.deltaIntegral_add (isRdContinuous_const T _) hscale hu hv,
      T.deltaIntegral_const hu hv z.re,
      T.deltaIntegral_const_mul (‖z‖ ^ 2 / 2) T.μ u v]
    simp only [smul_eq_mul]
    ring
  rw [hsplit] at hmono
  exact hmono

private lemma hilgerCircle_radius_positive
    {γ δ μmax ε : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hδmax : δ ≤ μmax)
    (hd : 0 < 2 * μmax * (1 - δ / γ) +
      (2 * μmax - γ) ^ 2 / (2 * γ))
    (hεsmall : ε <
      (δ / γ - 1) /
        ((μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)))
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0) (hx : -ε < z.re) :
    ε < 2 / γ ∧ 0 < 1 - (z.re / ‖z‖) ^ 2 := by
  let D := 2 * μmax * (1 - δ / γ) +
    (2 * μmax - γ) ^ 2 / (2 * γ)
  let q := μmax / γ - 1
  have hγmax : γ < μmax := hγδ.trans_le hδmax
  have hDform : D = γ / 2 + 2 * μmax * (μmax - δ) / γ := by
    dsimp [D]
    field_simp [hγ.ne']
    ring
  have hDlower : γ / 2 ≤ D := by
    rw [hDform]
    have hμmaxpos : 0 < μmax := hγ.trans hγmax
    have hterm : 0 ≤ 2 * μmax * (μmax - δ) / γ :=
      div_nonneg (mul_nonneg (le_of_lt (mul_pos (by norm_num) hμmaxpos))
        (sub_nonneg.mpr hδmax)) (le_of_lt hγ)
    linarith
  have hqpos : 0 < q := by
    dsimp [q]
    rw [sub_pos]
    apply (lt_div_iff₀ hγ).2
    change 1 * γ < μmax
    nlinarith [hγmax]
  have hpq : δ / γ - 1 ≤ q := by
    dsimp [q]
    have hdiv : δ / γ ≤ μmax / γ :=
      (div_le_div_iff₀ hγ hγ).2
        (mul_le_mul_of_nonneg_right hδmax hγ.le)
    linarith
  have hqD : q * γ ≤ 2 * q * D := by
    have hmul := mul_le_mul_of_nonneg_left hDlower hqpos.le
    nlinarith [hmul]
  have hqbound : q ≤ (2 / γ) * (q * D) := by
    rw [show (2 / γ) * (q * D) = (2 * q * D) / γ by ring]
    exact (le_div_iff₀ hγ).2 (by simpa [mul_assoc] using hqD)
  have hthreshold :
      (δ / γ - 1) / (q * D) ≤ 2 / γ := by
    apply (div_le_iff₀ (mul_pos hqpos hd)).2
    exact hpq.trans hqbound
  have hεradius : ε < 2 / γ := by
    have h := lt_of_lt_of_le hεsmall hthreshold
    simpa [q, D] using h
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hratio : (z.re / ‖z‖) ^ 2 = -(z.re * γ) / 2 := by
    have hnorm := mem_hilgerCircle_norm_sq hγ hz
    have hnormRe := congrArg (fun r : ℝ ↦ r * z.re) hnorm
    field_simp [hnormpos.ne', hγ.ne']
    field_simp [hγ.ne'] at hnormRe
    nlinarith [hnormRe]
  have hmform : 1 - (z.re / ‖z‖) ^ 2 = 1 + z.re * γ / 2 := by
    rw [hratio]
    ring
  have hxlower : -(2 / γ) < z.re := (neg_lt_neg hεradius).trans hx
  have hmul : -2 < z.re * γ := by
    calc
      -2 = -(2 / γ) * γ := by field_simp [hγ.ne']
      _ < z.re * γ := mul_lt_mul_of_pos_right hxlower hγ
  rw [hmform]
  constructor
  · exact hεradius
  · nlinarith

private lemma hilgerCircle_nonreal
    {γ : ℝ} {z : ℂ} (hγ : 0 < γ)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) : z.im ≠ 0 := by
  intro him
  have hcircle := (mem_hilgerCircle_iff hγ).mp hz
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply, him] at hs
  have hnormReal : ‖z‖ ^ 2 = z.re ^ 2 := by nlinarith [hs]
  have hfactor : z.re * (2 + z.re * γ) = 0 := by
    rw [hnormReal] at hcircle
    nlinarith [hcircle]
  rcases mul_eq_zero.mp hfactor with hxzero | hxeq
  · apply hz0
    ext <;> simp [hxzero, him]
  · have hzero : 1 - (z.re / ‖z‖) ^ 2 = 0 := by
      have hzmul : z.re * γ = -2 := by linarith [hxeq]
      have hratio : (z.re / ‖z‖) ^ 2 = 1 := by
        rw [div_pow]
        have hnormsqpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnormpos
        have hnormsqne : ‖z‖ ^ 2 ≠ 0 := hnormsqpos.ne'
        field_simp [hnormsqne]
        nlinarith [hnormReal]
      rw [hratio]
      norm_num
    exact (ne_of_gt hm) hzero

private lemma cylinder_integral_upper_eventually
    {T : TimeScale} {t₀ μmax : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax)
    (hreg : T.IsRegressive (fun _ ↦ z))
    (huEventually : ∀ᶠ u : T in atTop, t₀ < (u : ℝ)) :
    ∀ᶠ u : T in atTop,
      T.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
          ((u : ℝ) - t₀) ≤ z.re + ‖z‖ ^ 2 * μmax / 2 := by
  filter_upwards [huEventually] with u hu
  have hden : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
  have hmu := T.deltaIntegral_mono T.isRdContinuous_mu
    (isRdContinuous_const T μmax) ht₀ u.property hu.le (by
      intro t ht
      exact hμ t ht.1)
  rw [T.deltaIntegral_const ht₀ u.property μmax] at hmu
  have hmu' :
      T.deltaIntegral T.μ t₀ (u : ℝ) ≤ μmax * ((u : ℝ) - t₀) := by
    simpa [smul_eq_mul, mul_comm] using hmu
  have hcyl := deltaIntegral_cylinder_le hreg ht₀ u.property hu.le
  have hcoeff : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
  have hbound :
      T.deltaIntegral
          (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) ≤
        (z.re + ‖z‖ ^ 2 * μmax / 2) * ((u : ℝ) - t₀) := by
    calc
      _ ≤ z.re * ((u : ℝ) - t₀) +
          (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ t₀ (u : ℝ) := hcyl
      _ = (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ t₀ (u : ℝ) +
          z.re * ((u : ℝ) - t₀) := by ring
      _ ≤ (‖z‖ ^ 2 / 2) * (μmax * ((u : ℝ) - t₀)) +
          z.re * ((u : ℝ) - t₀) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hmu' hcoeff)
          (z.re * ((u : ℝ) - t₀))
      _ = _ := by ring
  rw [div_le_iff₀ hden]
  exact hbound

set_option linter.style.haveILetI false

/-- Near a Hilger circle of curvature below the average graininess, the
cylinder-integral growth has nonnegative limsup. Thus the local part of the
osculating-circle argument lies outside the exponential-stability region. -/
theorem not_mem_expStability_of_mem_hilgerCircle
    {T : TimeScale} {t₀ γ δ μmin μmax ε : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hδ : δ = avgGraininess T t₀)
    (hμ : ∀ t ∈ (T : Set ℝ), μmin ≤ T.μ t ∧ T.μ t ≤ μmax)
    (hμmin : 0 ≤ μmin) (hμminγ : μmin < γ) (hγ : 0 < γ)
    (hγδ : γ < δ) (hδmax : δ ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hd : 0 < 2 * μmax * (1 - δ / γ) +
      (2 * μmax - γ) ^ 2 / (2 * γ))
    (hεsmall : ε <
      (δ / γ - 1) /
        ((μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))))
    (hx : -ε < z.re)
    (hreg : T.IsRegressive (fun _ ↦ z)) :
    0 ≤ limsup (fun u : T ↦
      T.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀)) atTop ∧
      z ∉ expStability T t₀ := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have hγmax : γ < μmax := hγδ.trans_le hδmax
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let k := (m - M) / (m * M)
  let c := 2 * z.re / m + k * b
  let d := ‖z‖ ^ 2 / m
  let P := M * (2 * z.re + ‖z‖ ^ 2 * δ) + (m - M) * b
  let η := P / (2 * M * ‖z‖ ^ 2)
  have hradius := hilgerCircle_radius_positive hγ hγδ hδmax hd hεsmall hz hz0 hx
  have hm : 0 < m := by simpa [m] using hradius.2
  have hquadmax := quadratic_bounds hμmin
    (le_of_lt (hμminγ.trans hγmax)) le_rfl hγ hz hμminγ hγmax
  have hM : 0 < M := lt_of_lt_of_le hm hquadmax.1
  have hP : 0 < P := by
    have hlocal := hilgerCircle_local_exclusion hμmin hμminγ hγ
      hγδ hδmax hz hz0 hd hεsmall hx
    simpa [P, m, M, b] using hlocal.2.2
  have hnormsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnormpos
  have hdpos : 0 < d := div_pos hnormsq hm
  have hηden : 0 < 2 * M * ‖z‖ ^ 2 :=
    mul_pos (mul_pos (by norm_num) hM) hnormsq
  have hη : 0 < η := by
    dsimp [η]
    exact div_pos hP hηden
  have hFδ : c + d * δ = P / (m * M) := by
    dsimp [c, d, k, P]
    field_simp [hm.ne', hM.ne'] <;> ring
  have hdη : d * η = P / (2 * m * M) := by
    dsimp [d, η]
    field_simp [hm.ne', hM.ne', hnormsq.ne'] <;> ring
  let A : T → ℝ := fun u ↦
    T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)
  let G : T → ℝ := fun u ↦
    T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀)
  have hcoe := tendsto_coe_atTop hUnbounded
  have huEventually : ∀ᶠ u : T in atTop, t₀ < (u : ℝ) :=
    hcoe.eventually (eventually_gt_atTop t₀)
  have hA_nonneg : ∀ᶠ u : T in atTop, 0 ≤ A u := by
    filter_upwards [huEventually] with u hu
    have hI : 0 ≤ T.deltaIntegral T.μ t₀ (u : ℝ) := by
      rw [T.deltaIntegral_of_le T.μ hu.le]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t ht
      exact le_trans hμmin (hμ t ht).1
    have hden : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    exact div_nonneg (by simpa [A] using hI) hden.le
  have hAunder : (atTop : Filter T).IsCoboundedUnder (· ≤ ·) A :=
    IsCoboundedUnder.of_frequently_ge hA_nonneg.frequently
  have hAlimsup : limsup A atTop = δ := by
    change avgGraininess T t₀ = δ
    exact hδ.symm
  have hAfrequent : ∃ᶠ u : T in atTop, δ - η < A u :=
    frequently_lt_of_lt_limsup hAunder (by rw [hAlimsup]; linarith)
  have hmarginDen : 0 < 2 * m * M :=
    mul_pos (mul_pos (by norm_num) hm) hM
  have hmargin : 0 < P / (2 * m * M) := div_pos hP hmarginDen
  have hFnear : ∀ {u : T}, δ - η < A u →
      P / (2 * m * M) < c + d * A u := by
    intro u hAu
    have hmul := mul_lt_mul_of_pos_left hAu hdpos
    rw [mul_sub] at hmul
    have hdδ : d * δ = P / (m * M) - c := by linarith [hFδ]
    rw [hdδ, hdη] at hmul
    have hsplit : P / (m * M) - P / (2 * m * M) =
        P / (2 * m * M) := by
      field_simp [hm.ne', hM.ne'] <;> ring
    linarith [hmul, hsplit]
  have hG_upper_eventually := cylinder_integral_upper_eventually ht₀
    (fun t ht ↦ (hμ t ht).2) hreg huEventually
  have hGupper : (atTop : Filter T).IsBoundedUnder (· ≤ ·) G :=
    ⟨z.re + ‖z‖ ^ 2 * μmax / 2, hG_upper_eventually⟩
  have hGfrequent : ∃ᶠ u : T in atTop, 0 ≤ G u := by
    apply (hAfrequent.and_eventually huEventually).mono
    intro u ⟨hAu, hu⟩
    have hden : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    have hAeq :
        T.deltaIntegral T.μ t₀ (u : ℝ) = A u * ((u : ℝ) - t₀) := by
      dsimp [A]
      field_simp [hden.ne']
    have hI := deltaIntegral_cylinder_local_lower ht₀ u.property hu.le hreg
      hμmin hμminγ hγ hγmax hμ hz hz0 hm
    rw [hAeq] at hI
    have hIalign :
        (2 * z.re / m + ((m - M) / (m * M)) * b) *
            ((u : ℝ) - t₀) +
          (‖z‖ ^ 2 / m) * (A u * ((u : ℝ) - t₀)) =
        (c + d * A u) * ((u : ℝ) - t₀) := by
      dsimp [c, d, k, m, M, b]
      ring
    have hI' :
        (c + d * A u) * ((u : ℝ) - t₀) ≤
          2 * T.deltaIntegral
            (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) := by
      rw [← hIalign]
      exact hI
    have hlower := hFnear hAu
    have hintegral :
        P / (2 * m * M) * ((u : ℝ) - t₀) <
          2 * T.deltaIntegral
            (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hlower hden
      exact hmul.trans_le hI'
    have hmarginpos := mul_pos hmargin hden
    have hIpos : 0 < T.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) := by
      linarith [hmarginpos, hintegral]
    exact le_of_lt (div_pos hIpos hden)
  have hlim : 0 ≤ limsup G atTop :=
    le_limsup_of_frequently_le hGfrequent hGupper
  have hz_nonreal := hilgerCircle_nonreal hγ hz hz0 (by simpa [m] using hm)
  have hnotComplex : z ∉ expStabilityComplex T t₀ := by
    change ¬ limsup G atTop < 0
    linarith
  have hnotReal : z ∉ Complex.ofReal '' expStabilityReal T := by
    rintro ⟨r, hr⟩
    exact hz_nonreal (by rw [← hr]; simp)
  refine ⟨?_, ?_⟩
  · simpa [G] using hlim
  · change z ∉ expStabilityComplex T t₀ ∪
      (Complex.ofReal '' expStabilityReal T)
    exact not_mem_union.mpr ⟨hnotComplex, hnotReal⟩

private lemma deltaExp_norm_le_mean_stationary {T : TimeScale} {u v δ K : ℝ}
    {z : ℂ} (hreg : T.IsRegressive (fun _ ↦ z))
    (hmeanBound : ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
      T.deltaIntegral (fun s ↦ T.μ s - δ) u v ≤ K)
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) (huv : u ≤ v) :
    ‖T.deltaExp (fun _ ↦ z) v u‖ ≤
      Real.exp ((z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) +
        (‖z‖ ^ 2 / 2) * K) := by
  have hmu : T.deltaIntegral T.μ u v ≤ δ * (v - u) + K := by
    have h := hmeanBound u hu v hv huv
    rw [deltaIntegral_mu_sub_const hu hv] at h
    linarith
  have hgrowth := deltaIntegral_cylinder_le hreg hu hv huv
  have hgrowth' :
      T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v ≤
        (z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) +
          (‖z‖ ^ 2 / 2) * K := by
    have hq : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
    calc
      T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v
          ≤ z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v :=
            hgrowth
      _ ≤ z.re * (v - u) + (‖z‖ ^ 2 / 2) * (δ * (v - u) + K) :=
        by
          simpa [add_comm] using
            add_le_add_left (mul_le_mul_of_nonneg_left hmu hq) (z.re * (v - u))
      _ = (z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) +
          (‖z‖ ^ 2 / 2) * K := by ring
  have hcyl : T.IsRdContinuous (fun s ↦ TimeScale.cylinder (T.μ s) z) :=
    T.isRdContinuous_cylinder hreg.rdContinuous
  have hRe :
      (T.deltaIntegral (fun s ↦ TimeScale.cylinder (T.μ s) z) u v).re =
        T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v := by
    rw [T.deltaIntegral_of_le _ huv, T.deltaIntegral_of_le _ huv]
    exact (Complex.reCLM.integral_comp_comm (hcyl.integrableOn_Ico hu hv)).symm
  unfold TimeScale.deltaExp
  rw [Complex.norm_exp, hRe]
  exact Real.exp_le_exp.mpr hgrowth'

lemma meanStationary_iff {T : TimeScale} {t₀ δ : ℝ}
    (hδ : δ = avgGraininess T t₀) :
    IsMeanStationary T δ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
        T.deltaIntegral T.μ u v - δ * (v - u) ≤ K := by
  subst δ
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, ?_⟩
    intro u hu v hv huv
    rw [← deltaIntegral_mu_sub_const hu hv]
    exact hbound u hu v hv huv
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, ?_⟩
    intro u hu v hv huv
    rw [deltaIntegral_mu_sub_const hu hv]
    exact hbound u hu v hv huv

/-- Lemma 5.5: the mean-stationarity bound is equivalently a uniform upper
convergence-rate bound on every nonempty interval. -/
lemma meanStationary_iff_rate {T : TimeScale} {t₀ δ : ℝ}
    (hδ : δ = avgGraininess T t₀) :
    IsMeanStationary T δ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u < v →
        (1 / (v - u)) * T.deltaIntegral T.μ u v - δ ≤ K / (v - u) := by
  rw [meanStationary_iff hδ]
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, ?_⟩
    intro u hu v hv huv
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hrate :
        (1 / (v - u)) * T.deltaIntegral T.μ u v - δ =
          (T.deltaIntegral T.μ u v - δ * (v - u)) / (v - u) := by
        field_simp [ne_of_gt hpos]
    rw [hrate]
    apply (div_le_div_iff₀ hpos hpos).2
    exact mul_le_mul_of_nonneg_right (hbound u hu v hv huv.le) hpos.le
  · rintro ⟨K, hK, hrate⟩
    refine ⟨K, hK, ?_⟩
    intro u hu v hv huv
    by_cases huv' : u < v
    · have hpos : 0 < v - u := sub_pos.mpr huv'
      have hrate' := hrate u hu v hv huv'
      have hrate_eq :
          (1 / (v - u)) * T.deltaIntegral T.μ u v - δ =
            (T.deltaIntegral T.μ u v - δ * (v - u)) / (v - u) := by
        field_simp [ne_of_gt hpos]
      rw [hrate_eq] at hrate'
      have hmul := (div_le_iff₀ hpos).1 hrate'
      have hcancel : K / (v - u) * (v - u) = K := by
        field_simp [ne_of_gt hpos]
      rw [hcancel] at hmul
      exact hmul
    · have huv_eq : u = v := le_antisymm huv (le_of_not_gt huv')
      subst v
      simpa using hK

def IsPeriodic (T : TimeScale) (P : ℝ) : Prop :=
  0 < P ∧ (∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)) ∧
    ∀ t ∈ (T : Set ℝ), T.μ (t + P) = T.μ t

private lemma hasDeltaDerivAt_shift_period {T : TimeScale} {P t : ℝ}
    (hper : IsPeriodic T P) (ht : t ∈ (T : Set ℝ)) {f f' : ℝ → ℝ}
    (hderiv : T.HasDeltaDerivAt f (f' (t + P)) (t + P))
    (hperiodic : f' (t + P) = f' t) :
    T.HasDeltaDerivAt (fun s ↦ f (s + P)) (f' t) t := by
  have hσ : T.σ (t + P) = T.σ t + P := by
    have hμ := hper.2.2 t ht
    change T.σ (t + P) - (t + P) = T.σ t - t at hμ
    linarith
  have hshift : Tendsto (fun s : ℝ ↦ s + P)
      (𝓝[(T : Set ℝ)] t) (𝓝[(T : Set ℝ)] (t + P)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (continuousAt_id.add
        (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ P) t)).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hper.2.1 s hs
  intro ε hε
  have hderiv' := hderiv ε hε
  filter_upwards [hshift.eventually hderiv'] with s hs
  have hgap : T.σ (t + P) - (s + P) = T.σ t - s := by
    rw [hσ]
    ring
  simpa [hσ, hgap, hperiodic] using hs

private lemma deltaIntegral_period_eq {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ))
    {a b : ℝ} (ha : a ∈ (T : Set ℝ)) (hb : b ∈ (T : Set ℝ)) :
    T.deltaIntegral T.μ a (a + P) = T.deltaIntegral T.μ b (b + P) := by
  let F : ℝ → ℝ := fun s ↦ T.deltaIntegral T.μ t₀ s
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt F (T.μ t) t := by
    intro t ht
    simpa [F] using
      T.hasDeltaDerivAt_deltaIntegral T.isRdContinuous_mu ht₀ (T.kappa_subset ht)
  have hzero : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt (fun s ↦ F (s + P) - F s) 0 t := by
    intro t ht
    have htT := T.kappa_subset ht
    have htP := hper.2.1 t htT
    have ht2P := hper.2.1 (t + P) htP
    have htPk : t + P ∈ T.kappa :=
      T.mem_kappa_of_lt htP ht2P (by linarith [hper.1])
    have hshift := hasDeltaDerivAt_shift_period hper htT
      (hF (t + P) htPk) (hper.2.2 t htT)
    simpa using hshift.sub (hF t ht)
  have hconst := T.eq_of_hasDeltaDerivAt_zero
    (f := fun s ↦ F (s + P) - F s) ha hb hzero
  have hFa : T.deltaIntegral T.μ a (a + P) = F (a + P) - F a := by
    simpa [F] using
      T.deltaIntegral_eq_sub_of_hasDeltaDerivAt T.isRdContinuous_mu hF ha
        (hper.2.1 a ha)
  have hFb : T.deltaIntegral T.μ b (b + P) = F (b + P) - F b := by
    simpa [F] using
      T.deltaIntegral_eq_sub_of_hasDeltaDerivAt T.isRdContinuous_mu hF hb
        (hper.2.1 b hb)
  rw [hFa, hFb]
  exact hconst

private lemma mem_add_nat_period {T : TimeScale} {P u : ℝ}
    (hper : IsPeriodic T P) (hu : u ∈ (T : Set ℝ)) (n : ℕ) :
    u + (n : ℝ) * P ∈ (T : Set ℝ) := by
  induction n with
  | zero =>
      simpa using hu
  | succ n ih =>
      have hnext := hper.2.1 (u + (n : ℝ) * P) ih
      convert hnext using 1
      push_cast
      ring

private lemma deltaIntegral_mu_period_sum {T : TimeScale} {P t₀ u : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ))
    (hu : u ∈ (T : Set ℝ)) (n : ℕ) :
    T.deltaIntegral T.μ u (u + (n : ℝ) * P) =
      (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
  let a : ℕ → ℝ := fun n ↦ u + (n : ℝ) * P
  have ha_succ (n : ℕ) : a (n + 1) = a n + P := by
    dsimp [a]
    push_cast
    ring
  have ha_mem : ∀ n : ℕ, a n ∈ (T : Set ℝ) := by
    intro n
    simpa [a] using mem_add_nat_period hper hu n
  have hchunk (n : ℕ) :
      T.deltaIntegral T.μ (a n) (a (n + 1)) =
        T.deltaIntegral T.μ t₀ (t₀ + P) := by
    rw [ha_succ]
    exact deltaIntegral_period_eq hper ht₀ (ha_mem n) ht₀
  have hsum (n : ℕ) :
      T.deltaIntegral T.μ u (a n) =
        (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
    induction n with
    | zero =>
        simp [a]
    | succ n ih =>
        have hadd := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
          hu (ha_mem n) (ha_mem (n + 1))
        calc
          T.deltaIntegral T.μ u (a (n + 1)) =
              T.deltaIntegral T.μ u (a n) +
                T.deltaIntegral T.μ (a n) (a (n + 1)) := hadd.symm
          _ = (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) +
                T.deltaIntegral T.μ t₀ (t₀ + P) := by rw [ih, hchunk]
          _ = ((n + 1 : ℕ) : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
                push_cast
                ring
  simpa [a] using hsum n

set_option linter.style.haveILetI false in
private lemma avgGraininess_eq_period_average {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ)) :
    avgGraininess T t₀ = T.deltaIntegral T.μ t₀ (t₀ + P) / P := by
  let C := T.deltaIntegral T.μ t₀ (t₀ + P)
  have hpoint (n : ℕ) : t₀ + (n : ℝ) * P ∈ (T : Set ℝ) :=
    mem_add_nat_period hper ht₀ n
  have hsum (n : ℕ) :
      T.deltaIntegral T.μ t₀ (t₀ + (n : ℝ) * P) = (n : ℝ) * C := by
    simpa [C] using deltaIntegral_mu_period_sum hper ht₀ ht₀ n
  have hC : 0 ≤ C := by
    have h := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ))
      T.isRdContinuous_mu ht₀ (hpoint 1)
      (by have hp : 0 ≤ (1 : ℝ) * P := mul_nonneg (by norm_num) hper.1.le
          simpa using add_le_add_left hp t₀) (by
        intro t ht
        exact T.mu_nonneg t)
    rw [T.deltaIntegral_const ht₀ (hpoint 1) (0 : ℝ), smul_zero] at h
    simpa [C] using h
  have hrecip : Tendsto (fun x : ℝ ↦ C / (x - t₀)) atTop (𝓝 0) := by
    have hden : Tendsto (fun x : ℝ ↦ x - t₀) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [eventually_gt_atTop (b + t₀)] with x hx
      linarith
    exact tendsto_const_nhds.div_atTop hden
  have hratio_bound (x : ℝ) (hx : t₀ < x) :
      |T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P| ≤ C / (x - t₀) := by
    let n : ℕ := ⌊(x - t₀) / P⌋₊
    have hD : 0 < x - t₀ := sub_pos.mpr hx
    have hDover : 0 ≤ (x - t₀) / P := div_nonneg hD.le hper.1.le
    have hnlo : (n : ℝ) ≤ (x - t₀) / P := by
      simpa [n] using Nat.floor_le hDover
    have hnhi : (x - t₀) / P < (n : ℝ) + 1 := by
      simpa [n] using Nat.lt_floor_add_one ((x - t₀) / P)
    have hDlo : (n : ℝ) * P ≤ x - t₀ := by
      calc
        (n : ℝ) * P ≤ ((x - t₀) / P) * P :=
          mul_le_mul_of_nonneg_right hnlo hper.1.le
        _ = x - t₀ := by field_simp [hper.1.ne']
    have hDhi : x - t₀ < ((n : ℝ) + 1) * P :=
      (div_lt_iff₀ hper.1).mp hnhi
    let a := t₀ + (n : ℝ) * P
    let b := t₀ + ((n + 1 : ℕ) : ℝ) * P
    have hb : b ∈ (T : Set ℝ) := by simpa [b] using hpoint (n + 1)
    have hta : t₀ ≤ a := by
      dsimp [a]
      exact le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) hper.1.le)
    have hax : a ≤ x := by
      dsimp [a]
      linarith
    have hxb : x ≤ b := by
      dsimp [b]
      have hbound := (sub_le_iff_le_add).mp hDhi.le
      push_cast at hbound ⊢
      linarith
    have hIlo := deltaIntegral_mu_mono_bounded ht₀ hb hta hax hxb
    have hIhi := deltaIntegral_mu_mono_bounded ht₀ hb
      (le_of_lt (by linarith : t₀ < x)) hxb le_rfl
    rw [hsum n] at hIlo
    rw [hsum (n + 1)] at hIhi
    have hcoef : 0 ≤ C / P := div_nonneg hC hper.1.le
    have hcenter_lo : (n : ℝ) * C ≤ C / P * (x - t₀) := by
      have hmul := mul_le_mul_of_nonneg_left hDlo hcoef
      have heq : C / P * ((n : ℝ) * P) = (n : ℝ) * C := by
        field_simp [hper.1.ne']
      rw [heq] at hmul
      exact hmul
    have hcenter_hi : C / P * (x - t₀) ≤ ((n + 1 : ℕ) : ℝ) * C := by
      have hmul := mul_le_mul_of_nonneg_left hDhi.le hcoef
      have heq : C / P * (((n : ℝ) + 1) * P) =
          ((n + 1 : ℕ) : ℝ) * C := by
        field_simp [hper.1.ne']
        push_cast
        rfl
      rw [heq] at hmul
      exact hmul
    have hIlo' : (n : ℝ) * C ≤ T.deltaIntegral T.μ t₀ x := by
      simpa [a, C] using hIlo
    have hIhi' : T.deltaIntegral T.μ t₀ x ≤ ((n + 1 : ℕ) : ℝ) * C := by
      simpa [b, C] using hIhi
    have hdiff :
        |T.deltaIntegral T.μ t₀ x - C / P * (x - t₀)| ≤ C := by
      rw [abs_le]
      constructor
      · push_cast at hcenter_hi
        nlinarith [hIlo', hcenter_hi]
      · push_cast at hIhi'
        nlinarith [hIhi', hcenter_lo]
    have hEq :
        T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P =
          (T.deltaIntegral T.μ t₀ x - C / P * (x - t₀)) / (x - t₀) := by
      field_simp [ne_of_gt hD]
    rw [hEq, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right hdiff hD.le
  have herror : Tendsto
      (fun x : ℝ ↦ T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrecip.neg hrecip ?_ ?_
    · filter_upwards [eventually_gt_atTop t₀] with x hx
      exact (abs_le.mp (hratio_bound x hx)).1
    · filter_upwards [eventually_gt_atTop t₀] with x hx
      exact (abs_le.mp (hratio_bound x hx)).2
  have haverage : Tendsto
      (fun x : ℝ ↦ T.deltaIntegral T.μ t₀ x / (x - t₀))
      atTop (𝓝 (C / P)) := by
    simpa using herror.add_const (C / P)
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t := by
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt ((a - t₀) / P)
    have hle : a ≤ t₀ + (n : ℝ) * P := by
      have h := (div_lt_iff₀ hper.1).mp hn
      linarith
    exact ⟨t₀ + (n : ℝ) * P, hpoint n, hle⟩
  have haverage' := haverage.comp (tendsto_coe_atTop hUnbounded)
  change limsup (fun u : T ↦
    T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)) atTop =
      T.deltaIntegral T.μ t₀ (t₀ + P) / P
  exact haverage'.limsup_eq

lemma isMeanStationary_of_periodic {T : TimeScale} {P t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ)) (hper : IsPeriodic T P) :
    IsMeanStationary T (avgGraininess T t₀) := by
  have havg := avgGraininess_eq_period_average hper ht₀
  let C := T.deltaIntegral T.μ t₀ (t₀ + P)
  have hC : 0 ≤ C := by
    have hmono := deltaIntegral_mu_mono_bounded ht₀
      (hper.2.1 t₀ ht₀) le_rfl (le_add_of_nonneg_right hper.1.le) le_rfl
    simpa [C] using hmono
  rw [meanStationary_iff (δ := avgGraininess T t₀) rfl]
  refine ⟨C, hC, ?_⟩
  intro u hu v hv huv
  let n : ℕ := ⌊(v - u) / P⌋₊
  let a := u + (n : ℝ) * P
  have ha : a ∈ (T : Set ℝ) := by
    simpa [a] using mem_add_nat_period hper hu n
  have hnP : (n : ℝ) * P ≤ v - u := by
    have hn := Nat.floor_le (show 0 ≤ (v - u) / P by
      exact div_nonneg (sub_nonneg.mpr huv) hper.1.le)
    rw [le_div_iff₀ hper.1] at hn
    nlinarith
  have hnhi : (v - u) / P < (n : ℝ) + 1 := by
    simpa [n] using Nat.lt_floor_add_one ((v - u) / P)
  have hDhi : v - u < ((n : ℝ) + 1) * P :=
    (div_lt_iff₀ hper.1).mp hnhi
  have hav : a ≤ v := by
    dsimp [a]
    linarith
  have hvb : v ≤ a + P := by
    dsimp [a]
    have hbound := (sub_le_iff_le_add).mp hDhi.le
    linarith
  have hb : a + P ∈ (T : Set ℝ) := by
    change u + (n : ℝ) * P + P ∈ (T : Set ℝ)
    convert mem_add_nat_period hper hu (n + 1) using 1
    push_cast
    ring
  have hperiod : T.deltaIntegral T.μ a (a + P) = C := by
    exact deltaIntegral_period_eq hper ht₀ ha ht₀
  have hrem : T.deltaIntegral T.μ a v ≤ C := by
    have hmono := deltaIntegral_mu_mono_bounded ha hb hav hvb le_rfl
    rw [hperiod] at hmono
    exact hmono
  have hsum : T.deltaIntegral T.μ u a =
      (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
    exact deltaIntegral_mu_period_sum hper ht₀ hu n
  have hsplit : T.deltaIntegral T.μ u v =
      (n : ℝ) * C + T.deltaIntegral T.μ a v := by
    calc
      T.deltaIntegral T.μ u v =
          T.deltaIntegral T.μ u a + T.deltaIntegral T.μ a v :=
        (T.deltaIntegral_add_adjacent T.isRdContinuous_mu hu ha hv).symm
      _ = (n : ℝ) * C + T.deltaIntegral T.μ a v := by
        simpa [C] using
          congrArg (fun q : ℝ ↦ q + T.deltaIntegral T.μ a v) hsum
  have hmean : avgGraininess T t₀ = C / P := by
    simpa [C] using havg
  have hδr : 0 ≤ (C / P) * (v - u - (n : ℝ) * P) :=
    mul_nonneg (div_nonneg hC hper.1.le) (sub_nonneg.mpr hnP)
  have hcancel : (n : ℝ) * C = C / P * ((n : ℝ) * P) := by
    field_simp [ne_of_gt hper.1]
  rw [hmean, hsplit]
  have hbound :
      (n : ℝ) * C + T.deltaIntegral T.μ a v -
          C / P * (v - u) ≤ C := by
    rw [hcancel]
    have halgebra :
        C / P * ((n : ℝ) * P) + T.deltaIntegral T.μ a v -
            C / P * (v - u) =
          T.deltaIntegral T.μ a v -
            C / P * (v - u - (n : ℝ) * P) := by ring
    rw [halgebra]
    calc
      T.deltaIntegral T.μ a v -
          C / P * (v - u - (n : ℝ) * P) ≤ T.deltaIntegral T.μ a v :=
        sub_le_self _ hδr
      _ ≤ C := hrem
  exact hbound

def IsUniformlyExponentiallyStable (T : TimeScale) (z : ℂ) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ t₀ t : ℝ, t₀ ∈ T → t ∈ T → t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ z) t t₀‖ ≤ M * Real.exp (-α * (t - t₀))

noncomputable def US (T : TimeScale) : Set ℂ :=
  {z | IsUniformlyExponentiallyStable T z}

theorem hilgerDisc_subset_expStability {T : TimeScale} {t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (havg : 0 ≤ avgGraininess T t₀)
    (havgBounded : ∃ C : ℝ, ∀ᶠ u : T in atTop,
      T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ C)
    (hcylinderCobounded : ∀ z ∈ Hδ T t₀,
      (atTop : Filter T).IsCoboundedUnder (· ≤ ·) (fun u : T ↦
        T.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
          ((u : ℝ) - t₀)))
    (hreg : ∀ z ∈ Hδ T t₀, T.IsRegressive (fun _ ↦ z)) :
    Hδ T t₀ ⊆ expStability T t₀ := by
  intro z hz
  have hδ : 0 ≤ avgGraininess T t₀ := havg
  have hdisc : z ∈ hilgerDisc (avgGraininess T t₀) := by
    simpa [Hδ] using hz
  let c := ‖z‖ ^ 2 / 2
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  let r := z.re + c * avgGraininess T t₀
  have hr : r < 0 := by
    by_cases hpos : 0 < avgGraininess T t₀
    · have h := (mem_hilgerDisc_iff hpos z).mp hdisc
      dsimp [r, c]
      nlinarith
    · have hzero : avgGraininess T t₀ = 0 :=
        le_antisymm (le_of_not_gt hpos) hδ
      simp [hilgerDisc, hzero] at hdisc
      simp [r, c, hzero]
      exact hdisc
  let ε := -r / (2 * (c + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (neg_pos.mpr hr) (by positivity)
  have hfrac : c / (2 * (c + 1)) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hc]
  have hεrate : r + c * ε < 0 := by
    have hmul := mul_lt_mul_of_pos_left hfrac (neg_pos.mpr hr)
    have hidentity : c * ε = (-r) * (c / (2 * (c + 1))) := by
      dsimp [ε]
      ring
    rw [hidentity]
    nlinarith
  obtain ⟨C, hC⟩ := havgBounded
  let A : T → ℝ := fun u ↦
    T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)
  have hAupper : (atTop : Filter T).IsBoundedUnder (· ≤ ·) A :=
    ⟨C, by simpa [A] using hC⟩
  have hAlimsup : limsup A atTop = avgGraininess T t₀ := rfl
  have hAeventually : ∀ᶠ u : T in atTop, A u < avgGraininess T t₀ + ε := by
    apply eventually_lt_of_limsup_lt _ hAupper
    rw [hAlimsup]
    exact lt_add_of_pos_right _ hε
  have hcoe := tendsto_coe_atTop hUnbounded
  let G : T → ℝ := fun u ↦
    T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀)
  have hGeventually : ∀ᶠ u : T in atTop, G u ≤ r + c * ε := by
    filter_upwards [hcoe.eventually (eventually_gt_atTop t₀), hAeventually]
      with u hu hAu
    have hgap : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    have hI := deltaIntegral_cylinder_le (hreg z hz) ht₀ u.property hu.le
    have hAeq :
        T.deltaIntegral T.μ t₀ (u : ℝ) = A u * ((u : ℝ) - t₀) := by
      dsimp [A]
      field_simp
    have hIupper :
        T.deltaIntegral
          (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) ≤
          (z.re + c * (avgGraininess T t₀ + ε)) *
            ((u : ℝ) - t₀) := by
      calc
        _ ≤ z.re * ((u : ℝ) - t₀) +
            c * T.deltaIntegral T.μ t₀ (u : ℝ) := by
              simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hI
        _ = (z.re + c * A u) * ((u : ℝ) - t₀) := by rw [hAeq]; ring
        _ ≤ (z.re + c * (avgGraininess T t₀ + ε)) *
            ((u : ℝ) - t₀) := by
              apply mul_le_mul_of_nonneg_right _ hgap.le
              nlinarith [mul_le_mul_of_nonneg_left hAu.le hc]
    change T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀) ≤ _
    rw [div_le_iff₀ hgap]
    have hrate : z.re + c * (avgGraininess T t₀ + ε) = r + c * ε := by
      dsimp [r]
      ring
    simpa [hrate] using hIupper
  have hGlower : (atTop : Filter T).IsCoboundedUnder (· ≤ ·) G := by
    simpa [G] using hcylinderCobounded z hz
  have hlim : limsup G atTop ≤ r + c * ε :=
    limsup_le_of_le hGlower hGeventually
  change z ∈ expStabilityComplex T t₀ ∪
    (Complex.ofReal '' expStabilityReal T)
  left
  change limsup G atTop < 0
  exact lt_of_le_of_lt hlim hεrate

theorem hilgerDisc_subset_uniformStability {T : TimeScale} {t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hmean : IsMeanStationary T (avgGraininess T t₀))
    (hreg : ∀ z ∈ Hδ T t₀, T.IsRegressive (fun _ ↦ z)) :
    Hδ T t₀ ⊆ US T := by
  intro z hz
  have hδ : 0 ≤ avgGraininess T t₀ := by
    by_contra hδ'
    have hδneg : avgGraininess T t₀ < 0 := lt_of_not_ge hδ'
    obtain ⟨K, hK, hmeanBound⟩ := hmean
    obtain ⟨u, huT, huLarge⟩ :=
      hUnbounded (t₀ + K / (-avgGraininess T t₀) + 1)
    have hgap : K / (-avgGraininess T t₀) < u - t₀ := by linarith
    have hKdiv : 0 ≤ K / (-avgGraininess T t₀) :=
      div_nonneg hK (le_of_lt (neg_pos.mpr hδneg))
    have hu_gt : t₀ < u := by linarith
    have hneg :
        avgGraininess T t₀ * (u - t₀) + K < 0 := by
      have hmul := mul_lt_mul_of_neg_left hgap hδneg
      have hcancel :
          avgGraininess T t₀ * (K / (-avgGraininess T t₀)) = -K := by
        rw [div_eq_mul_inv]
        have hδcancel :
            avgGraininess T t₀ * (avgGraininess T t₀)⁻¹ = 1 :=
          mul_inv_cancel₀ hδneg.ne'.symm
        have hratio :
            avgGraininess T t₀ * (-avgGraininess T t₀)⁻¹ = -1 := by
          rw [inv_neg, mul_neg, hδcancel]
        calc
          avgGraininess T t₀ * (K * (-avgGraininess T t₀)⁻¹) =
              K * (avgGraininess T t₀ * (-avgGraininess T t₀)⁻¹) := by ring
          _ = -K := by rw [hratio]; ring
      linarith
    have hI : 0 ≤ T.deltaIntegral T.μ t₀ u := by
      rw [T.deltaIntegral_of_le T.μ hu_gt.le]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t ht
      exact T.mu_nonneg t
    have hmeanI :
        T.deltaIntegral T.μ t₀ u ≤
          avgGraininess T t₀ * (u - t₀) + K := by
      have h := hmeanBound t₀ ht₀ u huT hu_gt.le
      rw [deltaIntegral_mu_sub_const ht₀ huT] at h
      linarith
    linarith
  have hdisc : z ∈ hilgerDisc (avgGraininess T t₀) := by
    simpa [Hδ] using hz
  have hrate : z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2 < 0 := by
    by_cases hpos : 0 < avgGraininess T t₀
    · have h := (mem_hilgerDisc_iff hpos z).mp hdisc
      nlinarith
    · have hzero : avgGraininess T t₀ = 0 :=
        le_antisymm (le_of_not_gt hpos) hδ
      simp [hilgerDisc, hzero] at hdisc
      rw [hzero]
      linarith
  obtain ⟨K, hK, hmeanBound⟩ := hmean
  let α := -(z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2)
  let M := Real.exp ((‖z‖ ^ 2 / 2) * K)
  change IsUniformlyExponentiallyStable T z
  refine ⟨M, α, ?_, ?_, ?_⟩
  · positivity [M]
  · dsimp [α]
    linarith
  · intro u v hu hv huv
    have hest := deltaExp_norm_le_mean_stationary (hreg z hz) hmeanBound hu hv huv
    have hα : z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2 = -α := by
      simp [α]
    have hM : Real.exp ((‖z‖ ^ 2 / 2) * K) = M := rfl
    calc
      ‖T.deltaExp (fun _ ↦ z) v u‖ ≤
          Real.exp ((z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2) * (v - u) +
            (‖z‖ ^ 2 / 2) * K) := hest
      _ = M * Real.exp (-α * (v - u)) := by
        rw [hα, Real.exp_add, hM]
        ring

end StochTimeScale
