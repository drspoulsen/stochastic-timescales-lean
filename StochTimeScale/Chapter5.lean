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
  simpa [avgGraininess, C] using haverage.limsup_eq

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
    (havg : 0 ≤ avgGraininess T t₀) :
    Hδ T t₀ ⊆ expStability T t₀ := by
  sorry

theorem hilgerDisc_subset_uniformStability {T : TimeScale} {t₀ : ℝ}
    (hmean : IsMeanStationary T (avgGraininess T t₀)) :
    Hδ T t₀ ⊆ US T := by
  sorry

end StochTimeScale
