import TimeScales

namespace StochTimeScale

open Complex Real

/-- Equivalent characterization of membership in the Hilger disc `ℋ_γ` (`γ > 0`)
via `2 * Re(λ) + ‖λ‖^2 * γ < 0` (Lemma 5.1). -/
lemma mem_hilgerDisc_iff {γ : ℝ} (hγ : 0 < γ) (λ : ℂ) :
    ‖λ + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔ 2 * λ.re + ‖λ‖ ^ 2 * γ < 0 := by
  sorry

/-- Average graininess `δ(T) = lim_{T→∞} (∫_{t₀}^T μ(t) Δt) / (T - t₀)` (eq. 5.1). -/
noncomputable def avgGraininess (T : TimeScale) (t₀ : ℝ) : ℝ :=
  Filter.lim Filter.atTop fun u ↦ (T.deltaIntegral T.μ t₀ u) / (u - t₀)

/-- A time scale is mean-stationary if `∫_u^v (μ(t) - δ) Δt` is bounded above
uniformly for `u, v ∈ T` (Definition 5.1). -/
def IsMeanStationary (T : TimeScale) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v ≤ K

/-- Periodic time scales are mean-stationary (Lemma 5.6). -/
theorem isMeanStationary_of_periodic {T : TimeScale} {t₀ P : ℝ} (hP : 0 < P)
    (hper : ∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)) :
    IsMeanStationary T (avgGraininess T t₀) := by
  sorry

end StochTimeScale
