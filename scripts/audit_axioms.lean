/-
Automated axiom audit for `StochTimeScale` (including all theorems, lemmas,
corollaries, and examples from Poulsen, Davis & Gravagne 2019, `19_MSS`).
Run via: `lake env lean scripts/audit_axioms.lean`
-/
import StochTimeScale

-- Section 2 / Chapter 3: Scalar stochastic time scales & Theorem 1 (Theorem 3.1)
#print axioms StochTimeScale.theorem_3_1
#print axioms StochTimeScale.theorem_3_1_of_stochasticTimeScale
#print axioms StochTimeScale.lemma_3_1
#print axioms StochTimeScale.corollary_3_1
#print axioms StochTimeScale.corollary_3_2
#print axioms StochTimeScale.corollary_3_3

-- Section 3: Mean-square vs. second-moment stability (Lemma 1), Lemma 2, Corollary 1
#print axioms StochTimeScale.paper_lemma_1_stable
#print axioms StochTimeScale.paper_lemma_1_asymptoticallyStable
#print axioms StochTimeScale.paper_lemma_1_globallyAsymptoticallyStable
#print axioms StochTimeScale.paper_lemma_1_exponentiallyStable
#print axioms StochTimeScale.lemma_3_2
#print axioms StochTimeScale.expected_quadForm_self_eq_trace_cov
#print axioms StochTimeScale.lemma_3_5
#print axioms StochTimeScale.corollary_3_4
#print axioms StochTimeScale.hasCorollary34ProductFactorization_of_indepFun

-- Section 3: Theorem 2 (Theorem 3.2), Abou-Kandil Thm. 6.8.1, Corollary 2 (Corollary 3.5)
#print axioms StochTimeScale.abouKandil_perturbed_stein_iff
#print axioms StochTimeScale.paper_theorem_2
#print axioms StochTimeScale.paper_corollary_2

-- Section 3: Geometry of the osculating Hilger disc (Lemmas 3–4, Hilger remark)
#print axioms StochTimeScale.lemma_3_3
#print axioms StochTimeScale.lemma_3_4
#print axioms StochTimeScale.lemma_3_4_of_hasDerivAt_x
#print axioms StochTimeScale.lemma_3_4_right
#print axioms StochTimeScale.expHalf_curvature_right
#print axioms StochTimeScale.hilgerDisc_muMax_subset_meanSquare

-- Section 3.1: Worked examples (Beta(1, 1/3) and Exp(1/2))
#print axioms StochTimeScale.isIIDGraininess_infinitePi
#print axioms StochTimeScale.beta1Third_mean
#print axioms StochTimeScale.beta1Third_second_moment
#print axioms StochTimeScale.beta1Third_moment_ratio
#print axioms StochTimeScale.example311_spectrum
#print axioms StochTimeScale.example311_spectrum_subset_hilgerDisc
#print axioms StochTimeScale.example311_spectrum_not_subset_hilgerDisc_one
#print axioms StochTimeScale.example311_meanSquareExponentiallyStable
#print axioms StochTimeScale.expHalf_mean
#print axioms StochTimeScale.expHalf_second_moment
#print axioms StochTimeScale.expHalf_moment_ratio
#print axioms StochTimeScale.expHalf_unbounded_support
#print axioms StochTimeScale.iInter_hilgerDisc_eq_empty
#print axioms StochTimeScale.example312_spectrum
#print axioms StochTimeScale.example312_spectrum_subset_hilgerDisc
#print axioms StochTimeScale.example312_meanSquareExponentiallyStable

-- Section 4: Ran–Reurings fixed point (Theorem 3, Lemmas 5–8) & Theorem 4 (Theorem 3.5)
#print axioms StochTimeScale.theorem_3_4_ran_reurings
#print axioms StochTimeScale.trace_tsum_eq_tsum_trace
#print axioms StochTimeScale.steinSeries_sub
#print axioms StochTimeScale.continuous_steinSeries
#print axioms StochTimeScale.steinSeries_loewner_mono
#print axioms StochTimeScale.paper_lemma_8
#print axioms StochTimeScale.paper_theorem_4_with_lyapunov_solution
#print axioms StochTimeScale.paper_theorem_4

-- Section 5: Observer-based state feedback stabilization (eqs. 13–15, Corollaries 3–4)
#print axioms StochTimeScale.sampleHold_ode_discretization
#print axioms StochTimeScale.coupledObserver_oneStep
#print axioms StochTimeScale.spectrum_observerMeanMatrix_eq
#print axioms StochTimeScale.meanScaledMatrix_coupledObserverMatrix_eq
#print axioms StochTimeScale.paper_corollary_3
#print axioms StochTimeScale.paper_corollary_3_exists
#print axioms StochTimeScale.sampleHold_corollary_3
#print axioms StochTimeScale.paper_corollary_4_with_lyapunov_solution
#print axioms StochTimeScale.paper_corollary_4
#print axioms StochTimeScale.paper_corollary_4_exists
#print axioms StochTimeScale.sampleHold_corollary_4

-- Chapter 4 / IFAC 2017: Optimal Control on Stochastic Time Scales
#print axioms StochTimeScale.riccatiRMat_posDef
#print axioms StochTimeScale.riccati_bellman_completion_of_squares
#print axioms StochTimeScale.riccatiOp_le_oneStepBellmanCost
#print axioms StochTimeScale.riccatiOp_mono
#print axioms StochTimeScale.riccatiOp_eq_closedLoop
#print axioms StochTimeScale.tendsto_of_loewner_mono_bdd
#print axioms StochTimeScale.continuousAt_riccatiOp
#print axioms StochTimeScale.stsdreSeq_zero_posSemidef_and_mono
#print axioms StochTimeScale.theorem_3_ifac_riccati
#print axioms StochTimeScale.finiteHorizonFeedbackCost_eq_sub_terminal
#print axioms StochTimeScale.theorem_3_part4_optimal_cost
#print axioms StochTimeScale.meanSquareExponentiallyStable_closedLoop_of_riccati
#print axioms StochTimeScale.stsdreSeq_zero_le_finiteHorizonFeedbackCost
#print axioms StochTimeScale.stsdreSeq_zero_bdd_of_stabilizable
#print axioms StochTimeScale.theorem_3_ifac_complete
#print axioms StochTimeScale.causal_oneStep_bellman_eq
#print axioms StochTimeScale.finiteHorizonCost_eq_stsdreSeq_add_excess
#print axioms StochTimeScale.stsdreSeq_le_finiteHorizonCost
#print axioms StochTimeScale.isCausalPolicy_timeVaryingFeedback
#print axioms StochTimeScale.finiteHorizon_bellman_optimal
#print axioms StochTimeScale.theorem_3_ifac_causal_optimal
#print axioms StochTimeScale.riccatiOp_eq_linearlyPerturbed
#print axioms StochTimeScale.ifac2017Q_posDef
#print axioms StochTimeScale.ifac2017R_posDef
#print axioms StochTimeScale.expFive_exp_integral
#print axioms StochTimeScale.expFive_mean
#print axioms StochTimeScale.isIIDGraininess_expFivePi
#print axioms StochTimeScale.ifac2017_riccatiMomentsIntegrable
#print axioms StochTimeScale.ifac2017_section5_stabilizable
#print axioms StochTimeScale.ifac2017_section5_optimal_regulator
