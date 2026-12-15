# Traceability Index for `19_MSS`

Complete mapping between **Poulsen, Davis & Gravagne (2019)**, *Mean square stability for systems on stochastically generated discrete time scales*, *Nonlinear Analysis: Hybrid Systems* **31** (2019), 41–55 (`19_MSS.pdf`), and Lean 4 declarations in `StochTimeScale`.

Every theorem below compiles with **0 `sorry`s** and depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Definitions & Preliminaries

| Paper Item | Location | Lean Module | Lean Declaration(s) |
| --- | --- | --- | --- |
| Def. 1–2 (i.i.d. discrete stochastic time scale) | §2, p. 43 | `StochTimeScale/Chapter3.lean` | `IsIIDGraininess`, `StochasticTimeScale`, `stochasticTime` |
| Hilger circle $\mathcal{H}_\mu$ (eq. 3) | §2, p. 42 | `StochTimeScale/Chapter5.lean` | `hilgerDisc`, `mem_hilgerDisc_iff` |
| Def. 3–5 (almost-sure exponential stability) | §2, p. 43 | `StochTimeScale/Chapter2.lean`, `Chapter3.lean` | `IsAlmostSurelyExponentiallyStable`, `scalarTransition` |
| **Theorem 1** (`[40]` scalar a.s. exp. stability) | §2, p. 43 | `StochTimeScale/Chapter3.lean`, `Theorem31Refinements.lean` | `theorem_3_1`, `theorem_3_1_of_stochasticTimeScale` |
| Def. 6 (a.s. stability region $\mathcal{S}$) | §2, p. 43 | `StochTimeScale/Chapter3.lean` | `stochasticStabilityRegion` |
| Def. 7 (mean-square stability notions) | §3, p. 44 | `StochTimeScale/Chapter2.lean`, `MatrixSpectral.lean` | `IsMeanSquareStable`, `IsMeanSquareAsymptoticallyStable`, `IsGloballyMeanSquareAsymptoticallyStable`, `IsMeanSquareExponentiallyStable` |
| Def. 8 (second-moment stability notions) | §3, p. 44 | `StochTimeScale/MatrixSpectral.lean` | `IsSecondMomentStable`, `IsSecondMomentAsymptoticallyStable`, `IsSecondMomentGloballyAsymptoticallyStable`, `IsSecondMomentExponentiallyStable` |
| Def. 9 ($P > 0$, $P \ge 0$) | §3, p. 44 | `StochTimeScale/MatrixSpectral.lean` | `Matrix.PosDef`, `Matrix.PosSemidef`, `isPSD_iff_posSemidef` |
| Def. 10 ($H(n)$, trace norm, Loewner order) | §4, p. 50 | `StochTimeScale/MatrixSpectral.lean` | `SymMatrix`, `traceNorm`, `SymMatrix.le_iff`, `SymMatrix.dist_eq_trace_sub_of_le` |

---

## Main Theorems, Lemmas, Corollaries & Examples

| Paper Item | Location | Lean Module | Lean Declaration(s) | Notes / Errata Corrections |
| --- | --- | --- | --- | --- |
| **Lemma 1** (Damm `[46]`) | §3, p. 44 | `StochTimeScale/MatrixSpectral.lean` | `paper_lemma_1_stable`, `paper_lemma_1_asymptoticallyStable`, `paper_lemma_1_globallyAsymptoticallyStable`, `paper_lemma_1_exponentiallyStable` | All 4 stability modes proved via spectral/Euclidean norm equivalence |
| **Lemma 2** | §3, pp. 44–45 | `StochTimeScale/Chapter3MatrixIdentities.lean` | `expected_quadForm_eq_trace_cov_transpose`, `lemma_3_2`, `expected_quadForm_self_eq_trace_cov` | **Erratum fixed:** general identity uses $\operatorname{Cov}(u,v)^T$; symmetric/$u=v$ case recovers $\operatorname{Cov}(u,u)$ |
| **Corollary 1** | §3, p. 45 | `StochTimeScale/Chapter3Matrix.lean`, `Chapter3MatrixIdentities.lean`, `Theorem32.lean` | `corollary_3_4`, `hasCorollary34ProductFactorization_of_indepFun`, `hasCorollary34ProductFactorization_of_step_indep` | Explicit product-factorization premise derived from `IndepFun` |
| Eq. (STSALE) & Eq. (9) | §3, p. 45 | `StochTimeScale/Chapter3.lean`, `Theorem32Complete.lean` | `stochasticLyapunovOperator`, `lyapStepSymOp_eq_steinStepOp_add_centeredNoise` | Linearly perturbed Stein form $(I+\overline{\mathcal{A}})^T P(I+\overline{\mathcal{A}}) - P + \Pi(P) = -M$ |
| Abou-Kandil Thm. 6.8.1 (`[45]`) | §3, p. 47 | `StochTimeScale/OperatorSpectral.lean` | `abouKandil_perturbed_stein_iff` | Proved self-contained (not axiomatized) |
| **Theorem 2** (Diss. Thm. 3.2) | §3, pp. 45–47 | `StochTimeScale/Theorem32Complete.lean` | `paper_theorem_2` (`theorem_3_2_complete`) | Full 6-way `List.TFAE` equivalence `(i)–(vi)` |
| **Corollary 2** (Diss. Cor. 3.5) | §3, p. 47 | `StochTimeScale/Theorem32Complete.lean` | `paper_corollary_2` (`corollary_3_5_complete`) | Full 6-way `List.TFAE` equivalence including $\operatorname{spec}(A) \subseteq \mathcal{H}_{\mathbb{E}[\mu^2]/\mathbb{E}[\mu]}$ |
| **Lemma 3** (`[41]` / Diss. Lem. 3.3) | §3, p. 47 | `StochTimeScale/Lemma33.lean` | `hilgerDisc_subset_stochasticStabilityRegion`, `lemma_3_3` | Explicit a.e. $1 + z\mu \ne 0$ and log-integrability guards for Mathlib's `Real.log 0 = 0` |
| **Lemma 4** (Diss. Lem. 3.4 & Thm. 3.3) | §3, p. 47 | `StochTimeScale/Curvature.lean` | `lemma_3_4` | **Errata fixed:** bounded support $0 \le \mu \le M$ a.e., positive radius $1/(2M)$, factor $1/2$ in partial derivatives |
| Remark $\mathcal{H}_{\mu_{\max}} \subseteq \mathcal{H}_{\mathbb{E}[\mu^2]/\mathbb{E}[\mu]}$ | §3, p. 47 | `StochTimeScale/MatrixSpectral.lean` | `hilgerDisc_muMax_subset_meanSquare` | Follows from $\mathbb{E}[\mu^2] \le \mu_{\max}\mathbb{E}[\mu]$ |
| **Example 3.1.1** (Beta(1, 1/3)) | §3.1.1, p. 48 | `StochTimeScale/Examples19MSS.lean` | `beta1ThirdMeasure`, `beta1Third_mean`, `beta1Third_second_moment`, `beta1Third_moment_ratio`, `example311_spectrum`, `example311_spectrum_subset_hilgerDisc`, `example311_spectrum_not_subset_hilgerDisc_one`, `example311_meanSquareExponentiallyStable` | Concrete `Measure.infinitePi` i.i.d. space; $\operatorname{spec}(A) = \{-11/5, -19/10\} \subset \mathcal{H}_{6/7}$ while $\not\subset \mathcal{H}_1$ |
| **Example 3.1.2** (Exp(1/2)) | §3.1.2, p. 48 | `StochTimeScale/Examples19MSS.lean` | `expHalfMeasure`, `expHalf_mean`, `expHalf_second_moment`, `expHalf_moment_ratio`, `expHalf_unbounded_support`, `iInter_hilgerDisc_eq_empty`, `example312_spectrum`, `example312_spectrum_subset_hilgerDisc`, `example312_meanSquareExponentiallyStable` | Concrete `Measure.infinitePi` i.i.d. space; unbounded support ($\bigcap_{M>0}\mathcal{H}_M = \emptyset$), $\operatorname{spec}(A) = \{-0.4, -0.2, -0.1\} \subset \mathcal{H}_4$ |
| **Theorem 3** (Ran–Reurings `[49]`) | §4, p. 50 | `StochTimeScale/RanReurings.lean` | `theorem_3_4_ran_reurings` | Explicit contraction constant $c \in [0, 1)$ |
| **Lemma 5** (Diss. Lem. 3.6) | §4, p. 50 | `StochTimeScale/RanReurings.lean` | `trace_tsum_eq_tsum_trace` | Trace commutes with convergent matrix series |
| **Lemma 6** (Diss. Lem. 3.7) | §4, p. 51 | `StochTimeScale/RanReurings.lean` | `steinSeries_sub` | Linearity of Stein series |
| **Lemma 7** (Diss. Lem. 3.8–3.9) | §4, p. 51 | `StochTimeScale/RanReurings.lean` | `continuous_steinSeries`, `steinSeries_loewner_mono` | Continuity and Loewner monotonicity of Stein series |
| **Lemma 8** (Ran–Reurings `[49]`) | §4, p. 51 | `StochTimeScale/MatrixSpectral.lean` | `lemma_3_10_psd_trace_mul_le`, `paper_lemma_8` | $0 \le \operatorname{tr}(AB) \le \|A\|_{\mathrm{op}}\operatorname{tr}(B)$ for PSD $A, B$ |
| **Theorem 4** (Diss. Thm. 3.5) | §4, pp. 51–52 | `StochTimeScale/Theorem35.lean` | `paper_theorem_4_with_lyapunov_solution`, `paper_theorem_4` (`theorem_3_5`) | Uses columns of $\mu A(\mu)$ (matching 2019 paper; fixes dissertation phrasing) |
| Sample-and-hold `expc` & ODE step | §5, p. 52 | `StochTimeScale/ObserverControl.lean` | `expc`, `matExp`, `sampleHoldA`, `sampleHoldB`, `sampleHold_ode_discretization` | Verifies continuous-time $\dot{x} = Ax + Bu$ discretizes to $x^\Delta = \mathcal{A}(\mu)x + \mathcal{B}(\mu)u$ |
| Coupled observer system (eqs. 13–15) | §5, p. 53 | `StochTimeScale/ObserverControl.lean` | `coupledObserverMatrix`, `coupledObserver_oneStep`, `observerMeanMatrix`, `meanScaledMatrix_coupledObserverMatrix_eq`, `spectrum_observerMeanMatrix_eq` | Algebraic derivation of $\mathcal{J}(\mu)$, block upper-triangular $J = \mathbb{E}[\mu\mathcal{J}(\mu)]$, and $\operatorname{spec}(J) = \operatorname{spec}(\hat{A}+\hat{B}K) \cup \operatorname{spec}(\hat{A}-HC)$ |
| **Corollary 3** | §5, p. 53 | `StochTimeScale/ObserverControl.lean` | `paper_corollary_3`, `paper_corollary_3_exists`, `sampleHold_corollary_3` | **Errata fixed:** $H(n) \to H(2n)$ (`SymMatrix (ι ⊕ ι)`), `P → X` inside $\Pi$, fixed & existential `(H, K)` statements |
| **Corollary 4** | §5, pp. 53–54 | `StochTimeScale/ObserverControl.lean` | `paper_corollary_4_with_lyapunov_solution`, `paper_corollary_4`, `paper_corollary_4_exists`, `sampleHold_corollary_4` | **Errata fixed:** `L, ℒ(μ) → J, 𝒥(μ)` in eq. (18) and proof; fixed & existential `(H, K)` statements |
