# `stochastic-timescales-lean`

Lean 4 formalization of *Stability and Control on Stochastic Time Scales* (Ph.D. dissertation, Baylor University, 2015), building on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.2.0`).

## Structure

* `StochTimeScale/Chapter2.lean` — §2.2.2 stability notions, the trace identity for second-moment matrices (Lemma 2.2), and the Kushner drift hypotheses (Theorems 2.8–2.9). The probabilistic maximal and almost-sure convergence conclusions, and the full expectation-level equivalence in Lemma 2.2, remain follow-up work. Proved: mean-square exponential stability implies mean-square stability and asymptotic stability.
* `StochTimeScale/Chapter3.lean` — the i.i.d. graininess model, finite-positive-mean and integrable-log hypotheses for Theorem 3.1, its isolated strong-law reduction, Definition 3.1's stability region, and explicitly integrability-guarded stochastic Lyapunov operators. The deterministic one-step region is proved equal to the Hilger disc, and the scalar quadratic expansion and geometric-decay lemmas are proved. The strong law itself, its product/time-scale stability bridge (including a bounded `tₙ / n` hypothesis), and the full matrix stability equivalences of Theorem 3.2 remain follow-up work.
* Later Chapter 3 results remain unformalized. Borel–Cantelli only yields a non-strict `limsup` bound, so decay needs a strict negative threshold. Future work must also use the corrected covariance transpose (Lemma 3.2), curvature derivatives/positive radius/bounded-support hypotheses (Lemma 3.4), the contraction constant (Theorem 3.4), and the columns of `μ A(μ)` (Theorem 3.5).
* `StochTimeScale/Chapter5.lean` — Formalization of §5.1 (*Uniform Exponential Stability*), including Hilger discs and circles, average graininess, exponential-stability regions, quadratic estimates, and mean-stationarity.
