# How Good Are Weighted Means?

Self-contained Lean 4 formalization of the sharp minimax risk ratios comparing fixed linear
weightings against arbitrary estimators across real, vector-target, complex Hermitian, and
Euclidean vector sampling designs, together with the three-pair minimax bounds, conditional
finite clipped comparisons, expected-budget sampling minimax rates, and diagonal certificates.

## Mathematical Overview

A known random draw reveals a subset of bounded population entries (or independent random outcomes
with bounded second moments) and requests a linear combination of the population. Chen, Valiant,
and Valiant (NeurIPS 2020) asked whether a universal constant bounds the worst-case mean squared
error ratio between fixed linear weights chosen before seeing the data and arbitrary nonlinear
estimators. The geometric constants $\pi / 2$, $4 / \pi$, and $k / (\mathbb{E} \lVert g \rVert)^2$
are the classical positive semidefinite Grothendieck constants (Rietz 1974; Nesterov 1998;
Ben-Tal, Nemirovski, and Roos 2003; So, Zhang, and Ye 2007; Briët, de Oliveira Filho, and
Vallentin 2010); these theorems establish them as the exact statistical minimax risk ratios
against arbitrary competing methods, alongside exact finite-sample minimax analyses and
semidefinite certificate duality.

1. **Three pairs (Section 1 and Appendix E, `three_pairs_exact_bounds`):** For six bounded
   entries in three pairs with one fair coin per pair and exact readings, the minimax worst risk
   is $(2 - \sqrt{3}) / 2$ for linear weightings and $(21 - 4\sqrt{17}) / 36$ for unrestricted
   methods, yielding a strict separation exceeding $1.069$.
2. **Real comparison and covariance minimax relaxation (Theorem 1(a)-(b), Theorems 7-8 in
   Appendix A, `weighting_within_half_pi`, `weighting_within_half_pi_outcomes`, `weighting_floor`,
   `exists_weights_le_linear_residual`):** Settling the Chen-Valiant-Valiant question, fixed
   linear weights stay within a factor of $\pi / 2$ of every competing estimator over any nonempty
   convex compact set $D$ of coordinate second moments, both for exact observations
   (Theorem 1(a)) and for independent random outcomes whose second moments are dominated by some
   $d \in D$, witnessed by laws supported on opposite values, allowing point masses (Theorem 1(b)). The underlying Gaussian residual
   floor (Theorem 7) and uniform covariance minimax matching (Theorem 8) are formalized directly.
3. **Real sharpness and finite clipped comparisons (Theorem 2(a)-(b), Section 4, Table 1,
   Appendix C, Appendix D.1, Appendix D.4, `weighting_half_pi_is_sharp`,
   `weighting_half_pi_is_sharp_outcomes`, `affine_weighting_half_pi_is_sharp`,
   `affine_weighting_half_pi_is_sharp_moments`, `clipped_comparison_3249`,
   `clipped_comparison_2500`):** No constant strictly below $\pi / 2$
   holds universally for the ordinary unweighted mean, for exact readings, bounded independent
   outcomes at every repetition count $k > 0$, affine rules with draw-dependent intercepts, and
   unbounded independent outcomes of second moment at most one. Two concrete finite separations on
   the Boolean cube are formalized as conditional theorems: ratio $> 1.0021$ at $r = 3249, m = 13$
   assuming `LevelOneHalfCap 3249` (Ky and Dang 2026), and ratio $> 1.001$ at $r = 2500, m = 10$
   assuming `LevelOneHalfCap 2500` and `HalfSampleExcess 10 (237 / 500) (4 / 10 ^ 6)`.
4. **Vector targets and shifted centers (Theorem 4, Section 7.1, `vector_weighting_within_half_pi`,
   `vector_weighting_within_half_pi_outcomes`, `affine_weighting_within_half_pi`,
   `affine_weighting_within_half_pi_outcomes`):** For draw-dependent real matrix targets and
   positive semidefinite quadratic losses, one choice of matrix weights stays within $\pi / 2$ of
   every competitor, witnessed by a single population or tuple of laws supported on opposite values across all target
   coordinates; affine weightings preserve the bound about any known center $x_0$.
5. **Complex weights and Fourier sharpness (Theorem 5, Section 7.2, Appendix D.5,
   `hermitian_weighting_within_four_div_pi`, `hermitian_weighting_outcomes_within_four_div_pi`,
   `simultaneous_mean_sharp`, `complex_fourier_sharp`):** For complex vector targets under
   draw-dependent Hermitian positive semidefinite losses, complex matrix weightings stay within
   $4 / \pi$ of every competitor for both exact readings and independent outcomes (testing
   competitors only on finite circle laws). One uniform ordinary-mean design simultaneously
   witnesses sharpness of $\pi / 2$ (real) and $4 / \pi$ (complex), and a second sharp family uses
   first-level Fourier coefficients on the fourth roots of unity.
6. **Euclidean vector readings (Theorem 6, Section 7.3, Appendix D.4,
   `euclidean_simultaneous_comparison`, `euclidean_simultaneous_outcome_comparison`,
   `euclidean_sharp`, `euclidean_sharp_moments`, `euclidean_efficiency_low_dims`,
   `euclidean_inverse_efficiency_tendsto_one`):** When each sampled unit reveals a vector in
   $\mathbb{R}^k$, scalar weights chosen *before* fixing $k$ achieve the exact efficiency
   $\operatorname{efficiency}(k) = (\mathbb{E} \lVert g \rVert)^2 / k$ for
   $g \sim \mathcal{N}(0, I_k)$ simultaneously for every $k > 0$, for both exact readings and
   independent vector outcomes. One sequence of uniform designs defeats every affine matrix rule
   at every factor strictly below $1 / \operatorname{efficiency}(k)$ in every fixed dimension
   $k > 0$, both for exact readings and for independent outcomes of unit second moment at every
   repetition count $m > 0$. The dimension-constant theorems verify
   $\operatorname{efficiency}(1) = 2 / \pi$, $\operatorname{efficiency}(2) = \pi / 4$, the finite
   bound $1 \le 1 / \operatorname{efficiency}(k) \le 1 + 1 / k$, and
   $1 / \operatorname{efficiency}(k) \to 1$.
7. **Two sampling budgets (Theorem 13, Appendix E, `weighting_repeat_lower_srs`,
   `weighting_repeat_lower_balanced`, `weighting_repeat_lower_expected_exact`,
   `weighting_repeat_lower_expected_readings`):** Among all preassigned finite sampling plans with
   expected distinct sites $\mathbb{E} R \le m$ and expected total readings $\mathbb{E} L \le mk$
   from a population of size $N \ge 2$, the exact minimax risk is $(\sigma / (1 + \sigma))^2$ with
   $`\sigma^2 = \max\{(N - m) / (m(N - 1)),\, 1 / (mk)\}`$ (and $1 / (mk)$ omitted for exact data),
   attained by shrunken simple random sampling without replacement (and any fixed-size design
   matching its first two sample-mean moments).
8. **Diagonal certificates and saddle-point programs (Section 6 eq. (3), Theorem 14, Appendix E,
   `is_weight_certificate_iff`, `weighting_certificate`, `weighting_outcome_certificate`,
   `weighting_program`, `weighting_outcome_program`):** Over any nonempty convex compact budget set
   $D$ with a coordinatewise positive vector, the PSD diagonal certificate condition characterizes
   the pointwise quadratic risk guarantee, attains the exact covariance relaxation maximum for
   fixed weights (exact readings and independent outcomes), and yields a joint saddle point
   matching the optimal covariance value $V$.

The transformer-checkpoint realization and benchmark corollary (Section 5, Corollary 3) and the
finite-rank and infinite-dimensional Hilbert corollaries (Appendix D.3, Corollaries 10-12) are
presented as mathematical arguments in the manuscript rather than included in this standalone Lean
package.

## Key Literature Context

- J. Y. Chen, G. Valiant, and P. Valiant, *Worst-case analysis for randomly collected data*,
  NeurIPS 2020 (arXiv:1911.03605; poses the linear-versus-arbitrary comparison and unit-box
  covariance relaxation).
- J. Brown-Cohen, *Faster algorithms and constant lower bounds for the worst-case expected error*,
  NeurIPS 2021 (arXiv:2112.13832).
- J. Tan and V. Syrgkanis describe the [CausalSmith framework](https://arxiv.org/abs/2607.22511).
  [Off-policy Fourier overlap](https://huggingface.co/datasets/jytan12/causalsmith-runs/blob/e81c31bc0573e25405e95d711b481c8e54b87783/downgraded/exp_offpolicy_fourier_overlap_minimax_frontier_v1.tar.zst)
  is an archived automated run marked downgraded.
- A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  Bol. Soc. Mat. São Paulo 8:1-79, 1953; R. E. Rietz, *A proof of the Grothendieck inequality*,
  Israel J. Math. 19:271-276, 1974; Yu. Nesterov, *Semidefinite relaxation and nonconvex
  quadratic optimization*, Optim. Methods Softw. 9(1-3):141-160, 1998.
- A. Ben-Tal, A. Nemirovski, and C. Roos, *Extended matrix cube theorems with applications to
  μ-theory in control*, Math. Oper. Res. 28:497-523, 2003; S. Zhang and Y. Huang, *Complex
  quadratic optimization and semidefinite programming*, SIAM J. Optim. 16:871-890, 2006.
- A. Man-Cho So, J. Zhang, and Y. Ye, *On approximating complex quadratic optimization problems
  via semidefinite programming relaxations*, Math. Program. 110:93-110, 2007 (finite roots-of-unity
  phase rounding used in Theorem 5).
- J. Briët, F. M. de Oliveira Filho, and F. Vallentin, *The positive semidefinite Grothendieck
  problem with rank constraint*, ICALP 2010, LNCS 6198, pp. 31-42 (arXiv:0910.5765); J. Briët,
  H. Buhrman, and B. Toner, *A generalized Grothendieck inequality and nonlocal correlations that
  require high entanglement*, Comm. Math. Phys. 305:827-843, 2011.
- I. A. Ibragimov and R. Z. Khas'minskii, *On nonparametric estimation of the value of a linear
  functional in Gaussian white noise*, Theory Probab. Appl. 29(1):18-32, 1985; D. L. Donoho,
  R. C. Liu, and B. MacGibbon, *Minimax risk over hyperrectangles, and implications*,
  Ann. Statist. 18(3):1416-1437, 1990.
- A. Juditsky and A. Nemirovski, *Near-optimality of linear recovery in Gaussian observation
  scheme under ‖·‖₂²-loss*, Ann. Statist. 46(4):1603-1629, 2018 (arXiv:1602.01355),
  and *Statistical Inference via Convex Optimization*, Princeton University Press, 2020.
- M. Sion, *On general minimax theorems*, Pacific J. Math. 8(1):171-176, 1958; S. Boyd and
  L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004 (Section 5.3.2,
  Slater separation duality used in Theorem 14).
- J. L. Hodges, Jr., and E. L. Lehmann, *Some problems in minimax point estimation*,
  Ann. Math. Statist. 21(2):182-197, 1950; *Some applications of the Cramér-Rao inequality*,
  Proc. Second Berkeley Symp., pp. 13-22, 1951 (differential comparison used in Theorem 13);
  *Minimax estimation in simple random sampling*, in *Essays in Honor of C. R. Rao*, pp. 325-327,
  1982; Y. Rinott, *Some decision-theoretic aspects of finite population sampling*, Handbook of
  Statistics 29B, pp. 523-558, 2009.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014 (Section 5.4
  and Theorem 5.16; see also H. König, C. Schütt, and N. Tomczak-Jaegermann, J. Reine Angew.
  Math. 511:1-42, 1999, and L. Yu, arXiv:2608.29703, 2026).
- R. Averkamp and C. Houdré, *Wavelet thresholding for nonnecessarily Gaussian noise: Idealism*,
  Ann. Statist. 31:110-151, 2003; W. Hoeffding, *Probability inequalities for sums of bounded
  random variables*, J. Amer. Statist. Assoc. 58:13-30, 1963; V. K. Ky and A. Dang, *Thirty
  conjectures in Boolean function analysis*, arXiv:2612.30196v1, 2026 (technical supplement
  Corollary III.2.2 at $p = 1 / 3$, isolated as the hypothesis `LevelOneHalfCap`). Appendix C
  proves this case using the cosine argument of [V. K. Ky, p. 8](https://arxiv.org/pdf/2612.24787v1#page=8).
- L. Plaskota, *Worst case complexity of problems with random information noise*, J. Complexity
  12:416-439, 1996; P. Hull, arXiv:2608.09812v4, 2026; T. Sudijono, E. Dobriban, and E. Tchetgen
  Tchetgen, arXiv:2608.13822v2, 2026.

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all 34 principal theorems.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json) using
  only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`, with zero vendored
  subtrees.
- Standard Gaussian density, second-moment, and chi-mean recurrence helpers in
  `WeightedMeans/Foundations/Probability/StdGaussianCore.lean` are adapted from the Apache-2.0
  [StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib/blob/edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f/StatsMLlib/Probability/Gaussian/ChiMean.lean)
  library (Kei Tsukamoto, commit `edcd3104`), directly over Mathlib with no vendored subtrees.
- The small-coefficient sign-sum bound (Lemma 9) in
  `WeightedMeans/Foundations/Probability/SignSums.lean` is shared with the released
  [WhichStep](https://github.com/Ryan-Saklad/WhichStep/blob/094cda3082bed1192129ca1766a666bcdb622c9c/WhichStep/Basic/Probability2.lean#L125-L569)
  formalization (Palomar `PALOMAR-2026-12-25-000006-v1`).

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
