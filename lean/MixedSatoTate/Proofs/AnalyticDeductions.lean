-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AnalyticCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Mathlib analytic deductions for Sections 3, 6, and 7

This module proves two pure-Mathlib analytic deductions with zero external hypotheses:
1. `conditional_haar_continuous_limit` (Section 7, Theorem 1.3): uniform approximation by
   characters extends conditional Haar convergence from characters to every bounded continuous
   class function via the `ε / 3` argument, together with `eventually_card_filter_pos_of_haar`.
2. `dirichlet_log_locally_uniform_of_prime_bound` (Sections 3 & 6, Theorems 3.1(ii) and 1.2):
   from `IsO_SqrtLog` for the `j = 1` prime sum, a uniform bound on `b(v, j)` for `j ≥ 2`, and
   a linear prime-count bound `π_D^S(x) ≤ K x`, the finite Dirichlet-logarithm partial sums
   `eulerLogPartialOf P b N` converge locally uniformly on `halfPlaneHalf = {Re s > 1/2}`.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

/-! ### Part 1: Conditional Haar convergence for continuous class functions (`ε / 3`) -/

/-- If `sumOneB(x) = piX(x) * haarOneB + O(√x log(2x))` with `haarOneB > 0`, `piX(x) > 0`
eventually, and `√x log(2x) / piX(x) → 0`, then `sumOneB(x) > 0` for all sufficiently large `x`. -/
theorem eventually_pos_of_haar_estimate (piX sumOneB : ℝ → ℝ) (haarOneB : ℝ)
    (hhaar_pos : 0 < haarOneB)
    (hpi_pos : ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x, X₀ ≤ x → 0 < piX x)
    (herr_ratio : Filter.Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / piX x)
      Filter.atTop (nhds 0))
    (herr_one : IsO_SqrtLog (fun x => (sumOneB x : ℂ) - (piX x : ℂ) * (haarOneB : ℂ))) :
    ∀ᶠ x in Filter.atTop, 0 < sumOneB x := by
  rcases hpi_pos with ⟨X₀, hX₀_ge, hpi⟩
  rcases herr_one with ⟨C, hC_pos, hbd⟩
  have hC_lim : Filter.Tendsto (fun x : ℝ => C * (Real.sqrt x * Real.log (2 * x) / piX x))
      Filter.atTop (nhds (C * 0)) := herr_ratio.const_mul C
  rw [mul_zero] at hC_lim
  have hev1 : ∀ᶠ x in Filter.atTop,
      |C * (Real.sqrt x * Real.log (2 * x) / piX x)| < haarOneB / 2 := by
    have := (Metric.tendsto_nhds.mp hC_lim) (haarOneB / 2) (half_pos hhaar_pos)
    filter_upwards [this] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    exact hx
  filter_upwards [hev1, Filter.eventually_ge_atTop X₀] with x hx1 hx2
  have hpi_gt : 0 < piX x := hpi x hx2
  have hx_ge2 : 2 ≤ x := le_trans hX₀_ge hx2
  have hreal_bd : |sumOneB x - piX x * haarOneB| ≤ C * Real.sqrt x * Real.log (2 * x) := by
    have h1 := hbd x hx_ge2
    dsimp only at h1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real] at h1
    simpa [Real.norm_eq_abs] using h1
  have hratio_lt : C * (Real.sqrt x * Real.log (2 * x) / piX x) < haarOneB / 2 :=
    lt_of_le_of_lt (le_abs_self _) hx1
  have herr_lt : C * Real.sqrt x * Real.log (2 * x) < piX x * (haarOneB / 2) := by
    have hmul := (mul_lt_mul_of_pos_left hratio_lt hpi_gt)
    have heq : piX x * (C * (Real.sqrt x * Real.log (2 * x) / piX x)) =
        C * Real.sqrt x * Real.log (2 * x) := by
      field_simp [hpi_gt.ne']
    linarith
  have hlow : piX x * haarOneB - C * Real.sqrt x * Real.log (2 * x) ≤ sumOneB x := by
    have hneg := (abs_le.mp hreal_bd).1
    linarith
  have hhalf_pos : 0 < piX x * (haarOneB / 2) := mul_pos hpi_gt (half_pos hhaar_pos)
  linarith

/-- Abstract `ε / 3` extension of conditional Haar convergence from a dense subalgebra `𝒜`
(e.g., finite linear combinations of characters) to every uniformly approximable function `f`. -/
theorem conditional_haar_continuous_limit_abstract {X : Type*}
    (A : ℝ → (X → ℂ) → ℂ) (μ : (X → ℂ) → ℂ) (𝒜 : Set (X → ℂ)) (f : X → ℂ)
    (hA_lip : ∀ᶠ x in Filter.atTop,
      ∀ (g₁ g₂ : X → ℂ) (δ : ℝ), 0 ≤ δ → (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) → ‖A x g₁ - A x g₂‖ ≤ δ)
    (hμ_lip : ∀ (g₁ g₂ : X → ℂ) (δ : ℝ), 0 ≤ δ → (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) → ‖μ g₁ - μ g₂‖ ≤ δ)
    (h𝒜_tend : ∀ g ∈ 𝒜, Filter.Tendsto (fun x => A x g) Filter.atTop (nhds (μ g)))
    (happrox : ∀ ε > 0, ∃ g ∈ 𝒜, ∀ y, ‖f y - g y‖ ≤ ε) :
    Filter.Tendsto (fun x => A x f) Filter.atTop (nhds (μ f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases happrox (ε / 3) hε3 with ⟨g, hg𝒜, hfg⟩
  have hμ_diff : ‖μ g - μ f‖ ≤ ε / 3 := by
    rw [norm_sub_rev]
    exact hμ_lip f g (ε / 3) hε3.le hfg
  have hg_ev : ∀ᶠ x in Filter.atTop, ‖A x g - μ g‖ < ε / 3 := by
    have := (Metric.tendsto_nhds.mp (h𝒜_tend g hg𝒜)) (ε / 3) hε3
    filter_upwards [this] with x hx
    rwa [dist_eq_norm] at hx
  filter_upwards [hA_lip, hg_ev] with x hx_lip hx_g
  rw [dist_eq_norm]
  have hAx : ‖A x f - A x g‖ ≤ ε / 3 := hx_lip f g (ε / 3) hε3.le hfg
  have htri : ‖A x f - μ f‖ ≤ ‖A x f - A x g‖ + ‖A x g - μ g‖ + ‖μ g - μ f‖ := by
    have h1 : A x f - μ f = (A x f - A x g) + (A x g - μ g) + (μ g - μ f) := by ring
    rw [h1]
    have h2 := norm_add_le ((A x f - A x g) + (A x g - μ g)) (μ g - μ f)
    have h3 := norm_add_le (A x f - A x g) (A x g - μ g)
    linarith
  linarith

/-- **Section 7 (Theorem 1.3 — conditional Haar convergence for all continuous class functions):**
Given a `PrimeData` `P`, a finite Galois label map `frobLabel : P.Prime → Delta`, a condition
`B : Finset Delta` with eventually positive prime count, Frobenius classes `kAt : P.Prime → X`,
and a contractive conditional Haar functional `μ` matching the character-span limit on `𝒜`,
the conditional prime average converges to `μ f` for every function `f` uniformly approximable
by `𝒜`. -/
theorem conditional_haar_continuous_limit (P : PrimeData)
    {Delta X : Type*} [DecidableEq Delta]
    (frobLabel : P.Prime → Delta) (B : Finset Delta) (kAt : P.Prime → X)
    (μ : (X → ℂ) → ℂ) (𝒜 : Set (X → ℂ)) (f : X → ℂ)
    (hB_pos : ∀ᶠ x in Filter.atTop,
      0 < ((P.primesUpTo x).filter (fun v => frobLabel v ∈ B)).card)
    (hμ_lip : ∀ (g₁ g₂ : X → ℂ) (δ : ℝ), 0 ≤ δ → (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) → ‖μ g₁ - μ g₂‖ ≤ δ)
    (h𝒜_tend : ∀ g ∈ 𝒜,
      Filter.Tendsto
        (fun x => (∑ v ∈ (P.primesUpTo x).filter (fun v => frobLabel v ∈ B), g (kAt v)) /
          (((P.primesUpTo x).filter (fun v => frobLabel v ∈ B)).card : ℂ))
        Filter.atTop (nhds (μ g)))
    (happrox : ∀ ε > 0, ∃ g ∈ 𝒜, ∀ y, ‖f y - g y‖ ≤ ε) :
    Filter.Tendsto
      (fun x => (∑ v ∈ (P.primesUpTo x).filter (fun v => frobLabel v ∈ B), f (kAt v)) /
        (((P.primesUpTo x).filter (fun v => frobLabel v ∈ B)).card : ℂ))
      Filter.atTop (nhds (μ f)) := by
  let A : ℝ → (X → ℂ) → ℂ := fun x g =>
    (∑ v ∈ (P.primesUpTo x).filter (fun v => frobLabel v ∈ B), g (kAt v)) /
      (((P.primesUpTo x).filter (fun v => frobLabel v ∈ B)).card : ℂ)
  refine conditional_haar_continuous_limit_abstract A μ 𝒜 f ?_ hμ_lip h𝒜_tend happrox
  filter_upwards [hB_pos] with x hx_pos g₁ g₂ δ hδ hg
  set S := (P.primesUpTo x).filter (fun v => frobLabel v ∈ B)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hx_pos
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx_pos.ne'
  dsimp only [A]
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  calc ‖∑ v ∈ S, (g₁ (kAt v) - g₂ (kAt v))‖ / (S.card : ℝ)
      ≤ (∑ v ∈ S, ‖g₁ (kAt v) - g₂ (kAt v)‖) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hcard_pos.le
    _ ≤ (∑ _v ∈ S, δ) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hg (kAt v)) hcard_pos.le
    _ = ((S.card : ℝ) * δ) / (S.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = δ := mul_div_cancel_left₀ δ hcard_pos.ne'

/-! ### Part 2: Locally uniform convergence of `eulerLogPartialOf` on `Re s > 1/2` -/

private lemma log_le_rpow_div {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Real.log t ≤ t ^ δ / δ := by
  have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht δ)
  rw [Real.log_rpow ht] at h1
  have h2 : δ * Real.log t ≤ t ^ δ := by linarith
  exact (le_div_iff₀ hδ).mpr (by linarith)

private lemma abel_summation_Ioc (S w : ℕ → ℂ) :
    ∀ M N : ℕ, M < N →
      ∑ k ∈ Finset.Ioc M N, w k * (S k - S (k - 1)) =
        w N * S N - w (M + 1) * S M +
          ∑ k ∈ Finset.Ico (M + 1) N, (w k - w (k + 1)) * S k := by
  intro M N hMN
  have hle : M + 1 ≤ N := hMN
  clear hMN
  induction N, hle using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hIoc]
    simp
    ring
  | succ m hm ih =>
    have hIoc : Finset.Ioc M (m + 1) = insert (m + 1) (Finset.Ioc M m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotIoc : m + 1 ∉ Finset.Ioc M m := by simp only [Finset.mem_Ioc]; omega
    have hIco : Finset.Ico (M + 1) (m + 1) = insert m (Finset.Ico (M + 1) m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotIco : m ∉ Finset.Ico (M + 1) m := by simp only [Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_insert hnotIoc, ih, hIco, Finset.sum_insert hnotIco]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma abel_summation_real_Icc (A w : ℕ → ℝ) (hA1 : A 1 = 0) :
    ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, w k * (A k - A (k - 1)) =
        w N * A N + ∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * A k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [hA1]
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotIcc : m + 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; omega
    have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotIco : m ∉ Finset.Ico 2 m := by simp only [Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert hnotIcc, ih, hIco, Finset.sum_insert hnotIco]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma norm_cpow_neg_eq {k : ℕ} (hk : 0 < k) (s : ℂ) :
    ‖(k : ℂ) ^ (-s)‖ = (k : ℝ) ^ (-s.re) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [Complex.cpow_def_of_ne_zero hk_ne, Complex.norm_exp, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hk_pos.le, Real.rpow_def_of_pos hk_pos]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_cpow_neg_sub_next_le {k : ℕ} (hk : 2 ≤ k) {s : ℂ} {σ₀ T : ℝ}
    (hσ₀ : 0 < σ₀) (hre : σ₀ ≤ s.re) (hT : ‖s‖ ≤ T) :
    ‖(k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ T * (k : ℝ) ^ (-σ₀ - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  let f : ℝ → ℂ := fun t => Complex.exp (-s * (Real.log t : ℂ))
  let f' : ℝ → ℂ := fun t => Complex.exp (-s * (Real.log t : ℂ)) * (-s * ((t⁻¹ : ℝ) : ℂ))
  have hf_eq : ∀ n : ℕ, 0 < n → f (n : ℝ) = (n : ℂ) ^ (-s) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [f]
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le,
      mul_comm]
  have hderiv : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivWithinAt f (f' t) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
    have hlog : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t := by
      have h1 := Real.hasDerivAt_log ht_pos.ne'
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa [Function.comp_def] using h2
    have hmul : HasDerivAt (fun u : ℝ => -s * (Real.log u : ℂ)) (-s * ((t⁻¹ : ℝ) : ℂ)) t :=
      hlog.const_mul (-s)
    have hexp : HasDerivAt f (f' t) t := hmul.cexp
    exact hexp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖f' t‖ ≤ T * (k : ℝ) ^ (-σ₀ - 1) := by
    intro t ht
    have ht_ge_k : (k : ℝ) ≤ t := ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht_ge_k
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have ht_ge1 : (1 : ℝ) ≤ t := le_trans hk_ge1 ht_ge_k
    dsimp only [f']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hre_exp : (-s * (Real.log t : ℂ)).re = Real.log t * (-s.re) := by
      simp [Complex.mul_re]; ring
    rw [hre_exp, ← Real.rpow_def_of_pos ht_pos]
    have hrpow1 : t ^ (-s.re) ≤ t ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    have hrpow2 : t ^ (-σ₀) ≤ (k : ℝ) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_nonpos hk_pos ht_ge_k (by linarith)
    have hinv_le : t⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos ht_ge_k
    have hT_nonneg : 0 ≤ T := le_trans (norm_nonneg s) hT
    have hpow_split : (k : ℝ) ^ (-σ₀ - 1) = (k : ℝ) ^ (-σ₀) * (k : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_neg_one]
    calc t ^ (-s.re) * (‖s‖ * t⁻¹)
        ≤ (k : ℝ) ^ (-σ₀) * (T * (k : ℝ)⁻¹) := by
          gcongr
          exact le_trans hrpow1 hrpow2
      _ = T * ((k : ℝ) ^ (-σ₀) * (k : ℝ)⁻¹) := by ring
      _ = T * (k : ℝ) ^ (-σ₀ - 1) := by rw [hpow_split]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (Set.left_mem_Icc.mpr hle_k) (Set.right_mem_Icc.mpr hle_k)
  rw [hf_eq k (by omega), hf_eq (k + 1) (by omega), norm_sub_rev] at hmvt
  have hnorm_one : ‖((k + 1 : ℕ) : ℝ) - (k : ℝ)‖ = 1 := by
    push_cast
    simp
  rw [hnorm_one, mul_one] at hmvt
  exact hmvt

private lemma rpow_neg_sub_next_le {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 0 < p) :
    (k : ℝ) ^ (-p) - ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ p * (k : ℝ) ^ (-p - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hderiv : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivWithinAt (fun u : ℝ => u ^ (-p)) ((-p) * t ^ (-p - 1))
        (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖(-p) * t ^ (-p - 1)‖ ≤ p * (k : ℝ) ^ (-p - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hp, Real.norm_of_nonneg
      (Real.rpow_nonneg ht_pos.le _)]
    have hpow : t ^ (-p - 1) ≤ (k : ℝ) ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hk_pos ht.1 (by linarith)
    exact mul_le_mul_of_nonneg_left hpow hp.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (Set.left_mem_Icc.mpr hle_k) (Set.right_mem_Icc.mpr hle_k)
  have hnorm_one : ‖((k + 1 : ℕ) : ℝ) - (k : ℝ)‖ = 1 := by push_cast; simp
  rw [hnorm_one, mul_one, norm_sub_rev, Real.norm_eq_abs] at hmvt
  exact le_trans (le_abs_self _) hmvt

private lemma summable_nat_rpow_neg_of_one_lt {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (k : ℝ) ^ (-p)) := by
  have h := Real.summable_nat_rpow_inv.mpr hp
  refine h.congr fun k => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg k)]

private lemma sum_Ico_tail_small {u : ℕ → ℝ} (hu : Summable u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N → ∑ k ∈ Finset.Ico M N, u k ≤ ε := by
  have hconv := hu.hasSum.tendsto_sum_nat
  have hcauchy : CauchySeq (fun n => ∑ k ∈ Finset.range n, u k) := hconv.cauchySeq
  rcases Metric.cauchySeq_iff.mp hcauchy ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun M N hM hMN => ?_⟩
  have hdist := hN₀ N (le_trans hM hMN) M hM
  rw [Real.dist_eq] at hdist
  have hsplit : ∑ k ∈ Finset.range N, u k =
      (∑ k ∈ Finset.range M, u k) + ∑ k ∈ Finset.Ico M N, u k := by
    rw [Finset.sum_range_add_sum_Ico u hMN]
  have hsub : (∑ k ∈ Finset.range N, u k) - (∑ k ∈ Finset.range M, u k) =
      ∑ k ∈ Finset.Ico M N, u k := by linarith
  rw [hsub] at hdist
  exact le_trans (le_abs_self _) hdist.le

private lemma rpow_neg_tendsto_zero {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-δ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hδ
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma geom_Icc_mul_sub (r : ℝ) :
    ∀ N : ℕ, 2 ≤ N → (∑ j ∈ Finset.Icc 2 N, r ^ j) * (1 - r) = r ^ 2 - r ^ (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have hsing : Finset.Icc 2 2 = {2} := by ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]; ring
  | succ k hk ih =>
    have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hn, add_mul, ih]
    ring

private lemma geom_tail_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ j ∈ Finset.Icc 2 L, r ^ j ≤ r ^ 2 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  by_cases hL : 2 ≤ L
  · rw [geom_Icc_mul_sub r L hL]
    have hnonneg : 0 ≤ r ^ (L + 1) := by positivity
    linarith
  · have hemp : Finset.Icc 2 L = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, zero_mul]
    positivity

private lemma exists_tendstoLocallyUniformlyOn_of_uniformCauchy_on_boxes
    (Fseq : ℕ → ℂ → ℂ)
    (hcauchy : ∀ (σ₀ T ε : ℝ), (1 / 2 : ℝ) < σ₀ → 0 < T → 0 < ε →
      ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N →
        ∀ s : ℂ, σ₀ ≤ s.re → ‖s‖ ≤ T → ‖Fseq N s - Fseq M s‖ ≤ ε) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn Fseq F Filter.atTop halfPlaneHalf := by
  have hpointwise : ∀ s ∈ halfPlaneHalf, ∃ L : ℂ,
      Filter.Tendsto (fun N => Fseq N s) Filter.atTop (nhds L) := by
    intro s hs
    have hσ₀ : (1 / 2 : ℝ) < (s.re + 1 / 2) / 2 := by
      have : (1 / 2 : ℝ) < s.re := hs
      linarith
    have hre : (s.re + 1 / 2) / 2 ≤ s.re := by
      have : (1 / 2 : ℝ) < s.re := hs
      linarith
    have hT_pos : 0 < ‖s‖ + 1 := by positivity
    have hc : CauchySeq (fun N => Fseq N s) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hcauchy ((s.re + 1 / 2) / 2) (‖s‖ + 1) (ε / 2) hσ₀ hT_pos (half_pos hε) with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]
        exact lt_of_le_of_lt (hN₀ m n hm hmn s hre (by linarith)) (half_lt_self hε)
      · exact lt_of_le_of_lt (hN₀ n m hn hnm s hre (by linarith)) (half_lt_self hε)
    exact cauchySeq_tendsto_of_complete hc
  let F : ℂ → ℂ := fun s => Filter.limUnder Filter.atTop (fun N => Fseq N s)
  have hF_lim : ∀ s ∈ halfPlaneHalf, Filter.Tendsto (fun N => Fseq N s) Filter.atTop (nhds (F s)) := by
    intro s hs
    exact tendsto_nhds_limUnder (hpointwise s hs)
  refine ⟨F, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  set σ₀ : ℝ := (x.re + 1 / 2) / 2
  set T : ℝ := ‖x‖ + 1
  have hσ₀_gt : (1 / 2 : ℝ) < σ₀ := by have : (1 / 2 : ℝ) < x.re := hx; dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < x.re := by have : (1 / 2 : ℝ) < x.re := hx; dsimp [σ₀]; linarith
  have hT_pos : 0 < T := by positivity
  let U : Set ℂ := {s : ℂ | σ₀ < s.re ∧ ‖s‖ < T}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hx_mem : x ∈ U := ⟨hσ₀_lt, by dsimp [T]; linarith⟩
  have hU_nhds : U ∈ nhdsWithin x halfPlaneHalf :=
    nhdsWithin_le_nhds (hU_open.mem_nhds hx_mem)
  rcases hcauchy σ₀ T (ε / 2) hσ₀_gt hT_pos (half_pos hε) with ⟨N₀, hN₀⟩
  refine ⟨U, hU_nhds, Filter.eventually_atTop.mpr ⟨N₀, fun M hM y hy => ?_⟩⟩
  have hy_half : y ∈ halfPlaneHalf := lt_trans hσ₀_gt hy.1
  have hlim_norm : Filter.Tendsto (fun N => ‖Fseq N y - Fseq M y‖) Filter.atTop
      (nhds ‖F y - Fseq M y‖) :=
    ((hF_lim y hy_half).sub tendsto_const_nhds).norm
  have hle : ‖F y - Fseq M y‖ ≤ ε / 2 := by
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    exact hN₀ M N hM hMN y hy.1.le hy.2.le
  rw [dist_eq_norm]
  linarith

/-- **Sections 3 & 6 (Theorem 3.1(ii) & Theorem 1.2 — locally uniform convergence on `Re s > 1/2`):**
Given `P : PrimeData` with linear prime-count bound `π_D^S(x) ≤ K x` and centered trace
coefficients `b : P.Prime → ℕ → ℂ` satisfying:
- `IsO_SqrtLog (fun x => ∑ v ∈ P.primesUpTo x, b v 1)` (the `j = 1` prime estimate), and
- uniform boundedness `‖b v j‖ ≤ B` for higher prime powers `j ≥ 2`,
the Dirichlet-logarithm partial sums `eulerLogPartialOf P b N` converge locally uniformly on
`halfPlaneHalf = {s : ℂ | Re s > 1/2}`. -/
theorem dirichlet_log_locally_uniform_of_prime_bound
    (P : PrimeData) (b : P.Prime → ℕ → ℂ)
    (h1 : IsO_SqrtLog (fun x => ∑ v ∈ P.primesUpTo x, b v 1))
    (h2 : ∃ B : ℝ, 0 < B ∧ ∀ v (j : ℕ), 2 ≤ j → ‖b v j‖ ≤ B)
    (hcount : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → P.piCount x ≤ K * x) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (eulerLogPartialOf P b) F Filter.atTop halfPlaneHalf := by
  classical
  rcases h1 with ⟨C₁, hC₁_pos, h1_bd⟩
  rcases h2 with ⟨B, hB_pos, h2_bd⟩
  rcases hcount with ⟨K, hK_pos, hcount_bd⟩
  -- Define j=1 and j≥2 parts of eulerLogPartialOf
  let F1 : ℕ → ℂ → ℂ := fun N s =>
    ∑ v ∈ P.primesUpTo (N : ℝ), b v 1 * ((P.norm v : ℂ) ^ (-s))
  let F2 : ℕ → ℂ → ℂ := fun N s =>
    ∑ v ∈ P.primesUpTo (N : ℝ),
      ∑ j ∈ (Finset.Icc 2 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N),
        b v j * ((P.norm v : ℂ) ^ (-(j : ℂ) * s)) / (j : ℂ)
  have hsplit : ∀ N : ℕ, 2 ≤ N → ∀ s : ℂ, eulerLogPartialOf P b N s = F1 N s + F2 N s := by
    intro N hN s
    unfold eulerLogPartialOf
    dsimp only [F1, F2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have hv_le : P.norm v ≤ N := by
      have := (P.hprimes_mem (N : ℝ) v).mp hv
      exact_mod_cast this
    have hlog_ge1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
    have hset :
        (Finset.Icc 1 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N) =
          insert 1 ((Finset.Icc 2 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hp⟩
        by_cases h1j : j = 1
        · exact Or.inl h1j
        · exact Or.inr ⟨⟨by omega, hj2⟩, hp⟩
      · rintro (rfl | ⟨⟨hj2, hjhi⟩, hp⟩)
        · exact ⟨⟨le_rfl, hlog_ge1⟩, by simpa using hv_le⟩
        · exact ⟨⟨by omega, hjhi⟩, hp⟩
    have hnot : 1 ∉ (Finset.Icc 2 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot]
    simp
  -- Apply the uniform-Cauchy-on-boxes criterion
  refine exists_tendstoLocallyUniformlyOn_of_uniformCauchy_on_boxes (eulerLogPartialOf P b) ?_
  intro σ₀ T ε hσ₀ hT_pos hε
  set δ : ℝ := (σ₀ - 1 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set σ₁ : ℝ := σ₀ - δ
  have hσ₁_gt : (1 / 2 : ℝ) < σ₁ := by dsimp [σ₁, δ]; linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have h2σ₁_gt1 : 1 < 2 * σ₁ := by linarith
  -- Step A: Uniform Cauchy bound for F1 on {σ₀ ≤ s.re, ‖s‖ ≤ T}
  let S1 : ℕ → ℂ := fun n => ∑ v ∈ P.primesUpTo (n : ℝ), b v 1
  have hS1_rpow : ∀ n : ℕ, 2 ≤ n →
      ‖S1 n‖ ≤ (C₁ * (2 : ℝ) ^ δ / δ) * (n : ℝ) ^ (1 / 2 + δ) := by
    intro n hn
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_bd : Real.log (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ δ / δ :=
      log_le_rpow_div (by linarith) hδ_pos
    have hmul_rpow : (2 * (n : ℝ)) ^ δ = (2 : ℝ) ^ δ * (n : ℝ) ^ δ :=
      Real.mul_rpow (by norm_num) hn_pos.le
    have hsqrt_rpow : Real.sqrt (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (1 / 2 + δ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    calc ‖S1 n‖ ≤ C₁ * Real.sqrt (n : ℝ) * Real.log (2 * (n : ℝ)) := h1_bd (n : ℝ) hn_real
      _ ≤ C₁ * Real.sqrt (n : ℝ) * ((2 * (n : ℝ)) ^ δ / δ) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (C₁ * (2 : ℝ) ^ δ / δ) * (Real.sqrt (n : ℝ) * (n : ℝ) ^ δ) := by
          rw [hmul_rpow]; ring
      _ = (C₁ * (2 : ℝ) ^ δ / δ) * (n : ℝ) ^ (1 / 2 + δ) := by rw [hsqrt_rpow]
  set C₁' : ℝ := C₁ * (2 : ℝ) ^ δ / δ
  have hC₁'_pos : 0 < C₁' := by positivity
  have hF1_diff : ∀ M N : ℕ, 2 ≤ M → M < N → ∀ s : ℂ, σ₀ ≤ s.re → ‖s‖ ≤ T →
      ‖F1 N s - F1 M s‖ ≤
        C₁' * (N : ℝ) ^ (-δ) + C₁' * (M : ℝ) ^ (-δ) +
          C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ)) := by
    intro M N hM hMN s hs_re hs_norm
    have hsub : F1 N s - F1 M s =
        ∑ k ∈ Finset.Ioc M N, ((k : ℂ) ^ (-s)) * (S1 k - S1 (k - 1)) := by
      -- Group F1 N s - F1 M s by norm k ∈ (M, N]
      have hsubset : P.primesUpTo (M : ℝ) ⊆ P.primesUpTo (N : ℝ) := by
        intro v hv
        rw [P.hprimes_mem] at hv ⊢
        exact le_trans hv (by exact_mod_cast hMN.le)
      dsimp only [F1]
      rw [← Finset.sum_sdiff hsubset, add_sub_cancel_right]
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.norm) (t := Finset.Ioc M N)]
      · refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.mem_Ioc] at hk
        have hfib_eq :
            (P.primesUpTo (N : ℝ) \ P.primesUpTo (M : ℝ)).filter (fun v => P.norm v = k) =
              P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_sdiff, P.hprimes_mem]
          constructor
          · rintro ⟨⟨_, _⟩, hvk⟩
            constructor
            · exact_mod_cast (by omega : P.norm v ≤ k)
            · push Not; exact_mod_cast (by omega : k - 1 < P.norm v)
          · rintro ⟨h1v, h2v⟩
            have hv1 : P.norm v ≤ k := by exact_mod_cast h1v
            have hv2 : ¬ P.norm v ≤ k - 1 := by
              intro h; exact h2v (by exact_mod_cast h)
            have hvk : P.norm v = k := by omega
            refine ⟨⟨?_, ?_⟩, hvk⟩
            · exact_mod_cast (by omega : P.norm v ≤ N)
            · intro h
              have hleM : P.norm v ≤ M := by exact_mod_cast h
              omega
        rw [hfib_eq]
        have hsub_k : P.primesUpTo ((k - 1 : ℕ) : ℝ) ⊆ P.primesUpTo (k : ℝ) := by
          intro v hv; rw [P.hprimes_mem] at hv ⊢
          exact le_trans hv (by exact_mod_cast Nat.sub_le k 1)
        have hS1_diff : S1 k - S1 (k - 1) =
            ∑ v ∈ P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ), b v 1 := by
          dsimp only [S1]
          rw [← Finset.sum_sdiff hsub_k, add_sub_cancel_right]
        rw [hS1_diff, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v hv
        rw [Finset.mem_sdiff, P.hprimes_mem, P.hprimes_mem] at hv
        have hv1 : P.norm v ≤ k := by exact_mod_cast hv.1
        have hv2 : ¬ P.norm v ≤ k - 1 := by intro h; exact hv.2 (by exact_mod_cast h)
        have hvk : P.norm v = k := by omega
        rw [hvk, mul_comm]
      · intro v hv
        rw [Finset.mem_sdiff, P.hprimes_mem, P.hprimes_mem] at hv
        rw [Finset.mem_Ioc]
        refine ⟨?_, by exact_mod_cast hv.1⟩
        by_contra hle
        push Not at hle
        exact hv.2 (by exact_mod_cast hle)
    rw [hsub, abel_summation_Ioc S1 (fun k => (k : ℂ) ^ (-s)) M N hMN]
    have hN_ge2 : 2 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
    have hbdN : ‖(N : ℂ) ^ (-s) * S1 N‖ ≤ C₁' * (N : ℝ) ^ (-δ) := by
      rw [norm_mul, norm_cpow_neg_eq (by omega : 0 < N)]
      have hreN : (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      calc (N : ℝ) ^ (-s.re) * ‖S1 N‖
          ≤ (N : ℝ) ^ (-σ₀) * (C₁' * (N : ℝ) ^ (1 / 2 + δ)) :=
            mul_le_mul hreN (hS1_rpow N hN_ge2) (norm_nonneg _) (Real.rpow_nonneg hN_pos.le _)
        _ = C₁' * ((N : ℝ) ^ (-σ₀) * (N : ℝ) ^ (1 / 2 + δ)) := by ring
        _ = C₁' * (N : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add hN_pos]
            congr 2; dsimp [δ]; ring
    have hbdM : ‖((M + 1 : ℕ) : ℂ) ^ (-s) * S1 M‖ ≤ C₁' * (M : ℝ) ^ (-δ) := by
      rw [norm_mul, norm_cpow_neg_eq (by omega : 0 < M + 1)]
      have hreM1 : ((M + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((M + 1 : ℕ) : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M + 1)) (by linarith)
      have hM_le : ((M + 1 : ℕ) : ℝ) ^ (-σ₀) ≤ (M : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast Nat.le_succ M) (by linarith)
      calc ((M + 1 : ℕ) : ℝ) ^ (-s.re) * ‖S1 M‖
          ≤ (M : ℝ) ^ (-σ₀) * (C₁' * (M : ℝ) ^ (1 / 2 + δ)) :=
            mul_le_mul (le_trans hreM1 hM_le) (hS1_rpow M hM) (norm_nonneg _)
              (Real.rpow_nonneg hM_pos.le _)
        _ = C₁' * ((M : ℝ) ^ (-σ₀) * (M : ℝ) ^ (1 / 2 + δ)) := by ring
        _ = C₁' * (M : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add hM_pos]
            congr 2; dsimp [δ]; ring
    have hbdSum :
        ‖∑ k ∈ Finset.Ico (M + 1) N, ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) * S1 k‖ ≤
          C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ)) := by
      calc ‖∑ k ∈ Finset.Ico (M + 1) N, ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) * S1 k‖
          ≤ ∑ k ∈ Finset.Ico (M + 1) N, ‖((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) * S1 k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico (M + 1) N, C₁' * T * (k : ℝ) ^ (-(1 + δ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            have hk_ge2 : 2 ≤ k := by omega
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            rw [norm_mul]
            calc ‖(k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ * ‖S1 k‖
                ≤ (T * (k : ℝ) ^ (-σ₀ - 1)) * (C₁' * (k : ℝ) ^ (1 / 2 + δ)) :=
                  mul_le_mul (norm_cpow_neg_sub_next_le hk_ge2 hσ₀_pos hs_re hs_norm)
                    (hS1_rpow k hk_ge2) (norm_nonneg _) (by positivity)
              _ = C₁' * T * ((k : ℝ) ^ (-σ₀ - 1) * (k : ℝ) ^ (1 / 2 + δ)) := by ring
              _ = C₁' * T * (k : ℝ) ^ (-(1 + δ)) := by
                  rw [← Real.rpow_add hk_pos]
                  congr 2; dsimp [δ]; ring
        _ = C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ)) := by
            rw [← Finset.mul_sum]
    have htri1 := norm_add_le
      ((N : ℂ) ^ (-s) * S1 N - ((M + 1 : ℕ) : ℂ) ^ (-s) * S1 M)
      (∑ k ∈ Finset.Ico (M + 1) N, ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) * S1 k)
    have htri2 := norm_sub_le ((N : ℂ) ^ (-s) * S1 N) (((M + 1 : ℕ) : ℂ) ^ (-s) * S1 M)
    linarith
  -- Step B: Uniform bound on ∑_{v ∈ primesUpTo N} q_v^{-2 σ₁} independent of N
  have hsum_2σ₁ : Summable (fun k : ℕ => (k : ℝ) ^ (-(2 * σ₁))) :=
    summable_nat_rpow_neg_of_one_lt h2σ₁_gt1
  set M_sum : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(2 * σ₁))
  have hM_sum_nonneg : 0 ≤ M_sum := tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hprime_rpow_bd : ∀ N : ℕ, 2 ≤ N →
      ∑ v ∈ P.primesUpTo (N : ℝ), (P.norm v : ℝ) ^ (-(2 * σ₁)) ≤
        K + 2 * σ₁ * K * M_sum := by
    intro N hN
    let A : ℕ → ℝ := fun n => P.piCount (n : ℝ)
    have hA1 : A 1 = 0 := by
      have hemp : P.primesUpTo (1 : ℝ) = ∅ := by
        ext v; simp only [P.hprimes_mem, Finset.notMem_empty, iff_false, not_le]
        have hv : 1 < P.norm v := lt_of_lt_of_le Nat.one_lt_two (P.hnorm_ge_two v)
        exact_mod_cast hv
      simp [A, PrimeData.piCount, hemp]
    have hfib : ∑ v ∈ P.primesUpTo (N : ℝ), (P.norm v : ℝ) ^ (-(2 * σ₁)) =
        ∑ k ∈ Finset.Icc 2 N, (k : ℝ) ^ (-(2 * σ₁)) * (A k - A (k - 1)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.norm) (t := Finset.Icc 2 N)]
      · refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hfib_eq : (P.primesUpTo (N : ℝ)).filter (fun v => P.norm v = k) =
            P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ) := by
          ext v; simp only [Finset.mem_filter, P.hprimes_mem]
          constructor
          · rintro ⟨_, hvk⟩
            rw [Finset.mem_sdiff, P.hprimes_mem, P.hprimes_mem]
            exact ⟨by exact_mod_cast (by omega : P.norm v ≤ k),
              by push Not; exact_mod_cast (by omega : k - 1 < P.norm v)⟩
          · intro hv
            rw [Finset.mem_sdiff, P.hprimes_mem, P.hprimes_mem] at hv
            have hv1 : P.norm v ≤ k := by exact_mod_cast hv.1
            have hv2 : ¬ P.norm v ≤ k - 1 := fun h => hv.2 (by exact_mod_cast h)
            have hvk : P.norm v = k := by omega
            exact ⟨by exact_mod_cast (by omega : P.norm v ≤ N), hvk⟩
        rw [hfib_eq]
        have hsub_k : P.primesUpTo ((k - 1 : ℕ) : ℝ) ⊆ P.primesUpTo (k : ℝ) := by
          intro v hv; rw [P.hprimes_mem] at hv ⊢
          exact le_trans hv (by exact_mod_cast Nat.sub_le k 1)
        have hsum_const :
            ∑ v ∈ P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ),
              (P.norm v : ℝ) ^ (-(2 * σ₁)) =
              ((P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ)).card : ℝ) *
                (k : ℝ) ^ (-(2 * σ₁)) := by
          have hcongr : ∀ v ∈ P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ),
              (P.norm v : ℝ) ^ (-(2 * σ₁)) = (k : ℝ) ^ (-(2 * σ₁)) := by
            intro v hv
            rw [Finset.mem_sdiff, P.hprimes_mem, P.hprimes_mem] at hv
            have hv1 : P.norm v ≤ k := by exact_mod_cast hv.1
            have hv2 : ¬ P.norm v ≤ k - 1 := fun h => hv.2 (by exact_mod_cast h)
            have hvk : P.norm v = k := by omega
            rw [hvk]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_const]
        have hcard :
            ((P.primesUpTo (k : ℝ) \ P.primesUpTo ((k - 1 : ℕ) : ℝ)).card : ℝ) =
              A k - A (k - 1) := by
          dsimp only [A, PrimeData.piCount]
          rw [Finset.card_sdiff_of_subset hsub_k, Nat.cast_sub (Finset.card_le_card hsub_k)]
        rw [hcard, mul_comm]
      · intro v hv
        rw [Finset.mem_Icc]
        exact ⟨P.hnorm_ge_two v, by exact_mod_cast (P.hprimes_mem (N : ℝ) v).mp hv⟩
    rw [hfib, abel_summation_real_Icc A (fun k => (k : ℝ) ^ (-(2 * σ₁))) hA1 N hN]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hterm1 : (N : ℝ) ^ (-(2 * σ₁)) * A N ≤ K := by
      have hAN : A N ≤ K * (N : ℝ) := hcount_bd (N : ℝ) (by exact_mod_cast hN)
      have hpow_le : (N : ℝ) ^ (1 - 2 * σ₁) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
      calc (N : ℝ) ^ (-(2 * σ₁)) * A N
          ≤ (N : ℝ) ^ (-(2 * σ₁)) * (K * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hAN (Real.rpow_nonneg hN_pos.le _)
        _ = K * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * σ₁))) := by rw [Real.rpow_one]; ring
        _ = K * (N : ℝ) ^ (1 - 2 * σ₁) := by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        _ = K := mul_one K
    have hterm2 :
        ∑ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ (-(2 * σ₁)) - ((k + 1 : ℕ) : ℝ) ^ (-(2 * σ₁))) * A k ≤
          2 * σ₁ * K * M_sum := by
      have h1 :
          ∑ k ∈ Finset.Ico 2 N, ((k : ℝ) ^ (-(2 * σ₁)) - ((k + 1 : ℕ) : ℝ) ^ (-(2 * σ₁))) * A k ≤
            ∑ k ∈ Finset.Ico 2 N, (2 * σ₁ * K) * (k : ℝ) ^ (-(2 * σ₁)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hk_ge2 : 2 ≤ k := hk.1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hAk_nonneg : 0 ≤ A k := Nat.cast_nonneg _
        have hAk_le : A k ≤ K * (k : ℝ) := hcount_bd (k : ℝ) (by exact_mod_cast hk_ge2)
        have hdiff_le := rpow_neg_sub_next_le hk_ge2 (by linarith : 0 < 2 * σ₁)
        have hdiff_nonneg : 0 ≤ (k : ℝ) ^ (-(2 * σ₁)) - ((k + 1 : ℕ) : ℝ) ^ (-(2 * σ₁)) := by
          have hle_exp : -(2 * σ₁) ≤ 0 := by linarith
          have := Real.rpow_le_rpow_of_nonpos hk_pos
            (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) hle_exp
          linarith
        calc ((k : ℝ) ^ (-(2 * σ₁)) - ((k + 1 : ℕ) : ℝ) ^ (-(2 * σ₁))) * A k
            ≤ (2 * σ₁ * (k : ℝ) ^ (-(2 * σ₁) - 1)) * (K * (k : ℝ)) :=
              mul_le_mul hdiff_le hAk_le hAk_nonneg (by positivity)
          _ = (2 * σ₁ * K) * ((k : ℝ) ^ (-(2 * σ₁) - 1) * (k : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (2 * σ₁ * K) * (k : ℝ) ^ (-(2 * σ₁)) := by
              rw [← Real.rpow_add hk_pos]
              congr 2; ring
      have h2 : ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(2 * σ₁)) ≤ M_sum :=
        hsum_2σ₁.sum_le_tsum (Finset.Ico 2 N) fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _
      calc ∑ k ∈ Finset.Ico 2 N,
              ((k : ℝ) ^ (-(2 * σ₁)) - ((k + 1 : ℕ) : ℝ) ^ (-(2 * σ₁))) * A k
          ≤ ∑ k ∈ Finset.Ico 2 N, (2 * σ₁ * K) * (k : ℝ) ^ (-(2 * σ₁)) := h1
        _ = (2 * σ₁ * K) * ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(2 * σ₁)) := by rw [← Finset.mul_sum]
        _ ≤ (2 * σ₁ * K) * M_sum := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * σ₁ * K * M_sum := by ring
    linarith
  -- Step C: Uniform Cauchy bound for F2 on {σ₀ ≤ s.re}
  set C₂ : ℝ := 4 * B * (K + 2 * σ₁ * K * M_sum)
  have hC₂_pos : 0 < C₂ := by positivity
  have hF2_diff : ∀ M N : ℕ, 2 ≤ M → M ≤ N → ∀ s : ℂ, σ₀ ≤ s.re →
      ‖F2 N s - F2 M s‖ ≤ C₂ * (M : ℝ) ^ (-δ) := by
    intro M N hM hMN s hs_re
    -- Express F2 N s - F2 M s as sum over v ∈ primesUpTo N and j ≥ 2 with M < q_v^j ≤ N
    have hsubset : P.primesUpTo (M : ℝ) ⊆ P.primesUpTo (N : ℝ) := by
      intro v hv; rw [P.hprimes_mem] at hv ⊢
      exact le_trans hv (by exact_mod_cast hMN)
    let innerN : P.Prime → Finset ℕ := fun v =>
      (Finset.Icc 2 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N)
    let innerM : P.Prime → Finset ℕ := fun v =>
      (Finset.Icc 2 (Nat.log 2 M)).filter (fun j => (P.norm v) ^ j ≤ M)
    let term : P.Prime → ℕ → ℂ := fun v j =>
      b v j * ((P.norm v : ℂ) ^ (-(j : ℂ) * s)) / (j : ℂ)
    have hinner_sub : ∀ v, innerM v ⊆ innerN v := by
      intro v j hj
      simp only [innerM, innerN, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨hj.1.1, le_trans hj.1.2 (Nat.log_mono_right hMN)⟩, le_trans hj.2 hMN⟩
    have hinnerM_empty_of_not_mem : ∀ v, v ∉ P.primesUpTo (M : ℝ) → innerM v = ∅ := by
      intro v hv
      ext j
      simp only [innerM, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hj2, _⟩, hpow⟩
      apply hv
      rw [P.hprimes_mem]
      have hq_le : P.norm v ≤ (P.norm v) ^ j :=
        Nat.le_self_pow (by omega : j ≠ 0) (P.norm v)
      exact_mod_cast le_trans hq_le hpow
    have hF2_M_eq : F2 M s = ∑ v ∈ P.primesUpTo (N : ℝ), ∑ j ∈ innerM v, term v j := by
      dsimp only [F2]
      refine Finset.sum_subset hsubset ?_
      intro v _ hvM
      change ∑ j ∈ innerM v, term v j = 0
      rw [hinnerM_empty_of_not_mem v hvM, Finset.sum_empty]
    have hF2_sub : F2 N s - F2 M s =
        ∑ v ∈ P.primesUpTo (N : ℝ), ∑ j ∈ innerN v \ innerM v, term v j := by
      rw [hF2_M_eq]
      dsimp only [F2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_sdiff (hinner_sub v), add_sub_cancel_right]
    rw [hF2_sub]
    have hterm_bd : ∀ v ∈ P.primesUpTo (N : ℝ), ∀ j ∈ innerN v \ innerM v,
        ‖term v j‖ ≤ B * (M : ℝ) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) := by
      intro v _ j hj
      rw [Finset.mem_sdiff] at hj
      have hjN : 2 ≤ j ∧ j ≤ Nat.log 2 N ∧ (P.norm v) ^ j ≤ N := by
        have h1 := hj.1
        simp only [innerN, Finset.mem_filter, Finset.mem_Icc] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      have hgtM : M < (P.norm v) ^ j := by
        by_contra hle
        push Not at hle
        apply hj.2
        simp only [innerM, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hjN.1, ?_⟩, hle⟩
        have h2j : 2 ^ j ≤ (P.norm v) ^ j := Nat.pow_le_pow_left (P.hnorm_ge_two v) j
        exact Nat.le_log_of_pow_le (by norm_num) (le_trans h2j hle)
      have hq_ge2 : 2 ≤ P.norm v := P.hnorm_ge_two v
      have hq_pos : (0 : ℝ) < (P.norm v : ℝ) := by exact_mod_cast (by omega : 0 < P.norm v)
      have hq_ge1 : (1 : ℝ) ≤ (P.norm v : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.norm v)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      dsimp only [term]
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have hcpow_norm : ‖(P.norm v : ℂ) ^ (-(j : ℂ) * s)‖ =
          (P.norm v : ℝ) ^ (-(j : ℝ) * s.re) := by
        have h1 : -(j : ℂ) * s = -((j : ℂ) * s) := by ring
        rw [h1, norm_cpow_neg_eq (by omega : 0 < P.norm v)]
        congr 1
        simp [Complex.mul_re]
      rw [hcpow_norm]
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have hdiv_le : (‖b v j‖ * (P.norm v : ℝ) ^ (-(j : ℝ) * s.re)) / (j : ℝ) ≤
          ‖b v j‖ * (P.norm v : ℝ) ^ (-(j : ℝ) * s.re) :=
        div_le_self (by positivity) hj_ge1
      have hre_le : (P.norm v : ℝ) ^ (-(j : ℝ) * s.re) ≤ (P.norm v : ℝ) ^ (-(j : ℝ) * σ₀) := by
        refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hsplit_exp : (P.norm v : ℝ) ^ (-(j : ℝ) * σ₀) =
          ((P.norm v : ℝ) ^ (j : ℝ)) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) := by
        rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
        congr 1; dsimp [σ₁]; ring
      have hM_rpow : ((P.norm v : ℝ) ^ (j : ℝ)) ^ (-δ) ≤ (M : ℝ) ^ (-δ) := by
        have hgt_real : (M : ℝ) ≤ (P.norm v : ℝ) ^ (j : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hgtM.le
        exact Real.rpow_le_rpow_of_nonpos hM_pos hgt_real (by linarith)
      calc (‖b v j‖ * (P.norm v : ℝ) ^ (-(j : ℝ) * s.re)) / (j : ℝ)
          ≤ ‖b v j‖ * (P.norm v : ℝ) ^ (-(j : ℝ) * s.re) := hdiv_le
        _ ≤ B * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₀) :=
            mul_le_mul (h2_bd v j hjN.1) hre_le (Real.rpow_nonneg hq_pos.le _) hB_pos.le
        _ = B * (((P.norm v : ℝ) ^ (j : ℝ)) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁)) := by
            rw [hsplit_exp]
        _ ≤ B * ((M : ℝ) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_rpow (Real.rpow_nonneg hq_pos.le _)) hB_pos.le
        _ = B * (M : ℝ) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) := by ring
    have hgeom_v : ∀ v ∈ P.primesUpTo (N : ℝ),
        ∑ j ∈ innerN v \ innerM v, (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) ≤
          4 * (P.norm v : ℝ) ^ (-(2 * σ₁)) := by
      intro v _
      have hq_ge2 : (2 : ℝ) ≤ (P.norm v : ℝ) := by exact_mod_cast P.hnorm_ge_two v
      have hq_pos : (0 : ℝ) < (P.norm v : ℝ) := by linarith
      set r : ℝ := (P.norm v : ℝ) ^ (-σ₁)
      have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hq_pos.le _
      have hr_le : r ≤ (3 / 4 : ℝ) := by
        have h1 : r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          calc r = (P.norm v : ℝ) ^ (-σ₁) := rfl
            _ ≤ (P.norm v : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (by norm_num)
        have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) := by
          have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hpos2 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
          nlinarith
        exact le_trans h1 h2
      have hsub_Icc : innerN v \ innerM v ⊆ Finset.Icc 2 (Nat.log 2 N) := fun j hj => by
        have := (Finset.mem_sdiff.mp hj).1
        exact (Finset.mem_filter.mp this).1
      have hrew : ∀ j : ℕ, (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) = r ^ j := by
        intro j
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1; ring
      have hsq_r : r ^ 2 = (P.norm v : ℝ) ^ (-(2 * σ₁)) := by
        rw [← hrew 2]
        congr 1
        push_cast
        ring
      calc ∑ j ∈ innerN v \ innerM v, (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁)
          ≤ ∑ j ∈ Finset.Icc 2 (Nat.log 2 N), (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc
              fun j _ _ => Real.rpow_nonneg hq_pos.le _
        _ = ∑ j ∈ Finset.Icc 2 (Nat.log 2 N), r ^ j :=
            Finset.sum_congr rfl fun j _ => hrew j
        _ ≤ r ^ 2 / (1 - r) := geom_tail_sum_le hr_nonneg (by linarith) (Nat.log 2 N)
        _ ≤ r ^ 2 / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) (by linarith)
        _ = 4 * r ^ 2 := by ring
        _ = 4 * (P.norm v : ℝ) ^ (-(2 * σ₁)) := by rw [hsq_r]
    calc ‖∑ v ∈ P.primesUpTo (N : ℝ), ∑ j ∈ innerN v \ innerM v, term v j‖
        ≤ ∑ v ∈ P.primesUpTo (N : ℝ), ‖∑ j ∈ innerN v \ innerM v, term v j‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ P.primesUpTo (N : ℝ), ∑ j ∈ innerN v \ innerM v, ‖term v j‖ :=
          Finset.sum_le_sum fun v _ => norm_sum_le _ _
      _ ≤ ∑ v ∈ P.primesUpTo (N : ℝ),
            ∑ j ∈ innerN v \ innerM v, B * (M : ℝ) ^ (-δ) * (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j hj => hterm_bd v hv j hj
      _ = B * (M : ℝ) ^ (-δ) *
            ∑ v ∈ P.primesUpTo (N : ℝ),
              ∑ j ∈ innerN v \ innerM v, (P.norm v : ℝ) ^ (-(j : ℝ) * σ₁) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ B * (M : ℝ) ^ (-δ) *
            ∑ v ∈ P.primesUpTo (N : ℝ), 4 * (P.norm v : ℝ) ^ (-(2 * σ₁)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgeom_v) (by positivity)
      _ = 4 * B * (M : ℝ) ^ (-δ) *
            ∑ v ∈ P.primesUpTo (N : ℝ), (P.norm v : ℝ) ^ (-(2 * σ₁)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * B * (M : ℝ) ^ (-δ) * (K + 2 * σ₁ * K * M_sum) :=
          mul_le_mul_of_nonneg_left (hprime_rpow_bd N (le_trans hM hMN)) (by positivity)
      _ = C₂ * (M : ℝ) ^ (-δ) := by dsimp [C₂]; ring
  -- Step D: Combine Steps A and C to pick N₀
  have hpow_lim := rpow_neg_tendsto_zero hδ_pos
  have h1_ev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-δ) < ε / (4 * (2 * C₁' + C₂)) := by
    have hpos : 0 < ε / (4 * (2 * C₁' + C₂)) := by positivity
    have := (Metric.tendsto_nhds.mp hpow_lim) _ hpos
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
    exact hn
  rcases Filter.eventually_atTop.mp h1_ev with ⟨N₁, hN₁⟩
  have hsum_δ : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 + δ))) :=
    summable_nat_rpow_neg_of_one_lt (by linarith)
  rcases sum_Ico_tail_small hsum_δ
      (show 0 < ε / (4 * C₁' * T) by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max 2 (max N₁ N₂), fun M N hM hMN s hs_re hs_norm => ?_⟩
  have hM_ge2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hM_N1 : N₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_N2 : N₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hN_ge2 : 2 ≤ N := le_trans hM_ge2 hMN
  have hN_N1 : N₁ ≤ N := le_trans hM_N1 hMN
  by_cases heq : M = N
  · subst heq; simp [hε.le]
  have hM_lt_N : M < N := lt_of_le_of_ne hMN heq
  rw [hsplit N hN_ge2 s, hsplit M hM_ge2 s]
  have hsub_eq : (F1 N s + F2 N s) - (F1 M s + F2 M s) =
      (F1 N s - F1 M s) + (F2 N s - F2 M s) := by ring
  rw [hsub_eq]
  have hbdF1 := hF1_diff M N hM_ge2 hM_lt_N s hs_re hs_norm
  have hbdF2 := hF2_diff M N hM_ge2 hMN s hs_re
  have hM_small := hN₁ M hM_N1
  have hN_small := hN₁ N hN_N1
  have htail_small : ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ)) ≤ ε / (4 * C₁' * T) :=
    hN₂ (M + 1) N (by omega) hM_lt_N
  have hpart1 : C₁' * (N : ℝ) ^ (-δ) + C₁' * (M : ℝ) ^ (-δ) + C₂ * (M : ℝ) ^ (-δ) ≤ ε / 2 := by
    have hdenom : 0 < 4 * (2 * C₁' + C₂) := by positivity
    have h1a : (N : ℝ) ^ (-δ) ≤ ε / (4 * (2 * C₁' + C₂)) := hN_small.le
    have h1b : (M : ℝ) ^ (-δ) ≤ ε / (4 * (2 * C₁' + C₂)) := hM_small.le
    calc C₁' * (N : ℝ) ^ (-δ) + C₁' * (M : ℝ) ^ (-δ) + C₂ * (M : ℝ) ^ (-δ)
        ≤ C₁' * (ε / (4 * (2 * C₁' + C₂))) + C₁' * (ε / (4 * (2 * C₁' + C₂))) +
            C₂ * (ε / (4 * (2 * C₁' + C₂))) := by gcongr
      _ = (2 * C₁' + C₂) * (ε / (4 * (2 * C₁' + C₂))) := by ring
      _ = ε / 4 := by field_simp [show 2 * C₁' + C₂ ≠ 0 by positivity]
      _ ≤ ε / 2 := by linarith
  have hpart2 : C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ)) ≤ ε / 4 := by
    calc C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ))
        ≤ C₁' * T * (ε / (4 * C₁' * T)) :=
          mul_le_mul_of_nonneg_left htail_small (by positivity)
      _ = ε / 4 := by field_simp [hC₁'_pos.ne', hT_pos.ne']
  calc ‖(F1 N s - F1 M s) + (F2 N s - F2 M s)‖
      ≤ ‖F1 N s - F1 M s‖ + ‖F2 N s - F2 M s‖ := norm_add_le _ _
    _ ≤ (C₁' * (N : ℝ) ^ (-δ) + C₁' * (M : ℝ) ^ (-δ) +
          C₁' * T * ∑ k ∈ Finset.Ico (M + 1) N, (k : ℝ) ^ (-(1 + δ))) +
          C₂ * (M : ℝ) ^ (-δ) := add_le_add hbdF1 hbdF2
    _ ≤ ε / 2 + ε / 4 := by linarith
    _ ≤ ε := by linarith

end MixedSatoTate.Proofs
