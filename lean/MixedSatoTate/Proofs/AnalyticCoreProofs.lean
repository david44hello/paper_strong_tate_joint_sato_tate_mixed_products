-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AnalyticCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs of pure-Mathlib analytic core theorems

This module proves the pure-Mathlib analytic core theorems of the project with zero external
hypotheses:
- `abel_partial_summation_prime_bound` (Section 3, Abel summation by parts on prime sums),
- `ball_volume_domination_contradiction` (Section 6, Lemma 6.1 ball-volume contradiction on `SO(3)`),
- `holomorphic_nonvanishing_exp_of_locally_uniform` (Section 6, Theorem 1.2 exponential continuation),
- `pole_order_of_holomorphic_unit_mul_zeta_pow` (Section 7, Theorem 1.1 analytic pole order),
- `conditional_haar_limit` (Section 7, Theorem 1.3 conditional Haar convergence),
- `weighted_power_sum_decomp` (Section 3, decomposition into `j = 1` and `j ≥ 2` prime powers),
- `euler_log_partial_holomorphic` (Section 6, holomorphy of finite Dirichlet-logarithm sums).
-/

@[expose] public section

namespace MixedSatoTate.Proofs

private lemma isOpen_halfPlaneHalf : IsOpen halfPlaneHalf :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma one_le_log_two_mul {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.log (2 * x) := by
  have hexp : Real.exp 1 ≤ 2 * x := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma log_two_mul_le_two_log {y : ℝ} (hy : 2 ≤ y) :
    Real.log (2 * y) ≤ 2 * Real.log y := by
  have hy_pos : 0 < y := by linarith
  rw [Real.log_mul (by norm_num) hy_pos.ne']
  have h2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  linarith

private lemma abel_summation_Icc (S w : ℕ → ℂ) (hS1 : S 1 = 0) :
    ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, w k * (S k - S (k - 1)) =
        w N * S N + ∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * S k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [hS1]
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotIcc : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]
      omega
    have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : m ∉ Finset.Ico 2 m := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert hnotIcc, ih, hIco, Finset.sum_insert hnotIco]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma sqrt_diff_telescope :
    ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Ico 2 N, (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        Real.sqrt (N : ℝ) := by
  intro N hN
  suffices h : ∑ k ∈ Finset.Ico 2 N, (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) =
      Real.sqrt ((N - 1 : ℕ) : ℝ) - Real.sqrt 1 by
    rw [h]
    have h1 : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1)
    have h2 : 0 ≤ Real.sqrt 1 := Real.sqrt_nonneg 1
    linarith
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : m ∉ Finset.Ico 2 m := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnotIco, ih]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring

private lemma inv_sqrt_le_two_sqrt_diff {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1_nonneg : 0 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
  have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hsk1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hkm1_le
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hdiff_mul :
      (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have h2 : (Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 = (k : ℝ) - 1 := by
      rw [Real.sq_sqrt (by exact_mod_cast Nat.zero_le (k - 1)), hkm1_eq]
    nlinarith
  have hmul :
      ((1 : ℝ) / Real.sqrt (k : ℝ)) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        (2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ))) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    rw [mul_assoc, hdiff_mul, mul_one]
    have hdiv : ((1 : ℝ) / Real.sqrt (k : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
        1 + Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt (k : ℝ) := by
      field_simp [hsk_pos.ne']
    rw [hdiv]
    have hrat : Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt (k : ℝ) ≤ 1 :=
      (div_le_one hsk_pos).mpr hsk1_le
    linarith
  exact le_of_mul_le_mul_right hmul hsum_pos

/-- **Section 3 (Abel summation by parts from weighted to unweighted prime sums):**
If `∑_{q_v ≤ x} (log q_v) b(v) + H(x) = O(√x log²(2x))` with `H(x) = O(√x)`, then
`∑_{q_v ≤ x} b(v) = O(√x log(2x))`. -/
theorem abel_partial_summation_prime_bound (P : PrimeData) (b : P.Prime → ℂ)
    (W H : ℝ → ℂ)
    (hdecomp : ∀ x, W x = (∑ v ∈ P.primesUpTo x, (Real.log (P.norm v : ℝ) : ℂ) * b v) + H x)
    (hW : IsO_SqrtLogSq W) (hH : IsO_Sqrt H) :
    IsO_SqrtLog (fun x => ∑ v ∈ P.primesUpTo x, b v) := by
  rcases hW with ⟨C₁, hC₁_pos, hW_bd⟩
  rcases hH with ⟨C₂, hC₂_pos, hH_bd⟩
  let C : ℝ := C₁ + C₂
  have hC_pos : 0 < C := add_pos hC₁_pos hC₂_pos
  let S : ℕ → ℂ := fun n =>
    ∑ v ∈ P.primesUpTo (n : ℝ), (Real.log (P.norm v : ℝ) : ℂ) * b v
  have hS1 : S 1 = 0 := by
    have hemp : P.primesUpTo (1 : ℝ) = ∅ := by
      ext v
      simp only [P.hprimes_mem, Finset.notMem_empty, iff_false, not_le]
      have hv : 1 < P.norm v := lt_of_lt_of_le Nat.one_lt_two (P.hnorm_ge_two v)
      exact_mod_cast hv
    dsimp only [S]
    rw [Nat.cast_one, hemp]
    simp
  have hS_bd : ∀ n : ℕ, 2 ≤ n →
      ‖S n‖ ≤ C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
    intro n hn
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hS_eq : S n = W (n : ℝ) - H (n : ℝ) := by
      have hd := hdecomp (n : ℝ)
      exact eq_sub_of_add_eq hd.symm
    rw [hS_eq]
    have hlog1 : 1 ≤ Real.log (2 * (n : ℝ)) := one_le_log_two_mul hn_real
    have hlogsq1 : 1 ≤ (Real.log (2 * (n : ℝ))) ^ 2 := by nlinarith
    have hsq_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    calc ‖W (n : ℝ) - H (n : ℝ)‖
        ≤ ‖W (n : ℝ)‖ + ‖H (n : ℝ)‖ := norm_sub_le _ _
      _ ≤ C₁ * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 +
            C₂ * Real.sqrt (n : ℝ) := add_le_add (hW_bd _ hn_real) (hH_bd _ hn_real)
      _ ≤ C₁ * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 +
            C₂ * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
          have hC2_sq_nonneg : 0 ≤ C₂ * Real.sqrt (n : ℝ) := mul_nonneg hC₂_pos.le hsq_nonneg
          nlinarith
      _ = C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
          dsimp [C]; ring
  refine ⟨10 * C, by positivity, ?_⟩
  intro x hx
  set N : ℕ := Nat.floor x
  have hx_nonneg : 0 ≤ x := by linarith
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
  have hprimes_eq : P.primesUpTo x = P.primesUpTo (N : ℝ) := by
    ext v
    simp only [P.hprimes_mem]
    constructor
    · intro hv
      have : P.norm v ≤ N := Nat.le_floor hv
      exact_mod_cast this
    · intro hv
      exact le_trans hv hN_le_x
  dsimp only
  rw [hprimes_eq]
  let c : ℕ → ℂ := fun k =>
    ∑ v ∈ (P.primesUpTo (N : ℝ)).filter (fun v => P.norm v = k), b v
  have hsum_b : ∑ v ∈ P.primesUpTo (N : ℝ), b v = ∑ k ∈ Finset.Icc 2 N, c k := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ b
    intro v hv
    rw [Finset.mem_Icc]
    refine ⟨P.hnorm_ge_two v, ?_⟩
    have hv' : (P.norm v : ℝ) ≤ (N : ℝ) := (P.hprimes_mem (N : ℝ) v).mp hv
    exact_mod_cast hv'
  have hS_fib : ∀ m : ℕ, m ≤ N →
      S m = ∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) : ℂ) * c k := by
    intro m hm
    have hsub_filter : ∀ k ∈ Finset.Icc 2 m,
        (P.primesUpTo (m : ℝ)).filter (fun v => P.norm v = k) =
          (P.primesUpTo (N : ℝ)).filter (fun v => P.norm v = k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      ext v
      simp only [Finset.mem_filter, P.hprimes_mem]
      constructor
      · rintro ⟨_, hvk⟩
        refine ⟨?_, hvk⟩
        have : P.norm v ≤ N := by omega
        exact_mod_cast this
      · rintro ⟨_, hvk⟩
        refine ⟨?_, hvk⟩
        have : P.norm v ≤ m := by omega
        exact_mod_cast this
    dsimp only [S]
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.norm) (t := Finset.Icc 2 m)]
    · refine Finset.sum_congr rfl ?_
      intro k hk
      rw [hsub_filter k hk]
      dsimp only [c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hvk : P.norm v = k := (Finset.mem_filter.mp hv).2
      rw [hvk]
    · intro v hv
      rw [Finset.mem_Icc]
      refine ⟨P.hnorm_ge_two v, ?_⟩
      have hv' : (P.norm v : ℝ) ≤ (m : ℝ) := (P.hprimes_mem (m : ℝ) v).mp hv
      exact_mod_cast hv'
  let w : ℕ → ℂ := fun k => (((Real.log (k : ℝ))⁻¹ : ℝ) : ℂ)
  have hc_eq : ∀ k ∈ Finset.Icc 2 N, c k = w k * (S k - S (k - 1)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : k ≤ N := hk.2
    have hkm1_le : k - 1 ≤ N := by omega
    rw [hS_fib k hk_le, hS_fib (k - 1) hkm1_le]
    have hIcc_step : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Icc 2 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_step, Finset.sum_insert hnot, add_sub_cancel_right]
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog_ne : (Real.log (k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    dsimp only [w]
    rw [← mul_assoc]
    have hmul1 : (((Real.log (k : ℝ))⁻¹ : ℝ) : ℂ) * (Real.log (k : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlog_pos.ne', Complex.ofReal_one]
    rw [hmul1, one_mul]
  rw [hsum_b, Finset.sum_congr rfl hc_eq, abel_summation_Icc S w hS1 N hN_ge2]
  -- Bound boundary term ‖w N * S N‖ ≤ 2 * C * √x * log(2x)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hbd1 : ‖w N * S N‖ ≤ 2 * C * Real.sqrt x * Real.log (2 * x) := by
    rw [norm_mul]
    have hwn : ‖w N‖ = (Real.log (N : ℝ))⁻¹ := by
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlogN_pos.le)]
    rw [hwn]
    have h1 := hS_bd N hN_ge2
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := log_two_mul_le_two_log hN_real
    have hlog2N_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) := by
      linarith [one_le_log_two_mul hN_real]
    have hsq_le : Real.sqrt (N : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hN_le_x
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    calc (Real.log (N : ℝ))⁻¹ * ‖S N‖
        ≤ (Real.log (N : ℝ))⁻¹ * (C * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlogN_pos.le)
      _ = C * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) *
            (Real.log (2 * (N : ℝ)) / Real.log (N : ℝ)) := by
          field_simp [hlogN_pos.ne']
      _ ≤ C * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) * 2 := by
          have hdiv : Real.log (2 * (N : ℝ)) / Real.log (N : ℝ) ≤ 2 :=
            (div_le_iff₀ hlogN_pos).mpr hlog2N
          have hnonneg : 0 ≤ C * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) := by
            positivity
          exact mul_le_mul_of_nonneg_left hdiv hnonneg
      _ = 2 * C * Real.sqrt (N : ℝ) * Real.log (2 * (N : ℝ)) := by ring
      _ ≤ 2 * C * Real.sqrt x * Real.log (2 * x) := by gcongr
  -- Bound each summand in the Abel sum
  have hterm : ∀ k ∈ Finset.Ico 2 N,
      ‖(w k - w (k + 1)) * S k‖ ≤
        8 * C * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_ge2 : 2 ≤ k := hk.1
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by
      push_cast; linarith)
    have hlog_le_next : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log hk_pos
      push_cast; linarith
    have hdiff_nonneg : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ := by
      have := inv_anti₀ hlogk_pos hlog_le_next
      linarith
    have hw_diff : ‖w k - w (k + 1)‖ = (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ := by
      dsimp only [w]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
    have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hinv_diff_le :
        (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
      have heq : (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
            (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hlogk_pos.ne', hlogk1_pos.ne']
      rw [heq]
      have hdenom : (Real.log (k : ℝ)) ^ 2 ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hlog_le_next hlogk_pos.le
      calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
              (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
          ≤ (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hlog_step (mul_nonneg hlogk_pos.le hlogk1_pos.le)
        _ ≤ (1 / (k : ℝ)) / (Real.log (k : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogk_pos) hdenom
        _ = 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
            field_simp [hk_pos.ne', hlogk_pos.ne']
    have hlog2k : (Real.log (2 * (k : ℝ))) ^ 2 ≤ 4 * (Real.log (k : ℝ)) ^ 2 := by
      have h1 := log_two_mul_le_two_log hk_real
      have h2 : 0 ≤ Real.log (2 * (k : ℝ)) := by linarith [one_le_log_two_mul hk_real]
      nlinarith
    have hSk : ‖S k‖ ≤ 4 * C * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      have h1 := hS_bd k hk_ge2
      have hnonneg : 0 ≤ C * Real.sqrt (k : ℝ) := by positivity
      calc ‖S k‖ ≤ C * Real.sqrt (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ 2 := h1
        _ ≤ C * Real.sqrt (k : ℝ) * (4 * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog2k hnonneg
        _ = 4 * C * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by ring
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    rw [norm_mul, hw_diff]
    calc ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) * ‖S k‖
        ≤ (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) *
            (4 * C * Real.sqrt (k : ℝ) * (Real.log (k : ℝ)) ^ 2) :=
          mul_le_mul hinv_diff_le hSk (norm_nonneg _) (by positivity)
      _ = 4 * C * (1 / Real.sqrt (k : ℝ)) := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          field_simp [hk_pos.ne', hlogk_pos.ne', hsk_pos.ne']
          nlinarith [hsq]
      _ ≤ 4 * C * (2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_sqrt_le_two_sqrt_diff hk_ge2) (by positivity)
      _ = 8 * C * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by ring
  -- Combine boundary term and telescoped sum
  have hbd2 : ‖∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * S k‖ ≤
      8 * C * Real.sqrt x * Real.log (2 * x) := by
    have hlogx : 1 ≤ Real.log (2 * x) := one_le_log_two_mul hx
    calc ‖∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * S k‖
        ≤ ∑ k ∈ Finset.Ico 2 N, ‖(w k - w (k + 1)) * S k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 N, 8 * C * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 8 * C * ∑ k ∈ Finset.Ico 2 N, (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 8 * C * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left (sqrt_diff_telescope N hN_ge2) (by positivity)
      _ ≤ 8 * C * Real.sqrt x :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN_le_x) (by positivity)
      _ ≤ 8 * C * Real.sqrt x * Real.log (2 * x) := by
          have hnonneg : 0 ≤ 8 * C * Real.sqrt x := by positivity
          nlinarith
  calc ‖w N * S N + ∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * S k‖
      ≤ ‖w N * S N‖ + ‖∑ k ∈ Finset.Ico 2 N, (w k - w (k + 1)) * S k‖ := norm_add_le _ _
    _ ≤ 2 * C * Real.sqrt x * Real.log (2 * x) + 8 * C * Real.sqrt x * Real.log (2 * x) :=
        add_le_add hbd1 hbd2
    _ = 10 * C * Real.sqrt x * Real.log (2 * x) := by ring

/-- **Section 6 (Lemma 6.1 core — ball-volume domination contradiction on `SO(3)`):**
The domination inequality `ν(f) ≤ M μ(f)` is incompatible with `O(r³)` ambient ball volume in
`SO(3)` and `Ω(r)` subgroup ball volume in a proper closed subgroup of dimension `≤ 1`. -/
theorem ball_volume_domination_contradiction (B : BallDominationData) : False := by
  set r : ℝ := min (B.r₀ / 2) (min 1 (B.c / (16 * B.M * B.C)))
  have hMC : 0 < 16 * B.M * B.C := by
    have hM := B.hM_pos
    have hC := B.hC_pos
    positivity
  have hr_pos : 0 < r := by
    have h1 : 0 < B.r₀ / 2 := half_pos B.hr₀_pos
    have h2 : 0 < B.c / (16 * B.M * B.C) := div_pos B.hc_pos hMC
    exact lt_min h1 (lt_min one_pos h2)
  have hr_lt : r < B.r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self B.hr₀_pos)
  have hr_le_one : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_ratio : r ≤ B.c / (16 * B.M * B.C) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hchain : B.c * r ≤ (8 * B.M * B.C * r ^ 2) * r := by
    have h0 : B.c * r ≤ B.M * (B.C * (2 * r) ^ 3) :=
      calc B.c * r ≤ B.nuBall r := B.hnu_lower r hr_pos hr_lt
        _ ≤ B.nuBump r := B.hnu_mono r hr_pos hr_lt
        _ ≤ B.M * B.muBump r := B.hdom r hr_pos hr_lt
        _ ≤ B.M * B.muBall (2 * r) :=
            mul_le_mul_of_nonneg_left (B.hmu_mono r hr_pos hr_lt) B.hM_pos.le
        _ ≤ B.M * (B.C * (2 * r) ^ 3) :=
            mul_le_mul_of_nonneg_left (B.hmu_upper r hr_pos hr_lt) B.hM_pos.le
    linarith [h0]
  have h1 : B.c ≤ 8 * B.M * B.C * r ^ 2 := le_of_mul_le_mul_right hchain hr_pos
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have h3 : r * (16 * B.M * B.C) ≤ B.c := (le_div_iff₀ hMC).mp hr_le_ratio
  have hMCl : 0 ≤ 8 * B.M * B.C := by
    have hM := B.hM_pos
    have hC := B.hC_pos
    positivity
  have h2 : 8 * B.M * B.C * r ^ 2 ≤ B.c / 2 := by nlinarith
  linarith [B.hc_pos]

/-- **Section 6 (Theorem 1.2 core — holomorphic nonvanishing exponential on `Re s > 1/2`):**
If holomorphic partial sums `F_N` on `Re s > 1/2` converge locally uniformly to `F` on
`Re s > 1/2`, then `s ↦ exp(F s)` is holomorphic and everywhere nonvanishing on `Re s > 1/2`. -/
theorem holomorphic_nonvanishing_exp_of_locally_uniform
    (Fseq : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    (hholo : ∀ N, DifferentiableOn ℂ (Fseq N) halfPlaneHalf)
    (htend : TendstoLocallyUniformlyOn Fseq F Filter.atTop halfPlaneHalf) :
    DifferentiableOn ℂ (fun s => Complex.exp (F s)) halfPlaneHalf ∧
    ∀ s ∈ halfPlaneHalf, Complex.exp (F s) ≠ 0 := by
  have hF : DifferentiableOn ℂ F halfPlaneHalf :=
    htend.differentiableOn (Filter.Eventually.of_forall hholo) isOpen_halfPlaneHalf
  refine ⟨fun s hs => (Complex.differentiable_exp (F s)).comp_differentiableWithinAt s (hF s hs),
    fun s _ => Complex.exp_ne_zero (F s)⟩

/-- **Section 7 (Theorem 1.1 core — analytic pole order from holomorphic unit × simple-pole `ζ^e`):**
If `L(s + j) / ζ(s)^e` extends to a holomorphic nonvanishing function on `Re s > 1/2` and `ζ`
has a simple pole at `s = 1`, then `L` has analytic pole order `e` at `s = j + 1` (with `e = 0`
meaning holomorphic and nonvanishing at `s = j + 1`). -/
theorem pole_order_of_holomorphic_unit_mul_zeta_pow
    (P : PrimeData) (L : ℂ → ℂ) (j e : ℕ)
    (hext : HasHolomorphicNonvanishingExtensionHalf
      (fun s => L (s + (j : ℂ)) / (P.zeta s) ^ e)) :
    HasPoleOrderAt L ((j : ℂ) + 1) e := by
  rcases hext with ⟨G, hG_diff, hG_ne, hG_eq⟩
  rcases P.hzeta_simple_pole with ⟨U₀, hU₀_open, h1_mem, H₀, hH₀_diff, hH₀_ne, hH₀_eq⟩
  let shift : ℂ → ℂ := fun s => s - (j : ℂ)
  have hshift_cont : Continuous shift := continuous_id.sub continuous_const
  have hshift_diff : Differentiable ℂ shift := differentiable_id.sub (differentiable_const _)
  refine ⟨shift ⁻¹' (U₀ ∩ halfPlaneHalf),
    (hU₀_open.inter isOpen_halfPlaneHalf).preimage hshift_cont, ?_,
    fun s => G (shift s) * (H₀ (shift s)) ^ e, ?_, ?_, ?_⟩
  · show shift ((j : ℂ) + 1) ∈ U₀ ∩ halfPlaneHalf
    have h1 : shift ((j : ℂ) + 1) = 1 := by simp [shift]
    rw [h1]
    exact ⟨h1_mem, by simp [halfPlaneHalf]; norm_num⟩
  · have h1 : DifferentiableOn ℂ (fun s => G (shift s)) (shift ⁻¹' (U₀ ∩ halfPlaneHalf)) :=
      hG_diff.comp hshift_diff.differentiableOn (fun s hs => hs.2)
    have h2 : DifferentiableOn ℂ (fun s => H₀ (shift s)) (shift ⁻¹' (U₀ ∩ halfPlaneHalf)) :=
      hH₀_diff.comp hshift_diff.differentiableOn (fun s hs => hs.1)
    exact h1.mul (h2.pow e)
  · dsimp only
    have h1 : shift ((j : ℂ) + 1) = 1 := by simp [shift]
    rw [h1]
    have h1_half : (1 : ℂ) ∈ halfPlaneHalf := by simp [halfPlaneHalf]; norm_num
    exact mul_ne_zero (hG_ne 1 h1_half) (pow_ne_zero e hH₀_ne)
  · intro s hs hre
    have hw_U0 : shift s ∈ U₀ := hs.1
    have hw_re : (1 : ℂ).re < (shift s).re := by
      have hre' : ((j : ℂ) + 1).re < s.re := hre
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre'
      simp only [shift, Complex.sub_re, Complex.natCast_re, Complex.one_re]
      linarith
    have hw_one : shift s ∈ halfPlaneOne := by
      simpa [halfPlaneOne, Complex.one_re] using hw_re
    have hG_w : G (shift s) = L (shift s + (j : ℂ)) / (P.zeta (shift s)) ^ e := hG_eq _ hw_one
    have hH0_w : H₀ (shift s) = (shift s - 1) ^ 1 * P.zeta (shift s) := hH₀_eq _ hw_U0 hw_re
    have hzeta_ne : P.zeta (shift s) ≠ 0 := P.hzeta_ne_zero _ hw_one
    have hadd : shift s + (j : ℂ) = s := by simp [shift]
    have hsub : shift s - 1 = s - ((j : ℂ) + 1) := by simp [shift]; ring
    dsimp only
    rw [hG_w, hH0_w, hadd, pow_one, mul_pow, hsub]
    have hpow_ne : (P.zeta (shift s)) ^ e ≠ 0 := pow_ne_zero e hzeta_ne
    field_simp [hpow_ne]

/-- **Section 7 (Theorem 1.3 core — conditional Haar convergence on nonempty conjugacy unions):**
From quantitative `O(√x log(2x))` prime estimates for both `1_B ψ` and `1_B` together with
`√x log(2x) / π_D^S(x) → 0`, the conditional average `sumPsiB(x) / sumOneB(x)` converges to
`haarPsiB / haarOneB`. -/
theorem conditional_haar_limit (H : ConditionalHaarInput) :
    Filter.Tendsto (fun x : ℝ => H.sumPsiB x / (H.sumOneB x : ℂ))
      Filter.atTop (nhds (H.haarPsiB / (H.haarOneB : ℂ))) := by
  rcases H.hpi_pos with ⟨X₀, hX₀_ge, hpi_pos⟩
  rcases H.herr_psi with ⟨C₁, hC₁_pos, hpsi_bd⟩
  rcases H.herr_one with ⟨C₂, hC₂_pos, hone_bd⟩
  have hlim_aux : ∀ (f : ℝ → ℂ) (L : ℂ) (C : ℝ), 0 < C →
      (∀ x, 2 ≤ x → ‖f x - (H.piX x : ℂ) * L‖ ≤ C * Real.sqrt x * Real.log (2 * x)) →
      Filter.Tendsto (fun x : ℝ => f x / (H.piX x : ℂ)) Filter.atTop (nhds L) := by
    intro f L C hC hbd
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC_lim : Filter.Tendsto (fun x : ℝ => C * (Real.sqrt x * Real.log (2 * x) / H.piX x))
        Filter.atTop (nhds (C * 0)) := H.herr_ratio.const_mul C
    rw [mul_zero] at hC_lim
    have hev1 : ∀ᶠ x in Filter.atTop,
        |C * (Real.sqrt x * Real.log (2 * x) / H.piX x)| < ε := by
      have := (Metric.tendsto_nhds.mp hC_lim) ε hε
      filter_upwards [this] with x hx
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hev2 : ∀ᶠ x in Filter.atTop, X₀ ≤ x := Filter.eventually_ge_atTop X₀
    filter_upwards [hev1, hev2] with x hx1 hx2
    have hx_ge2 : 2 ≤ x := le_trans hX₀_ge hx2
    have hpi_gt : 0 < H.piX x := hpi_pos x hx2
    have hpi_ne : (H.piX x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_gt.ne'
    rw [dist_eq_norm]
    have hdiff : f x / (H.piX x : ℂ) - L = (f x - (H.piX x : ℂ) * L) / (H.piX x : ℂ) := by
      field_simp [hpi_ne]
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi_gt.le]
    calc ‖f x - (H.piX x : ℂ) * L‖ / H.piX x
        ≤ (C * Real.sqrt x * Real.log (2 * x)) / H.piX x :=
          div_le_div_of_nonneg_right (hbd x hx_ge2) hpi_gt.le
      _ = C * (Real.sqrt x * Real.log (2 * x) / H.piX x) := by ring
      _ ≤ |C * (Real.sqrt x * Real.log (2 * x) / H.piX x)| := le_abs_self _
      _ < ε := hx1
  have hN : Filter.Tendsto (fun x : ℝ => H.sumPsiB x / (H.piX x : ℂ))
      Filter.atTop (nhds H.haarPsiB) :=
    hlim_aux H.sumPsiB H.haarPsiB C₁ hC₁_pos hpsi_bd
  have hD : Filter.Tendsto (fun x : ℝ => (H.sumOneB x : ℂ) / (H.piX x : ℂ))
      Filter.atTop (nhds (H.haarOneB : ℂ)) :=
    hlim_aux (fun x => (H.sumOneB x : ℂ)) (H.haarOneB : ℂ) C₂ hC₂_pos hone_bd
  have hhaar_ne : (H.haarOneB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.hhaarOneB_pos.ne'
  have hdiv : Filter.Tendsto
      (fun x : ℝ => (H.sumPsiB x / (H.piX x : ℂ)) / ((H.sumOneB x : ℂ) / (H.piX x : ℂ)))
      Filter.atTop (nhds (H.haarPsiB / (H.haarOneB : ℂ))) :=
    hN.div hD hhaar_ne
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hpi_ne : (H.piX x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpi_pos x hx).ne'
  exact div_div_div_cancel_right₀ hpi_ne _ _

/-- **Section 3 (Decomposition of `weightedPowerSumOf` into `j = 1` + `j ≥ 2`):**
For every `x ≥ 2`, `weightedPowerSumOf P b x` splits cleanly as the `j = 1` prime sum plus
`higherPowerTailOf P b x`. -/
theorem weighted_power_sum_decomp (P : PrimeData) (b : P.Prime → ℕ → ℂ) (x : ℝ) (hx : 2 ≤ x) :
    weightedPowerSumOf P b x =
      (∑ v ∈ P.primesUpTo x, (Real.log (P.norm v : ℝ) : ℂ) * b v 1) +
      higherPowerTailOf P b x := by
  unfold weightedPowerSumOf higherPowerTailOf
  have hfloor : 2 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hlog_ge1 : 1 ≤ Nat.log 2 (Nat.floor x) :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hfloor)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have hv_le : (P.norm v : ℝ) ≤ x := (P.hprimes_mem x v).mp hv
  have hset :
      (Finset.Icc 1 (Nat.log 2 (Nat.floor x))).filter (fun j => ((P.norm v : ℝ) ^ j) ≤ x) =
        insert 1
          ((Finset.Icc 2 (Nat.log 2 (Nat.floor x))).filter (fun j => ((P.norm v : ℝ) ^ j) ≤ x)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hpow⟩
      by_cases h1 : j = 1
      · exact Or.inl h1
      · exact Or.inr ⟨⟨by omega, hj2⟩, hpow⟩
    · rintro (rfl | ⟨⟨hj2, hjhi⟩, hpow⟩)
      · exact ⟨⟨le_rfl, hlog_ge1⟩, by simpa using hv_le⟩
      · exact ⟨⟨by omega, hjhi⟩, hpow⟩
  have hnotmem :
      1 ∉ (Finset.Icc 2 (Nat.log 2 (Nat.floor x))).filter (fun j => ((P.norm v : ℝ) ^ j) ≤ x) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert hnotmem]

/-- **Section 6 (Holomorphy of finite Dirichlet-logarithm partial sums on `Re s > 1/2`):**
For every `N : ℕ`, `eulerLogPartialOf P b N` is holomorphic on `Re s > 1/2`. -/
theorem euler_log_partial_holomorphic (P : PrimeData) (b : P.Prime → ℕ → ℂ) (N : ℕ) :
    DifferentiableOn ℂ (eulerLogPartialOf P b N) halfPlaneHalf := by
  have hdiff : Differentiable ℂ (eulerLogPartialOf P b N) := by
    unfold eulerLogPartialOf
    refine Differentiable.fun_sum fun v _ => ?_
    refine Differentiable.fun_sum fun j _ => ?_
    have hq_ne : (P.norm v : ℂ) ≠ 0 := by
      have hpos : 0 < P.norm v := lt_of_lt_of_le (by norm_num) (P.hnorm_ge_two v)
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have hcpow : Differentiable ℂ (fun s : ℂ => (P.norm v : ℂ) ^ (-(j : ℂ) * s)) := by
      have heq : (fun s : ℂ => (P.norm v : ℂ) ^ (-(j : ℂ) * s)) =
          fun s : ℂ => Complex.exp (Complex.log (P.norm v : ℂ) * (-(j : ℂ) * s)) := by
        funext s
        exact Complex.cpow_def_of_ne_zero hq_ne _
      rw [heq]
      exact Complex.differentiable_exp.comp
        ((differentiable_const _).mul ((differentiable_const _).mul differentiable_id))
    exact ((differentiable_const _).mul hcpow).div_const _
  exact hdiff.differentiableOn

end MixedSatoTate.Proofs
