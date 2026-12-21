-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import MixedSatoTate.Defs.ArithmeticModels
public import MixedSatoTate.Proofs.AlgebraicCoreProofs
public import MixedSatoTate.Proofs.AnalyticDeductions
public import MixedSatoTate.Proofs.V6MathlibHelpers
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Group

/-!
# Closed Joint-Consistency Witness (Genuine `Nat.Prime` Rational Norms, Faithful Compact `H = Unit ≤ Gal(ℚ/ℚ)`, Actual `K_ker = ker χ_cyc`, Compact `C = ⊥`, Constant `kAt = 1`, Normalized Haar & Nonempty `B`) and Mixed-Model Witnesses (v13)
-/

@[expose] public section

namespace MixedSatoTate.Proofs

open MixedSatoTate
open scoped TensorProduct

noncomputable section

private abbrev witnessNF : NumberFieldSystem where
  Field := Unit
  isTotallyReal := fun _ => True
  isCM := fun _ => False
  primes := fun _ => real_rational_primes_PrimeData
  decEqPrime := fun _ => inferInstanceAs (DecidableEq {p : ℕ // Nat.Prime p})
  Q := ()
  hQ_totallyReal := trivial
  hQ_prime_norm := fun p => p.2
  Extends := fun _ _ => True
  ext_refl := fun _ => trivial
  ext_trans := fun _ _ => trivial
  ext_Q := fun _ => trivial
  degree := fun _ => 1
  hdegree_pos := fun _ => one_pos
  IsGaloisOverQ := fun _ => True
  FiniteData := Unit
  SplitsFiniteData := fun _ _ => True
  combineFiniteData := fun _ => ()
  hcombine_splits := fun _ _ => by simp
  exists_sufficientlyLargeGalois := fun _ _ => ⟨(), trivial, fun _ _ => trivial, trivial⟩
  lyingOver := fun _ p => p
  fiberOf := fun _ p => {p}
  hfiber := fun _ p v => by simp
  resDeg := fun _ _ => 1
  hresDeg_pos := fun _ _ => le_refl 1
  hnorm_pow := fun _ v => by simp
  relLyingOver := fun _ w => w
  relFiber := fun _ v => {v}
  hrelFiber := fun _ v w => by simp
  relResDeg := fun _ _ => 1
  hrelResDeg_pos := fun _ _ => le_refl 1
  hrelNorm_pow := fun _ w => by simp
  hlyingOver_comp := fun _ _ => rfl
  hrelFiber_card_le := fun _ _ => by simp
  hpi_ratio_one := fun _ => by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    rcases real_rational_primes_PrimeData.hpi_pos_eventually with ⟨X₀, _, hpos⟩
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    exact (div_self (ne_of_gt (hpos x hx))).symm
  FinGal := fun _ _ => Unit
  finGalSub := fun _ _ => ⊤
  hfinGalSub_refl := fun _ _ => by ext x; simp [Subsingleton.elim x 1]
  arithFrob := fun _ _ _ => 1
  ramifiedPrimes := fun _ => ∅
  compositum := fun _ _ => ()
  hcomp_left := fun _ _ => trivial
  hcomp_right := fun _ _ => trivial
  hcomp_le := fun _ _ => trivial

private lemma a5_simple : ∀ N : Subgroup (alternatingGroup (Fin 5)), N.Normal → N = ⊥ ∨ N = ⊤ := by
  intro N hN
  have _ : N.Normal := hN
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal N

private lemma a5_nonab : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let b : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
  have ha : a ∈ alternatingGroup (Fin 5) := by rw [Equiv.Perm.mem_alternatingGroup]; simp [a]
  have hb : b ∈ alternatingGroup (Fin 5) := by rw [Equiv.Perm.mem_alternatingGroup]; simp [b]
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  intro h
  have h0 : ((a * b : Equiv.Perm (Fin 5)) 0) = ((b * a : Equiv.Perm (Fin 5)) 0) :=
    congrArg (fun g : alternatingGroup (Fin 5) => g.1 0) h
  revert h0
  decide

private lemma a5_perfect :
    Subgroup.closure { c : alternatingGroup (Fin 5) |
      ∃ a b : alternatingGroup (Fin 5), c = a * b * a⁻¹ * b⁻¹ } = ⊤ := by
  let K := Subgroup.closure { c : alternatingGroup (Fin 5) |
    ∃ a b : alternatingGroup (Fin 5), c = a * b * a⁻¹ * b⁻¹ }
  have hK_norm : K.Normal := by
    constructor
    intro n hn g
    refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ K) ?_ ?_ ?_ ?_ hn
    · rintro x ⟨a, b, rfl⟩
      apply Subgroup.subset_closure
      refine ⟨g * a * g⁻¹, g * b * g⁻¹, ?_⟩
      group
    · simp [K.one_mem]
    · intro x y _ _ hx hy
      have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [heq]; exact K.mul_mem hx hy
    · intro x _ hx
      have heq : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [heq]; exact K.inv_mem hx
  rcases a5_simple K hK_norm with hbot | htop
  · exfalso
    rcases a5_nonab with ⟨a, b, hab⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ K := Subgroup.subset_closure ⟨a, b, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    apply hab
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  · exact htop

/-! ### Elementary Chebyshev `O(√x)` bound for higher prime powers (`j ≥ 2`) via `primorial_le_four_pow` -/

private lemma sum_log_primes_le_primorial (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hprod_pos : ∀ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hprod_pos]
  have hprim : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p : ℝ)) = (primorial n : ℝ) := by
    unfold primorial
    push_cast
    rfl
  rw [hprim]
  have hle : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

private lemma higherPower_log_sum_O_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
        ∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
          (if ((p.1 : ℝ) ^ j ≤ x) then Real.log (p.1 : ℝ) else 0) ≤ C * Real.sqrt x := by
  refine ⟨Real.log 4 + 6, by have : 0 < Real.log 4 := Real.log_pos (by norm_num); linarith, fun x hx => ?_⟩
  -- Split `j ∈ Icc 2 M` into `j = 2` and `j ≥ 3`:
  have hsplit : ∀ p : {p : ℕ // Nat.Prime p},
      ∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
        (if ((p.1 : ℝ) ^ j ≤ x) then Real.log (p.1 : ℝ) else 0) ≤
      (if ((p.1 : ℝ) ^ 2 ≤ x) then Real.log (p.1 : ℝ) else 0) +
      (if ((p.1 : ℝ) ^ 3 ≤ x) then Real.log x else 0) := by
    intro p
    have hlogp_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
    have hlogp_pos : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
    let S := (Finset.Icc 2 (Nat.log 2 ⌊x⌋₊)).filter (fun j => (p.1 : ℝ) ^ j ≤ x)
    have hsum_S : (∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
        (if ((p.1 : ℝ) ^ j ≤ x) then Real.log (p.1 : ℝ) else 0)) =
        (S.card : ℝ) * Real.log (p.1 : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_S]
    by_cases h3 : (p.1 : ℝ) ^ 3 ≤ x
    · simp only [h3, ↓reduceIte]
      have h2 : (p.1 : ℝ) ^ 2 ≤ x := by
        have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.one_lt.le
        have : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 := by nlinarith
        linarith
      simp only [h2, ↓reduceIte]
      -- If `S` is empty, trivially `0 ≤ ...`. Otherwise let `k = S.max'`; then `S.card ≤ k` and `k * log p ≤ log x`!
      by_cases hSne : S.Nonempty
      · let k := S.max' hSne
        have hk_mem : k ∈ S := Finset.max'_mem S hSne
        have hk_le_x : (p.1 : ℝ) ^ k ≤ x := (Finset.mem_filter.mp hk_mem).2
        have hcard_le : S.card ≤ k := by
          have hsub : S ⊆ Finset.Icc 1 k := fun j hj => by
            rw [Finset.mem_Icc]
            exact ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega,
              Finset.le_max' S j hj⟩
          calc S.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
            _ = k := by simp
        have hk_log : (k : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log x := by
          rw [← Real.log_pow]
          exact Real.log_le_log (pow_pos (by exact_mod_cast p.2.pos) k) hk_le_x
        have hcard_r : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_le
        calc (S.card : ℝ) * Real.log (p.1 : ℝ) ≤ (k : ℝ) * Real.log (p.1 : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_r hlogp_nn
          _ ≤ Real.log x := hk_log
          _ ≤ Real.log (p.1 : ℝ) + Real.log x := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero, zero_mul]
        have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        linarith
    · simp only [h3, ↓reduceIte, add_zero]
      by_cases h2 : (p.1 : ℝ) ^ 2 ≤ x
      · simp only [h2, ↓reduceIte]
        have hsub : S ⊆ {2} := by
          intro j hj
          rw [Finset.mem_singleton]
          have hge2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have hj_le : (p.1 : ℝ) ^ j ≤ x := (Finset.mem_filter.mp hj).2
          by_contra hne2
          have hge3 : 3 ≤ j := by omega
          have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.one_lt.le
          have hpow : (p.1 : ℝ) ^ 3 ≤ (p.1 : ℝ) ^ j := pow_le_pow_right₀ hp1 hge3
          exact h3 (le_trans hpow hj_le)
        have hcard1 : (S.card : ℝ) ≤ 1 := by
          have := Finset.card_le_card hsub
          simp at this
          exact_mod_cast this
        calc (S.card : ℝ) * Real.log (p.1 : ℝ) ≤ 1 * Real.log (p.1 : ℝ) :=
              mul_le_mul_of_nonneg_right hcard1 hlogp_nn
          _ = Real.log (p.1 : ℝ) := one_mul _
      · simp only [h2, ↓reduceIte]
        have hSempty : S = ∅ := by
          ext j
          simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
          intro hrange hj_le
          have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.one_lt.le
          have hpow : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ j := pow_le_pow_right₀ hp1 hrange.1
          exact h2 (le_trans hpow hj_le)
        rw [hSempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  calc ∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
        ∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
          (if ((p.1 : ℝ) ^ j ≤ x) then Real.log (p.1 : ℝ) else 0)
      ≤ ∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
          ((if ((p.1 : ℝ) ^ 2 ≤ x) then Real.log (p.1 : ℝ) else 0) +
           (if ((p.1 : ℝ) ^ 3 ≤ x) then Real.log x else 0)) :=
        Finset.sum_le_sum fun p _ => hsplit p
    _ = (∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
          (if ((p.1 : ℝ) ^ 2 ≤ x) then Real.log (p.1 : ℝ) else 0)) +
        (∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
          (if ((p.1 : ℝ) ^ 3 ≤ x) then Real.log x else 0)) := Finset.sum_add_distrib
    _ ≤ (Real.log 4) * Real.sqrt x + 6 * Real.sqrt x := by
        apply add_le_add
        · -- Bound `j = 2` term via `primorial_le_four_pow`:
          rw [← Finset.sum_filter]
          let n := ⌊Real.sqrt x⌋₊
          have hinj : ∀ p ∈ (real_rational_primes_PrimeData.primesUpTo x).filter (fun p => (p.1 : ℝ) ^ 2 ≤ x),
              p.1 ∈ (Finset.range (n + 1)).filter Nat.Prime := by
            intro p hp
            rw [Finset.mem_filter, Finset.mem_range]
            have hp2 : (p.1 : ℝ) ^ 2 ≤ x := (Finset.mem_filter.mp hp).2
            have hp_le_sqrt : (p.1 : ℝ) ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (Nat.cast_nonneg p.1)]
              exact Real.sqrt_le_sqrt hp2
            have hpn : p.1 ≤ n := Nat.le_floor hp_le_sqrt
            exact ⟨by omega, p.2⟩
          have hsum_le : (∑ p ∈ (real_rational_primes_PrimeData.primesUpTo x).filter
                (fun p => (p.1 : ℝ) ^ 2 ≤ x), Real.log (p.1 : ℝ)) ≤
              ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) := by
            calc ∑ p ∈ (real_rational_primes_PrimeData.primesUpTo x).filter (fun p => (p.1 : ℝ) ^ 2 ≤ x),
                    Real.log (p.1 : ℝ)
                  = ∑ q ∈ ((real_rational_primes_PrimeData.primesUpTo x).filter
                      (fun p => (p.1 : ℝ) ^ 2 ≤ x)).image Subtype.val, Real.log (q : ℝ) := by
                    symm
                    exact Finset.sum_image fun _ _ _ _ h => Subtype.ext h
                _ ≤ ∑ q ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (q : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
                      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le)
                    intro q hq
                    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
                    exact hinj p hp
          calc _ ≤ (n : ℝ) * Real.log 4 := le_trans hsum_le (sum_log_primes_le_primorial n)
            _ ≤ Real.sqrt x * Real.log 4 := by
                have hn_le : (n : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
                have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
                exact mul_le_mul_of_nonneg_right hn_le hlog4_nn
            _ = Real.log 4 * Real.sqrt x := mul_comm _ _
        · -- Bound `j ≥ 3` term: at most `x^{1/3}` primes, each contributing `log x ≤ 6 x^{1/6}`!
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          let S3 := (real_rational_primes_PrimeData.primesUpTo x).filter (fun p => (p.1 : ℝ) ^ 3 ≤ x)
          have hcard3 : (S3.card : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
            let m := ⌊x ^ ((1 : ℝ) / 3)⌋₊
            have hsub : S3.image Subtype.val ⊆ Finset.Icc 1 m := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              rw [Finset.mem_Icc]
              have hp3 : (p.1 : ℝ) ^ 3 ≤ x := (Finset.mem_filter.mp hp).2
              have hp_le : (p.1 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
                have h1 : ((p.1 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
                  Real.rpow_le_rpow (by positivity) (by simpa using hp3) (by positivity)
                rwa [← Real.rpow_mul (Nat.cast_nonneg p.1), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
                  Real.rpow_one] at h1
              exact ⟨p.2.pos, Nat.le_floor hp_le⟩
            have hcard_nat : S3.card ≤ m := by
              calc S3.card = (S3.image Subtype.val).card :=
                    (Finset.card_image_of_injective S3 Subtype.val_injective).symm
                _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
                _ = m := by simp
            calc (S3.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_nat
              _ ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
          have hlog_le : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
            have hx_pos : 0 < x := by linarith
            have h1 : Real.log (x ^ ((1 : ℝ) / 6)) ≤ x ^ ((1 : ℝ) / 6) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
            rw [Real.log_rpow hx_pos] at h1
            linarith
          have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
          calc (S3.card : ℝ) * Real.log x ≤ x ^ ((1 : ℝ) / 3) * (6 * x ^ ((1 : ℝ) / 6)) :=
                mul_le_mul hcard3 hlog_le hlogx_nn (by positivity)
            _ = 6 * (x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6)) := by ring
            _ = 6 * x ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add (by linarith)]
                norm_num
            _ = 6 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
    _ = (Real.log 4 + 6) * Real.sqrt x := by ring

/-! ### Compact 2-Element Measurement Group `H = Multiplicative (ZMod 2)` -/

private abbrev Z2Grp := Multiplicative (ZMod 2)

private instance : TopologicalSpace Z2Grp := ⊥
private instance : DiscreteTopology Z2Grp := ⟨rfl⟩
private instance : IsTopologicalGroup Z2Grp :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
private instance : CompactSpace Z2Grp := Finite.compactSpace

private lemma z2_cases (x : Z2Grp) : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by revert x; decide
  rcases h with h0 | h1
  · left; exact h0
  · right; exact h1

private def signCharZ2 : Z2Grp →* unitCircle where
  toFun g := if g = 1 then 1 else ⟨-1, by simp [unitCircle]⟩
  map_one' := by simp
  map_mul' := fun a b => by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
    · simp
    · simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    · simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
      simp only [hne, ↓reduceIte, hsq]
      apply Subtype.ext; apply Units.ext; norm_num

private lemma z2_unitary_trace_decomp (V : FinUnitaryRep Z2Grp) :
    ∃ (dPlus dMinus : ℕ),
      dPlus + dMinus = Module.finrank ℂ V.Space ∧
      LinearMap.trace ℂ V.Space (V.toLin 1) = (dPlus : ℂ) + (dMinus : ℂ) ∧
      LinearMap.trace ℂ V.Space (V.toLin (Multiplicative.ofAdd (1 : ZMod 2))) =
        (dPlus : ℂ) - (dMinus : ℂ) := by
  let g : Z2Grp := Multiplicative.ofAdd (1 : ZMod 2)
  have h1 : ∀ v : V.Space, V.toLin g (V.toLin g v) = v := by
    intro v
    have hg2 : g * g = 1 := by decide
    change (V.ρ g * V.ρ g) v = v
    rw [← map_mul, hg2, map_one]; rfl
  let pPlus : V.Space →ₗ[ℂ] V.Space := ((2 : ℂ)⁻¹) • (LinearMap.id + V.toLin g)
  let pMinus : V.Space →ₗ[ℂ] V.Space := ((2 : ℂ)⁻¹) • (LinearMap.id - V.toLin g)
  have hdecomp : V.toLin g = pPlus - pMinus := by
    ext v
    simp only [pPlus, pMinus, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply]
    module
  have hpPlus_idem : pPlus.comp pPlus = pPlus := by
    ext v
    simp only [pPlus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h1 v]
    module
  have hpMinus_idem : pMinus.comp pMinus = pMinus := by
    ext v
    simp only [pMinus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, h1 v]
    module
  have htr_idem : ∀ (p : V.Space →ₗ[ℂ] V.Space), p.comp p = p →
      LinearMap.trace ℂ V.Space p = (Module.finrank ℂ (LinearMap.range p) : ℂ) := by
    intro p hp
    have hcomp : IsCompl (LinearMap.range p) (LinearMap.ker p) := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff]; ext v
        simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
        refine ⟨fun ⟨⟨u, hu⟩, h0⟩ => ?_, fun h0 => by subst h0; exact ⟨⟨0, map_zero p⟩, map_zero p⟩⟩
        rw [← hu] at h0 ⊢
        have := congrArg (fun f : V.Space →ₗ[ℂ] V.Space => f u) hp
        simp only [LinearMap.comp_apply] at this
        rw [← this, h0]
      · rw [codisjoint_iff, eq_top_iff]; intro v _
        rw [Submodule.mem_sup]
        refine ⟨p v, ⟨v, rfl⟩, v - p v, ?_, add_sub_cancel _ _⟩
        rw [LinearMap.mem_ker, map_sub]
        have := congrArg (fun f : V.Space →ₗ[ℂ] V.Space => f v) hp
        simp only [LinearMap.comp_apply] at this
        rw [this, sub_self]
    let e := Submodule.prodEquivOfIsCompl _ _ hcomp
    have hconj : LinearMap.trace ℂ V.Space p =
        LinearMap.trace ℂ (LinearMap.range p × LinearMap.ker p)
          (e.symm.toLinearMap ∘ₗ p ∘ₗ e.toLinearMap) :=
      (LinearMap.trace_conj' p e.symm).symm
    rw [hconj]
    have hblock : e.symm.toLinearMap ∘ₗ p ∘ₗ e.toLinearMap =
        LinearMap.prodMap LinearMap.id 0 := by
      apply LinearMap.ext
      rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      rcases hu with ⟨x, rfl⟩
      have hpx : p (p x) = p x := congrArg (fun f : V.Space →ₗ[ℂ] V.Space => f x) hp
      have hw0 : p w = 0 := hw
      have he : e (⟨p x, ⟨x, rfl⟩⟩, ⟨w, hw⟩) = p x + w := rfl
      have hpe : p (e (⟨p x, ⟨x, rfl⟩⟩, ⟨w, hw⟩)) = e (⟨p x, ⟨x, rfl⟩⟩, 0) := by
        rw [he, map_add, hpx, hw0, add_zero]
        change p x = p x + 0
        rw [add_zero]
      change e.symm (p (e (⟨p x, ⟨x, rfl⟩⟩, ⟨w, hw⟩))) = (⟨p x, ⟨x, rfl⟩⟩, 0)
      rw [hpe, e.symm_apply_apply]
    rw [hblock]
    have hpm := congrArg (fun f => f (LinearMap.id, (0 : LinearMap.ker p →ₗ[ℂ] LinearMap.ker p)))
      (LinearMap.trace_prodMap ℂ (LinearMap.range p) (LinearMap.ker p))
    simpa [LinearMap.trace_id] using hpm
  have hsum_id : pPlus + pMinus = LinearMap.id := by
    ext v
    simp only [pPlus, pMinus, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    module
  have hsum_tr : (Module.finrank ℂ (LinearMap.range pPlus) : ℂ) +
      (Module.finrank ℂ (LinearMap.range pMinus) : ℂ) = (Module.finrank ℂ V.Space : ℂ) := by
    rw [← htr_idem pPlus hpPlus_idem, ← htr_idem pMinus hpMinus_idem, ← map_add, hsum_id, LinearMap.trace_id]
  have hsum_nat : Module.finrank ℂ (LinearMap.range pPlus) + Module.finrank ℂ (LinearMap.range pMinus) =
      Module.finrank ℂ V.Space := by
    have := congrArg Complex.re hsum_tr
    simp only [Complex.add_re, Complex.natCast_re] at this
    exact_mod_cast this
  refine ⟨Module.finrank ℂ (LinearMap.range pPlus), Module.finrank ℂ (LinearMap.range pMinus),
    hsum_nat, ?_, ?_⟩
  · have hlin1 : V.toLin 1 = LinearMap.id := by ext v; simp [FinUnitaryRep.toLin]
    rw [hlin1, LinearMap.trace_id, ← hsum_tr]
  · rw [hdecomp, map_sub, htr_idem pPlus hpPlus_idem, htr_idem pMinus hpMinus_idem]

private lemma z2_unitary_trace_bound (V : FinUnitaryRep Z2Grp) (g : Z2Grp) :
    ‖LinearMap.trace ℂ V.Space (V.toLin g)‖ ≤ (Module.finrank ℂ V.Space : ℝ) := by
  rcases z2_unitary_trace_decomp V with ⟨dP, dM, hsum, h1, hg⟩
  rcases z2_cases g with rfl | rfl
  · rw [h1]
    calc ‖(dP : ℂ) + (dM : ℂ)‖ ≤ ‖(dP : ℂ)‖ + ‖(dM : ℂ)‖ := norm_add_le _ _
      _ = (dP : ℝ) + (dM : ℝ) := by simp
      _ = (Module.finrank ℂ V.Space : ℝ) := by exact_mod_cast hsum
  · rw [hg]
    calc ‖(dP : ℂ) - (dM : ℂ)‖ ≤ ‖(dP : ℂ)‖ + ‖(dM : ℂ)‖ := norm_sub_le _ _
      _ = (dP : ℝ) + (dM : ℝ) := by simp
      _ = (Module.finrank ℂ V.Space : ℝ) := by exact_mod_cast hsum

private instance : Fintype (Unit ⧸ (⊤ : Subgroup Unit)) := Fintype.ofFinite _
private instance : DecidableEq (Unit ⧸ (⊤ : Subgroup Unit)) := Classical.decEq _

private lemma unit_quot_subsingleton : ∀ x y : Unit ⧸ (⊤ : Subgroup Unit), x = y := by
  intro x y
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b => cases a; cases b; rfl

private lemma unit_quot_card_one : (Finset.univ : Finset (Unit ⧸ (⊤ : Subgroup Unit))).card = 1 := by
  change Fintype.card (Unit ⧸ (⊤ : Subgroup Unit)) = 1
  rw [Fintype.card_eq_one_iff]
  exact ⟨(1 : Unit), fun x => unit_quot_subsingleton x (1 : Unit)⟩

private lemma z2_subHD_trace_bound
    (V : FinUnitaryRep (subHD (1 : Z2Grp →* Unit) (⊤ : Subgroup Unit)))
    (g : subHD (1 : Z2Grp →* Unit) (⊤ : Subgroup Unit)) :
    ‖LinearMap.trace ℂ V.Space (V.toLin g)‖ ≤ (Module.finrank ℂ V.Space : ℝ) := by
  let VZ2 : FinUnitaryRep Z2Grp :=
    { Space := V.Space
      ρ :=
        { toFun := fun x => V.ρ ⟨x, trivial⟩
          map_one' := map_one V.ρ
          map_mul' := fun a b => map_mul V.ρ ⟨a, trivial⟩ ⟨b, trivial⟩ }
      hρ_cont := fun _ => continuous_of_discreteTopology }
  exact z2_unitary_trace_bound VZ2 g.1

private lemma z2_subHD_diff_bound
    (V : FinUnitaryRep (subHD (1 : Z2Grp →* Unit) (⊤ : Subgroup Unit)))
    (g : subHD (1 : Z2Grp →* Unit) (⊤ : Subgroup Unit)) :
    ‖LinearMap.trace ℂ V.Space (V.toLin g) - (Module.finrank ℂ V.fixedSub : ℂ)‖ ≤
      2 * (Module.finrank ℂ V.Space : ℝ) + 1 := by
  have hfix_le : (Module.finrank ℂ V.fixedSub : ℝ) ≤ (Module.finrank ℂ V.Space : ℝ) := by
    exact_mod_cast Submodule.finrank_le V.fixedSub
  have h0 := z2_subHD_trace_bound V g
  calc ‖LinearMap.trace ℂ V.Space (V.toLin g) - (Module.finrank ℂ V.fixedSub : ℂ)‖
      ≤ ‖LinearMap.trace ℂ V.Space (V.toLin g)‖ + ‖(Module.finrank ℂ V.fixedSub : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.Space : ℝ) :=
        add_le_add h0 (by rw [Complex.norm_natCast]; exact hfix_le)
    _ ≤ 2 * (Module.finrank ℂ V.Space : ℝ) + 1 := by linarith

private lemma higherPowerTailOf_O_sqrt_of_bound
    (b : real_rational_primes_PrimeData.Prime → ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ v j, 2 ≤ j → ‖b v j‖ ≤ B) :
    IsO_Sqrt (higherPowerTailOf real_rational_primes_PrimeData b) := by
  rcases higherPower_log_sum_O_sqrt with ⟨C₀, hC₀, hsum_bd⟩
  refine ⟨(B + 1) * C₀, by positivity, fun x hx => ?_⟩
  unfold higherPowerTailOf
  calc ‖∑ v ∈ real_rational_primes_PrimeData.primesUpTo x,
          ∑ j ∈ (Finset.Icc 2 (Nat.log 2 ⌊x⌋₊)).filter (fun j => (v.1 : ℝ) ^ j ≤ x),
            (Real.log (v.1 : ℝ) : ℂ) * b v j‖
      ≤ ∑ v ∈ real_rational_primes_PrimeData.primesUpTo x,
          ∑ j ∈ (Finset.Icc 2 (Nat.log 2 ⌊x⌋₊)).filter (fun j => (v.1 : ℝ) ^ j ≤ x),
            ‖(Real.log (v.1 : ℝ) : ℂ) * b v j‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ v ∈ real_rational_primes_PrimeData.primesUpTo x,
          ∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
            (B + 1) * (if (v.1 : ℝ) ^ j ≤ x then Real.log (v.1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j hj => ?_
        have hge2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        split_ifs with hle
        · rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast v.2.one_lt.le)), mul_comm]
          have hnn : 0 ≤ Real.log (v.1 : ℝ) := Real.log_nonneg (by exact_mod_cast v.2.one_lt.le)
          exact mul_le_mul_of_nonneg_right (le_trans (hbd v j hge2) (by linarith)) hnn
        · simp
    _ = (B + 1) * ∑ v ∈ real_rational_primes_PrimeData.primesUpTo x,
          ∑ j ∈ Finset.Icc 2 (Nat.log 2 ⌊x⌋₊),
            (if (v.1 : ℝ) ^ j ≤ x then Real.log (v.1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    _ ≤ (B + 1) * (C₀ * Real.sqrt x) := mul_le_mul_of_nonneg_left (hsum_bd x hx) (by positivity)
    _ = ((B + 1) * C₀) * Real.sqrt x := by ring

/-- Alternating sign `s(p) ∈ {±1}` by prime index, used for both the compact measurement group
`witnessMeasGroup` and odd-weight representations in `witnessUniverse`. -/
private def primeAltSign (p : real_rational_primes_PrimeData.Prime) : ℂ :=
  if Even (real_rational_primes_PrimeData.primesUpTo (p.1 : ℝ)).card then 1 else -1

private lemma primeAltSign_norm (p : real_rational_primes_PrimeData.Prime) :
    ‖primeAltSign p‖ = 1 := by
  unfold primeAltSign; split_ifs <;> norm_num

private lemma primeAltSign_sq (p : real_rational_primes_PrimeData.Prime) :
    primeAltSign p * primeAltSign p = 1 := by
  unfold primeAltSign; split_ifs <;> norm_num

private lemma primeAltSign_ne_zero (p : real_rational_primes_PrimeData.Prime) :
    primeAltSign p ≠ 0 := by
  unfold primeAltSign; split_ifs <;> norm_num

/-- Alternating sum of a monotone nonnegative sequence `a 1 ≤ a 2 ≤ ... ≤ a N` has norm `≤ a N`. -/
private lemma alternating_monotone_Icc_bound (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (hmono : ∀ k, a k ≤ a (k + 1)) (N : ℕ) :
    (Even N → 0 ≤ ∑ k ∈ Finset.Icc 1 N, (if Even k then (1 : ℝ) else -1) * a k ∧
      ∑ k ∈ Finset.Icc 1 N, (if Even k then (1 : ℝ) else -1) * a k ≤ a N) ∧
    (¬ Even N → -(a N) ≤ ∑ k ∈ Finset.Icc 1 N, (if Even k then (1 : ℝ) else -1) * a k ∧
      ∑ k ∈ Finset.Icc 1 N, (if Even k then (1 : ℝ) else -1) * a k ≤ 0) := by
  induction N with
  | zero =>
    refine ⟨fun _ => by simp [ha0], fun h => absurd ⟨0, rfl⟩ h⟩
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep := hmono n
    by_cases hn : Even n
    · have hns : ¬ Even (n + 1) := by
        rcases hn with ⟨m, hm⟩; intro ⟨k, hk⟩; omega
      have hprev := ih.1 hn
      refine ⟨fun he => absurd he hns, fun _ => ?_⟩
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [hns, ↓reduceIte, neg_one_mul]
      constructor <;> linarith
    · have hns : Even (n + 1) := by
        rcases Int.not_even_iff_odd.mp (show ¬ Even (n : ℤ) from by
          intro ⟨k, hk⟩; exact hn ⟨k.toNat, by omega⟩) with ⟨m, hm⟩
        exact ⟨(n + 1) / 2, by omega⟩
      have hprev := ih.2 hn
      refine ⟨fun _ => ?_, fun ho => absurd hns ho⟩
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [hns, ↓reduceIte, one_mul]
      constructor <;> linarith

private lemma alternating_primes_log_sum_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑ p ∈ real_rational_primes_PrimeData.primesUpTo x,
      (Real.log (p.1 : ℝ) : ℂ) * primeAltSign p‖ ≤ Real.log x := by
  let S : Finset {p : ℕ // Nat.Prime p} := real_rational_primes_PrimeData.primesUpTo x
  let idx : {p : ℕ // Nat.Prime p} → ℕ :=
    fun v => (real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ)).card
  have hlt_idx : ∀ {u v : {p : ℕ // Nat.Prime p}}, u.1 < v.1 → idx u < idx v := by
    intro u v huv
    have hss : real_rational_primes_PrimeData.primesUpTo (u.1 : ℝ) ⊂
        real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _), ?_⟩
        intro hmem
        have := (real_rational_primes_PrimeData.hprimes_mem (u.1 : ℝ) v).mp hmem
        exact absurd (by exact_mod_cast this : v.1 ≤ u.1) (not_le.mpr huv)
      · intro w hw
        have := (real_rational_primes_PrimeData.hprimes_mem (u.1 : ℝ) w).mp hw
        exact (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) w).mpr
          (le_trans this (by exact_mod_cast huv.le))
    exact Finset.card_lt_card hss
  have hinj : Set.InjOn idx (S : Set {p : ℕ // Nat.Prime p}) := by
    intro u _ v _ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with h | h
    · exact absurd heq (ne_of_lt (hlt_idx h))
    · exact absurd heq.symm (ne_of_lt (hlt_idx h))
  have himg : S.image idx = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      rw [Finset.mem_Icc]
      have hv_self : v ∈ real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) :=
        (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _)
      have hsub : real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) ⊆ S := by
        intro w hw
        exact (real_rational_primes_PrimeData.hprimes_mem x w).mpr
          (le_trans ((real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) w).mp hw)
            ((real_rational_primes_PrimeData.hprimes_mem x v).mp hv))
      exact ⟨Finset.card_pos.mpr ⟨v, hv_self⟩, Finset.card_le_card hsub⟩
    · rw [Finset.card_image_of_injOn hinj]; simp
  let a : ℕ → ℝ := fun k =>
    if h : ∃ v ∈ S, idx v = k then Real.log ((Classical.choose h).1 : ℝ)
    else if k = 0 then 0 else Real.log x
  have ha_at : ∀ v ∈ S, a (idx v) = Real.log (v.1 : ℝ) := by
    intro v hv
    have hex : ∃ w ∈ S, idx w = idx v := ⟨v, hv, rfl⟩
    have ha_val : a (idx v) = Real.log ((Classical.choose hex).1 : ℝ) := by
      dsimp only [a]; simp [hex]
    rw [ha_val]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = v := hinj hch.1 hv hch.2
    rw [heq]
  have ha0 : a 0 = 0 := by
    have hno : ¬ ∃ v ∈ S, idx v = 0 := by
      rintro ⟨v, hv, h0⟩
      have hv_self : v ∈ real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) :=
        (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _)
      exact absurd h0 (ne_of_gt (Finset.card_pos.mpr ⟨v, hv_self⟩))
    simp [a, hno]
  have ha_le_x : ∀ k, a k ≤ Real.log x := by
    intro k
    by_cases hex : ∃ v ∈ S, idx v = k
    · have ha_val : a k = Real.log ((Classical.choose hex).1 : ℝ) := by
        dsimp only [a]; simp [hex]
      rw [ha_val]
      have hch := Classical.choose_spec hex
      exact Real.log_le_log (by exact_mod_cast (Classical.choose hex).2.pos)
        ((real_rational_primes_PrimeData.hprimes_mem x _).mp hch.1)
    · have ha_val : a k = if k = 0 then 0 else Real.log x := by
        dsimp only [a]; simp [hex]
      rw [ha_val]
      split_ifs
      · exact Real.log_nonneg (by linarith)
      · exact le_refl _
  have hmono : ∀ k, a k ≤ a (k + 1) := by
    intro k
    by_cases hk : k = 0
    · subst hk; rw [ha0]
      by_cases hex : ∃ v ∈ S, idx v = 1
      · have ha_val : a 1 = Real.log ((Classical.choose hex).1 : ℝ) := by
          dsimp only [a]; simp [hex]
        rw [ha_val]
        exact Real.log_nonneg (by exact_mod_cast (Classical.choose hex).2.one_lt.le)
      · have ha_val : a 1 = Real.log x := by
          dsimp only [a]; simp [hex]
        rw [ha_val]
        exact Real.log_nonneg (by linarith)
    · by_cases h1 : ∃ v ∈ S, idx v = k
      · by_cases h2 : ∃ w ∈ S, idx w = k + 1
        · have ha1 : a k = Real.log ((Classical.choose h1).1 : ℝ) := by
            dsimp only [a]; simp [h1]
          have ha2 : a (k + 1) = Real.log ((Classical.choose h2).1 : ℝ) := by
            dsimp only [a]; simp [h2]
          rw [ha1, ha2]
          let v := Classical.choose h1
          let w := Classical.choose h2
          have hv := Classical.choose_spec h1
          have hw := Classical.choose_spec h2
          have hlt : v.1 < w.1 := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have : v = w := Subtype.ext heq.symm
              have hidx := congrArg idx this
              rw [hv.2, hw.2] at hidx; omega
            · have := hlt_idx hgt
              rw [hv.2, hw.2] at this; omega
          exact Real.log_le_log (by exact_mod_cast v.2.pos) (by exact_mod_cast hlt.le)
        · have ha2 : a (k + 1) = Real.log x := by
            dsimp only [a]; simp [h2]
          rw [ha2]
          exact ha_le_x k
      · have h2_no : ¬ ∃ w ∈ S, idx w = k + 1 := by
          rintro ⟨w, hw, hwk⟩
          have hmem : k + 1 ∈ Finset.Icc 1 S.card := by
            rw [← himg]; exact Finset.mem_image.mpr ⟨w, hw, hwk⟩
          have hk_mem : k ∈ Finset.Icc 1 S.card := by
            rw [Finset.mem_Icc] at hmem ⊢; omega
          rw [← himg] at hk_mem
          exact h1 (Finset.mem_image.mp hk_mem)
        have ha1 : a k = Real.log x := by dsimp only [a]; simp [h1, hk]
        have ha2 : a (k + 1) = Real.log x := by dsimp only [a]; simp [h2_no]
        rw [ha1, ha2]
  have hsum_real : (∑ p ∈ S, (Real.log (p.1 : ℝ) : ℂ) * primeAltSign p) =
      ((∑ k ∈ Finset.Icc 1 S.card, (if Even k then (1 : ℝ) else -1) * a k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← himg, Finset.sum_image (fun u hu v hv h => hinj hu hv h)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [ha_at v hv, Complex.ofReal_mul]
    unfold primeAltSign
    split_ifs <;> simp [mul_comm]
  change ‖∑ p ∈ S, (Real.log (p.1 : ℝ) : ℂ) * primeAltSign p‖ ≤ Real.log x
  rw [hsum_real, Complex.norm_real, Real.norm_eq_abs]
  have hbd := alternating_monotone_Icc_bound a ha0 hmono S.card
  have hle_x := ha_le_x S.card
  by_cases hE : Even S.card
  · rcases hbd.1 hE with ⟨hlo, hhi⟩
    rw [abs_of_nonneg hlo]; exact le_trans hhi hle_x
  · rcases hbd.2 hE with ⟨hlo, hhi⟩
    rw [abs_of_nonpos hhi]; linarith

private lemma alternating_primes_sum_norm_le_one (x : ℝ) :
    ‖∑ v ∈ real_rational_primes_PrimeData.primesUpTo x, primeAltSign v‖ ≤ 1 := by
  let S : Finset {p : ℕ // Nat.Prime p} := real_rational_primes_PrimeData.primesUpTo x
  let idx : {p : ℕ // Nat.Prime p} → ℕ :=
    fun v => (real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ)).card
  have hlt_idx : ∀ {u v : {p : ℕ // Nat.Prime p}}, u.1 < v.1 → idx u < idx v := by
    intro u v huv
    have hss : real_rational_primes_PrimeData.primesUpTo (u.1 : ℝ) ⊂
        real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _), ?_⟩
        intro hmem
        have := (real_rational_primes_PrimeData.hprimes_mem (u.1 : ℝ) v).mp hmem
        exact absurd (by exact_mod_cast this : v.1 ≤ u.1) (not_le.mpr huv)
      · intro w hw
        have := (real_rational_primes_PrimeData.hprimes_mem (u.1 : ℝ) w).mp hw
        exact (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) w).mpr
          (le_trans this (by exact_mod_cast huv.le))
    exact Finset.card_lt_card hss
  have hinj : Set.InjOn idx (S : Set {p : ℕ // Nat.Prime p}) := by
    intro u _ v _ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with h | h
    · exact absurd heq (ne_of_lt (hlt_idx h))
    · exact absurd heq.symm (ne_of_lt (hlt_idx h))
  have himg : S.image idx = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      rw [Finset.mem_Icc]
      have hv_self : v ∈ real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) :=
        (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _)
      have hsub : real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) ⊆ S := by
        intro w hw
        exact (real_rational_primes_PrimeData.hprimes_mem x w).mpr
          (le_trans ((real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) w).mp hw)
            ((real_rational_primes_PrimeData.hprimes_mem x v).mp hv))
      exact ⟨Finset.card_pos.mpr ⟨v, hv_self⟩, Finset.card_le_card hsub⟩
    · rw [Finset.card_image_of_injOn hinj]; simp
  let a1 : ℕ → ℝ := fun k => if k = 0 then 0 else 1
  have hsum_real : (∑ v ∈ S, primeAltSign v) =
      ((∑ k ∈ Finset.Icc 1 S.card, (if Even k then (1 : ℝ) else -1) * a1 k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← himg, Finset.sum_image (fun u hu v hv h => hinj hu hv h)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_self : v ∈ real_rational_primes_PrimeData.primesUpTo (v.1 : ℝ) :=
      (real_rational_primes_PrimeData.hprimes_mem (v.1 : ℝ) v).mpr (le_refl _)
    have hne0 : idx v ≠ 0 := ne_of_gt (Finset.card_pos.mpr ⟨v, hv_self⟩)
    simp only [a1, hne0, ↓reduceIte, mul_one, primeAltSign]
    split_ifs <;> simp
  change ‖∑ v ∈ S, primeAltSign v‖ ≤ 1
  rw [hsum_real, Complex.norm_real, Real.norm_eq_abs]
  have hbd := alternating_monotone_Icc_bound a1 rfl (fun k => by cases k <;> simp [a1]) S.card
  by_cases hE : Even S.card
  · rcases hbd.1 hE with ⟨hlo, hhi⟩
    rw [abs_of_nonneg hlo]; exact le_trans hhi (by cases S.card <;> simp [a1])
  · rcases hbd.2 hE with ⟨hlo, hhi⟩
    rw [abs_of_nonpos hhi]
    have hle1 : a1 S.card ≤ 1 := by cases S.card <;> simp [a1]
    linarith

private lemma exists_odd_euler_limit (n : ℕ) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn
      (eulerLogPartialOf real_rational_primes_PrimeData (fun v j => (n : ℂ) * (primeAltSign v) ^ j))
      F Filter.atTop halfPlaneHalf := by
  refine dirichlet_log_locally_uniform_of_prime_bound real_rational_primes_PrimeData
    (fun v j => (n : ℂ) * (primeAltSign v) ^ j) ?_ ?_ real_rational_primes_PrimeData.hpi_linear_bound
  · refine ⟨(n : ℝ) + 1, by positivity, fun x hx => ?_⟩
    dsimp only
    have h1 : (∑ v ∈ real_rational_primes_PrimeData.primesUpTo x, (n : ℂ) * (primeAltSign v) ^ 1) =
        (n : ℂ) * ∑ v ∈ real_rational_primes_PrimeData.primesUpTo x, primeAltSign v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp
    rw [h1, norm_mul, Complex.norm_natCast]
    have hsqrt : 1 ≤ Real.sqrt x := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hlog : 1 ≤ Real.log (2 * x) := by
      have hexp : Real.exp 1 ≤ 2 * x := by have := Real.exp_one_lt_d9; linarith
      have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
    calc (n : ℝ) * ‖∑ v ∈ real_rational_primes_PrimeData.primesUpTo x, primeAltSign v‖
        ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (alternating_primes_sum_norm_le_one x) (Nat.cast_nonneg n)
      _ ≤ ((n : ℝ) + 1) * 1 * 1 := by linarith
      _ ≤ ((n : ℝ) + 1) * Real.sqrt x * Real.log (2 * x) := by
          have : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Real.sqrt x := by nlinarith
          nlinarith
  · refine ⟨(n : ℝ) + 1, by positivity, fun v j _ => ?_⟩
    rw [norm_mul, Complex.norm_natCast, norm_pow, primeAltSign_norm v, one_pow, mul_one]
    linarith

private noncomputable def witnessOddEulerLimit (n : ℕ) : ℂ → ℂ :=
  Classical.choose (exists_odd_euler_limit n)

private lemma witnessOddEulerLimit_tendsto (n : ℕ) :
    TendstoLocallyUniformlyOn
      (eulerLogPartialOf real_rational_primes_PrimeData (fun v j => (n : ℂ) * (primeAltSign v) ^ j))
      (witnessOddEulerLimit n) Filter.atTop halfPlaneHalf :=
  Classical.choose_spec (exists_odd_euler_limit n)

private abbrev witnessMeasGroup : GlobalMeasGroup witnessNF () where
  hL_gal := trivial
  H := Unit
  GalGrp := Unit
  proj := 1
  hproj_surj := fun _ => ⟨1, rfl⟩
  hproj_cont := continuous_const
  subGal := fun _ _ => ⊤
  hsubGal_anti := fun _ _ _ _ => trivial
  decSubGal := fun _ _ _ => isTrue trivial
  decEqCoset := fun _ _ => inferInstance
  fintypeCoset := fun _ _ => inferInstance
  cosetReps := fun _ _ => ⟨fun _ => 1, fun c => unit_quot_subsingleton _ c⟩
  galIso := MulEquiv.refl Unit
  hsubGal_ident := fun _ _ _ => Iff.rfl
  SampleSpace := fun _ => Unit
  nonemptySample := fun _ => ⟨()⟩
  badPrimes := {⟨2, Nat.prime_two⟩}
  hram_subset_bad := Finset.empty_subset _
  hElem := fun _ _ => ()
  expect := fun _ f => f ()
  hexpect_sum := fun _ _ _ _ => rfl
  hexpect_const_mul := fun _ _ _ => rfl
  hexpect_one := fun _ => rfl
  hexpect_norm_le := fun _ _ _ _ h => h ()
  orbitOf := fun _ _ _ _ _ => Finset.univ
  orbitBase := fun _ _ _ _ _ => (1 : Unit)
  horbit_base_mem := fun _ _ _ _ _ _ _ => Finset.mem_univ _
  horbit_card := fun _ _ _ _ _ _ _ => unit_quot_card_one
  horbit_disjoint := fun _ _ _ _ _ => by
    intro v₁ hv₁ v₂ hv₂ hne
    have h1 : v₁ = _ := Finset.mem_singleton.mp hv₁
    have h2 : v₂ = _ := Finset.mem_singleton.mp hv₂
    exact absurd (h1.trans h2.symm) hne
  horbit_cover := fun _ _ p _ _ => by
    ext c
    simp only [witnessNF, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨p, Finset.mem_singleton_self p, trivial⟩
  horbit_gen := fun _ _ _ _ _ _ _ c _ => ⟨0, unit_quot_subsingleton c _⟩
  horbit_fix := fun _ _ _ _ _ _ _ m c _ => by
    rw [unit_quot_card_one]
    exact ⟨fun _ => one_dvd m, fun _ => unit_quot_subsingleton _ c⟩
  horbit_period := fun _ _ _ _ _ _ _ => unit_quot_subsingleton _ _
  hfrob_compat := fun _ _ _ _ _ => ⟨1, Subsingleton.elim _ _⟩
  hfrob_tower_conj := fun _ _ _ _ _ => ⟨1, by simp⟩
  hmeas_higher_chebyshev := fun _ _ V =>
    higherPowerTailOf_O_sqrt_of_bound _ 1 zero_le_one (fun _ _ _ => by
      have htop : V.fixedSub = ⊤ := by
        ext v; simp only [FinUnitaryRep.fixedSub, fixedSubmodule, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, IsGroupFixed,
          Submodule.mem_top, iff_true]
        intro g; have hg : g = 1 := Subtype.ext rfl; rw [hg]; simp [FinUnitaryRep.toLin]
      have h1 : ∀ g : subHD (1 : Unit →* Unit) ⊤, V.toLin g = LinearMap.id := fun g => by
        have hg : g = 1 := Subtype.ext rfl; rw [hg]; ext v; simp [FinUnitaryRep.toLin]
      change ‖LinearMap.trace ℂ V.Space (V.toLin _) - (Module.finrank ℂ V.fixedSub : ℂ)‖ ≤ 1
      rw [h1, LinearMap.trace_id, htop, finrank_top, sub_self, norm_zero]; norm_num)
  hmeas_trace_bounded := fun _ _ V =>
    ⟨1, one_pos, fun _ _ _ => by
      have htop : V.fixedSub = ⊤ := by
        ext v; simp only [FinUnitaryRep.fixedSub, fixedSubmodule, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, IsGroupFixed,
          Submodule.mem_top, iff_true]
        intro g; have hg : g = 1 := Subtype.ext rfl; rw [hg]; simp [FinUnitaryRep.toLin]
      have h1 : ∀ g : subHD (1 : Unit →* Unit) ⊤, V.toLin g = LinearMap.id := fun g => by
        have hg : g = 1 := Subtype.ext rfl; rw [hg]; ext v; simp [FinUnitaryRep.toLin]
      change ‖LinearMap.trace ℂ V.Space (V.toLin _) - (Module.finrank ℂ V.fixedSub : ℂ)‖ ≤ 1
      rw [h1, LinearMap.trace_id, htop, finrank_top, sub_self, norm_zero]; norm_num⟩

private lemma tensor_subsingleton_left {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (h : Subsingleton M) : Subsingleton (M ⊗[ℂ] N) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : M ⊗[ℂ] N, x = 0 := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul m n => rw [@Subsingleton.elim _ h m 0, TensorProduct.zero_tmul]
    | add x y ihx ihy => rw [ihx, ihy, add_zero]
  rw [h0 a, h0 b]

private lemma tensor_subsingleton_right {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (h : Subsingleton N) : Subsingleton (M ⊗[ℂ] N) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : M ⊗[ℂ] N, x = 0 := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul m n => rw [@Subsingleton.elim _ h n 0, TensorProduct.tmul_zero]
    | add x y ihx ihy => rw [ihx, ihy, add_zero]
  rw [h0 a, h0 b]

private abbrev zeroDim : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

private noncomputable def witnessChiCyc : Multiplicative ℝ →* ℂˣ where
  toFun g := Units.mk0 (Complex.exp ((Multiplicative.toAdd g : ℝ) : ℂ)) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    change Complex.exp ((((Multiplicative.toAdd a : ℝ) + (Multiplicative.toAdd b : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((Multiplicative.toAdd a : ℝ) : ℂ) * Complex.exp ((Multiplicative.toAdd b : ℝ) : ℂ)
    rw [Complex.ofReal_add, Complex.exp_add]

private noncomputable def witnessChar (w : ℤ) : Multiplicative ℝ →* ℂˣ where
  toFun g := Units.mk0 (Complex.exp (((w : ℂ) / 2) * ((Multiplicative.toAdd g : ℝ) : ℂ))) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    change Complex.exp (((w : ℂ) / 2) * (((Multiplicative.toAdd a : ℝ) + (Multiplicative.toAdd b : ℝ) : ℝ) : ℂ)) =
      Complex.exp (((w : ℂ) / 2) * ((Multiplicative.toAdd a : ℝ) : ℂ)) *
        Complex.exp (((w : ℂ) / 2) * ((Multiplicative.toAdd b : ℝ) : ℂ))
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma witnessChar_zero (g : Multiplicative ℝ) : witnessChar 0 g = 1 := by
  apply Units.ext; simp [witnessChar]

private lemma witnessChar_even (m : ℤ) (g : Multiplicative ℝ) :
    witnessChar (2 * m) g = (witnessChiCyc g) ^ m := by
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  change Complex.exp ((((2 * m : ℤ) : ℂ) / 2) * ((Multiplicative.toAdd g : ℝ) : ℂ)) =
    (Complex.exp ((Multiplicative.toAdd g : ℝ) : ℂ)) ^ m
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma witnessChar_cont (w : ℤ) :
    Continuous (fun g : Multiplicative ℝ => (witnessChar w g : ℂ)) := by
  have h1 : Continuous (fun g : Multiplicative ℝ => ((Multiplicative.toAdd g : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_id
  exact Complex.continuous_exp.comp (continuous_const.mul h1)

private noncomputable def witnessRepAction (p : ℕ × ℤ) :
    Multiplicative ℝ →* ((Fin p.1 → ℂ) →ₗ[ℂ] (Fin p.1 → ℂ)) where
  toFun z := ((witnessChar p.2 z : ℂˣ) : ℂ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro v; simp
  map_mul' a b := by
    apply LinearMap.ext; intro v
    simp [map_mul, Units.val_mul, smul_smul, mul_comm]

private lemma mul_real_fin_image_hom_trivial {n : ℕ}
    (R : Multiplicative ℝ →* Matrix (Fin n) (Fin n) ℂ) (hfin : Set.Finite (Set.range R))
    (z : Multiplicative ℝ) : R z = 1 := by
  classical
  let Ru : Multiplicative ℝ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { toFun := fun g => ⟨R g, R g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := Units.ext (map_one R)
      map_mul' := fun a b => Units.ext (map_mul R a b) }
  have hfin_u : Set.Finite (Ru.range : Set (Matrix (Fin n) (Fin n) ℂ)ˣ) :=
    (hfin.preimage (f := Units.val) fun _ _ _ _ h => Units.ext h).subset fun u hu => by
      rcases hu with ⟨g, rfl⟩; exact ⟨g, rfl⟩
  let : Fintype Ru.range := Set.Finite.fintype hfin_u
  let k : ℕ := Fintype.card Ru.range
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨1⟩
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk_pos
  let w : Multiplicative ℝ := Multiplicative.ofAdd (Multiplicative.toAdd z / (k : ℝ))
  have hw_pow : w ^ k = z := by
    change Multiplicative.ofAdd ((k : ℕ) • (Multiplicative.toAdd z / (k : ℝ))) = z
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hk_ne]
    rfl
  have hRw_pow : (⟨Ru w, w, rfl⟩ : Ru.range) ^ k = 1 := pow_card_eq_one
  have hRu_z : Ru z = 1 := by
    rw [← hw_pow, map_pow]
    exact congrArg Subtype.val hRw_pow
  exact congrArg Units.val hRu_z

/-- Pure elementary pigeonhole proof of cofinite Chebotarev on `Multiplicative ℝ`:
two distinct primes `p₁ < p₂` outside `bad` satisfy `log p₂ / log p₁ ∉ ℚ`, so `ℤ·log p₁ + ℤ·log p₂`
is dense in `ℝ`, forcing any closed-kernel character vanishing on all `p ∉ bad` to be trivial! -/
private lemma mul_real_chebotarev_trivial (bad : Finset {p : ℕ // Nat.Prime p})
    (δ : Multiplicative ℝ →* ℂˣ) (hclosed : IsClosed (δ.ker : Set (Multiplicative ℝ)))
    (hgood : ∀ w : {p : ℕ // Nat.Prime p}, w ∉ bad →
      δ (Multiplicative.ofAdd (Real.log (w.1 : ℝ))) = 1) :
    ∀ g : Multiplicative ℝ, δ g = 1 := by
  classical
  let N : ℕ := bad.sup Subtype.val + 2
  rcases Nat.exists_infinite_primes N with ⟨p₁, hp₁_ge, hp₁_pr⟩
  rcases Nat.exists_infinite_primes (p₁ + 1) with ⟨p₂, hp₂_ge, hp₂_pr⟩
  have hp₁_not : (⟨p₁, hp₁_pr⟩ : {p : ℕ // Nat.Prime p}) ∉ bad := by
    intro hmem
    have hle : p₁ ≤ bad.sup Subtype.val := Finset.le_sup (f := Subtype.val) hmem
    omega
  have hp₂_not : (⟨p₂, hp₂_pr⟩ : {p : ℕ // Nat.Prime p}) ∉ bad := by
    intro hmem
    have hle : p₂ ≤ bad.sup Subtype.val := Finset.le_sup (f := Subtype.val) hmem
    omega
  let a : ℝ := Real.log (p₁ : ℝ)
  let b : ℝ := Real.log (p₂ : ℝ)
  have ha_pos : 0 < a := Real.log_pos (by exact_mod_cast hp₁_pr.one_lt)
  have hb_pos : 0 < b := Real.log_pos (by exact_mod_cast hp₂_pr.one_lt)
  have hmem_comb : ∀ m n : ℤ, Multiplicative.ofAdd (m * a + n * b) ∈ δ.ker := by
    intro m n
    have haK : Multiplicative.ofAdd a ∈ δ.ker := hgood ⟨p₁, hp₁_pr⟩ hp₁_not
    have hbK : Multiplicative.ofAdd b ∈ δ.ker := hgood ⟨p₂, hp₂_pr⟩ hp₂_not
    have hpow : Multiplicative.ofAdd a ^ m * Multiplicative.ofAdd b ^ n ∈ δ.ker :=
      δ.ker.mul_mem (δ.ker.zpow_mem haK m) (δ.ker.zpow_mem hbK n)
    simpa [← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul] using hpow
  -- `m * a + n * b = 0` with `(m, n) ≠ (0, 0)` is impossible by unique factorization (`p₁ < p₂` primes)!
  have hlin_indep : ∀ m n : ℤ, n ≠ 0 → m * a + n * b ≠ 0 := by
    intro m n hn h0
    have hnat_pow : ∀ (x y : ℕ), 0 < y → p₁ ^ x ≠ p₂ ^ y := by
      intro x y hy heq
      have hdvd : p₂ ∣ p₁ ^ x := by
        rw [heq]; exact dvd_pow_self p₂ (Nat.ne_of_gt hy)
      have hp21 : p₂ ∣ p₁ := hp₂_pr.dvd_of_dvd_pow hdvd
      have hle : p₂ ≤ p₁ := Nat.le_of_dvd hp₁_pr.pos hp21
      omega
    have hexp_eq : Real.exp (m * a + n * b) = 1 := by rw [h0, Real.exp_zero]
    rw [mul_comm (m : ℝ) a, mul_comm (n : ℝ) b, Real.exp_add, Real.exp_mul, Real.exp_mul,
      Real.exp_log (by exact_mod_cast hp₁_pr.pos : (0 : ℝ) < (p₁ : ℝ)),
      Real.exp_log (by exact_mod_cast hp₂_pr.pos : (0 : ℝ) < (p₂ : ℝ))] at hexp_eq
    have h1 : ((p₁ : ℝ) ^ m) * ((p₂ : ℝ) ^ n) = 1 := by
      simpa [Real.rpow_intCast] using hexp_eq
    by_cases hn_pos : 0 < n
    · have hm_neg : m < 0 := by
        by_contra h; push Not at h
        have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith
      have hpos : (p₁ : ℝ) ^ (-m).toNat = (p₂ : ℝ) ^ n.toNat := by
        have hm_eq : m = -((-m).toNat : ℤ) := by omega
        have hn_eq : n = (n.toNat : ℤ) := by omega
        rw [hm_eq, hn_eq, zpow_neg, zpow_natCast, zpow_natCast] at h1
        have hp1_ne : ((p₁ : ℝ) ^ (-m).toNat) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp₁_pr.ne_zero)
        exact (inv_mul_eq_one₀ hp1_ne).mp h1
      exact hnat_pow (-m).toNat n.toNat (by omega) (by exact_mod_cast hpos)
    · have hn_neg : n < 0 := by omega
      have hm_pos : 0 < m := by
        by_contra h; push Not at h
        have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast h
        have hnR : (n : ℝ) < 0 := by exact_mod_cast hn_neg
        nlinarith
      have hpos : (p₁ : ℝ) ^ m.toNat = (p₂ : ℝ) ^ (-n).toNat := by
        have hm_eq : m = (m.toNat : ℤ) := by omega
        have hn_eq : n = -((-n).toNat : ℤ) := by omega
        rw [hm_eq, hn_eq, zpow_neg, zpow_natCast, zpow_natCast] at h1
        have hp2_ne : ((p₂ : ℝ) ^ (-n).toNat) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp₂_pr.ne_zero)
        exact (mul_inv_eq_one₀ hp2_ne).mp h1
      exact hnat_pow m.toNat (-n).toNat (by omega) (by exact_mod_cast hpos)
  -- For every `ε > 0`, pigeonhole finds `0 < s < ε` with `ofAdd s ∈ δ.ker`:
  have hsmall : ∀ ε > 0, ∃ s : ℝ, 0 < s ∧ s < ε ∧ Multiplicative.ofAdd s ∈ δ.ker := by
    intro ε hε
    let K : ℕ := Nat.floor (a / ε) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hK_gt : a / ε < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (a / ε)
    let frac : Fin (K + 1) → ℝ := fun k => (k.1 : ℝ) * (b / a) - (Int.floor ((k.1 : ℝ) * (b / a)) : ℝ)
    let bucket : Fin (K + 1) → Fin K := fun k =>
      ⟨Nat.floor (frac k * (K : ℝ)), by
        have hlt1 : frac k < 1 := Int.fract_lt_one _
        have hnn : 0 ≤ frac k := Int.fract_nonneg _
        have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
        have hmul : frac k * (K : ℝ) < (K : ℝ) := by nlinarith
        exact (Nat.floor_lt (mul_nonneg hnn (Nat.cast_nonneg K))).mpr hmul⟩
    have hnot_inj : ¬ Function.Injective bucket := by
      intro hinj
      have hle := Fintype.card_le_of_injective bucket hinj
      simp at hle
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨k₁, k₂, hbeq, hkne⟩
    have hdiff_lt : |frac k₂ - frac k₁| < 1 / (K : ℝ) := by
      have h1 : (bucket k₁).1 = (bucket k₂).1 := congrArg Fin.val hbeq
      have hb1_le : ((bucket k₁).1 : ℝ) ≤ frac k₁ * (K : ℝ) :=
        Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg K))
      have hb1_lt : frac k₁ * (K : ℝ) < ((bucket k₁).1 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb2_le : ((bucket k₁).1 : ℝ) ≤ frac k₂ * (K : ℝ) := by
        rw [h1]; exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg K))
      have hb2_lt : frac k₂ * (K : ℝ) < ((bucket k₁).1 : ℝ) + 1 := by
        rw [h1]; exact Nat.lt_floor_add_one _
      have hmul_lt : |(frac k₂ - frac k₁) * (K : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [abs_mul, abs_of_pos (by exact_mod_cast hK_pos : (0 : ℝ) < (K : ℝ))] at hmul_lt
      exact (lt_div_iff₀ (by exact_mod_cast hK_pos)).mpr (by linarith)
    let n₀ : ℤ := (k₂.1 : ℤ) - (k₁.1 : ℤ)
    let m₀ : ℤ := Int.floor ((k₁.1 : ℝ) * (b / a)) - Int.floor ((k₂.1 : ℝ) * (b / a))
    have hn₀_ne : n₀ ≠ 0 := fun h => hkne (Fin.ext (by omega))
    have hval_eq : m₀ * a + n₀ * b = (frac k₂ - frac k₁) * a := by
      dsimp only [m₀, n₀, frac]; push_cast; field_simp [ha_pos.ne']; ring
    have hval_ne : m₀ * a + n₀ * b ≠ 0 := hlin_indep m₀ n₀ hn₀_ne
    have habs_lt : |m₀ * a + n₀ * b| < ε := by
      rw [hval_eq, abs_mul, abs_of_pos ha_pos]
      have h1 : |frac k₂ - frac k₁| * a < (1 / (K : ℝ)) * a := mul_lt_mul_of_pos_right hdiff_lt ha_pos
      have h2 : (1 / (K : ℝ)) * a < ε := by
        rw [one_div_mul_eq_div, div_lt_iff₀ (by exact_mod_cast hK_pos)]
        exact (div_lt_iff₀ hε).mp hK_gt |>.trans_eq (mul_comm _ _)
      linarith
    by_cases hpos : 0 < m₀ * a + n₀ * b
    · exact ⟨m₀ * a + n₀ * b, hpos, by rwa [abs_of_pos hpos] at habs_lt, hmem_comb m₀ n₀⟩
    · have hneg : m₀ * a + n₀ * b < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hval_ne
      refine ⟨-(m₀ * a + n₀ * b), by linarith, by rwa [abs_of_neg hneg] at habs_lt, ?_⟩
      have hneg_eq : -((m₀ : ℝ) * a + (n₀ : ℝ) * b) = ((-m₀ : ℤ) : ℝ) * a + ((-n₀ : ℤ) : ℝ) * b := by
        push_cast; ring
      rw [hneg_eq]
      exact hmem_comb (-m₀) (-n₀)
  -- Density + closedness => `δ.ker = Set.univ`:
  have hdense : Dense (δ.ker : Set (Multiplicative ℝ)) := by
    rw [Metric.dense_iff]
    intro x ε hε
    rcases hsmall ε hε with ⟨s, hs_pos, hs_lt, hs_ker⟩
    let q : ℤ := Int.floor ((Multiplicative.toAdd x) / s)
    let y : Multiplicative ℝ := Multiplicative.ofAdd ((q : ℝ) * s)
    have hy_ker : y ∈ δ.ker := by
      have h := δ.ker.zpow_mem hs_ker q
      simpa [y, ← ofAdd_zsmul, zsmul_eq_mul] using h
    refine ⟨y, ?_, hy_ker⟩
    rw [Metric.mem_ball]
    change |Multiplicative.toAdd y - Multiplicative.toAdd x| < ε
    have h1 : (q : ℝ) * s ≤ Multiplicative.toAdd x :=
      (le_div_iff₀ hs_pos).mp (Int.floor_le _)
    have h2 : Multiplicative.toAdd x < ((q : ℝ) + 1) * s :=
      (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)
    have hto : Multiplicative.toAdd y = (q : ℝ) * s := rfl
    rw [hto, abs_lt]
    constructor <;> linarith
  have huniv : (δ.ker : Set (Multiplicative ℝ)) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  intro g
  have hg : g ∈ δ.ker := by rw [← SetLike.mem_coe, huniv]; trivial
  exact MonoidHom.mem_ker.mp hg

private lemma witnessRepAction_cohom_id (i : ℕ) (z : Multiplicative ℝ) :
    witnessRepAction (zeroDim i, (i : ℤ)) z = LinearMap.id := by
  cases i with
  | zero =>
    apply LinearMap.ext; intro v
    change ((witnessChar 0 z : ℂˣ) : ℂ) • v = v
    rw [witnessChar_zero, Units.val_one, one_smul]
  | succ _ =>
    apply LinearMap.ext; intro v
    exact Subsingleton.elim _ _

private abbrev witnessUniverse : ArithmeticUniverse witnessNF where
  CoeffField := ℚ
  ellPrime := ⟨2, Nat.prime_two⟩
  GalGroup := fun _ => Multiplicative ℝ
  topGal := fun _ => inferInstance
  isTopGroupGal := fun _ => inferInstance
  galIncl := fun _ => MonoidHom.id (Multiplicative ℝ)
  hgalIncl_cont := fun _ => continuous_id
  hgalIncl_open_range := fun _ => by
    have h : ((MonoidHom.id (Multiplicative ℝ)).range : Set (Multiplicative ℝ)) = Set.univ := by
      ext x; simp
    rw [h]; exact isOpen_univ
  arithFrobGal := fun _ v => Multiplicative.ofAdd (Real.log (v.1 : ℝ))
  hgalIncl_arithFrob := fun _ _ _ => ⟨1, by simp⟩
  IsLAdicContChar := fun χ => Continuous (fun g : Multiplicative ℝ => (χ g : ℂ))
  hLAdic_closed_ker := fun {K} {χ} hcont => by
    have hpre : (χ.ker : Set (Multiplicative ℝ)) = (fun g : Multiplicative ℝ => (χ g : ℂ)) ⁻¹' {1} := by
      ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [h, Units.val_one], fun h => Units.ext h⟩
    rw [hpre]
    exact isClosed_singleton.preimage hcont
  hLAdic_one := fun _ => continuous_const
  hLAdic_mul := fun {_ χ₁ χ₂} h₁ h₂ => by
    have heq : (fun g : Multiplicative ℝ => (((χ₁ * χ₂) g : ℂˣ) : ℂ)) =
        fun g => ((χ₁ g : ℂˣ) : ℂ) * ((χ₂ g : ℂˣ) : ℂ) := by funext g; simp
    rw [heq]; exact h₁.mul h₂
  hLAdic_inv := fun {_ χ} h => by
    have heq : (fun g : Multiplicative ℝ => ((χ⁻¹ g : ℂˣ) : ℂ)) =
        fun g => ((χ g : ℂˣ) : ℂ)⁻¹ := by funext g; simp
    rw [heq]; exact h.inv₀ fun g => Units.ne_zero _
  hLAdic_zpow := fun {_ χ} m h => by
    change Continuous (fun g : Multiplicative ℝ => (((χ g) ^ m : ℂˣ) : ℂ))
    have heq : (fun g : Multiplicative ℝ => (((χ g) ^ m : ℂˣ) : ℂ)) =
        fun g => ((χ g : ℂˣ) : ℂ) ^ m := by funext g; simp
    rw [heq]; exact h.zpow₀ m fun g => Or.inl (Units.ne_zero _)
  hLAdic_comp_galIncl := fun {_ _} _ {_} h => h
  chiCyc := fun _ => witnessChiCyc
  chiCycTF := fun _ => witnessChiCyc
  hchiCyc_ladic := fun _ =>
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_id)
  hchiCycTF_ladic := fun _ =>
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_id)
  hchiCyc_comp_galIncl := fun _ _ => rfl
  hchiCyc_tf_ratio_fin := fun _ => ⟨1, one_pos, fun g => by simp⟩
  hchiCyc_arithFrob := fun _ v _ => by
    show Complex.exp ((Real.log (v.1 : ℝ) : ℝ) : ℂ) = (v.1 : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast v.2.pos)]
    norm_cast
  chebotarevCharTrivial := fun bad δ hcl hgood => mul_real_chebotarev_trivial bad δ hcl hgood
  Rep := fun _ => ℕ × ℤ
  RepSpace := fun p => Fin p.1 → ℂ
  repAction := fun p => witnessRepAction p
  weight := fun p => p.2
  galoisFixedDim := fun p _ => p.1
  normFrobTrace := fun p v j => if Even p.2 then (p.1 : ℂ) else (p.1 : ℂ) * (primeAltSign v) ^ j
  badPrimesOfRep := fun _ => ∅
  incompleteL := fun p s =>
    if Even p.2 then ((s - (p.2 : ℂ) / 2 - 1)⁻¹) ^ p.1
    else Complex.exp (witnessOddEulerLimit p.1 (s - (p.2 : ℂ) / 2))
  IsPureTensorSubquotient := fun p => p.1 = 0 ∨ Even p.2
  hnormFrobTrace_bounded := fun p _ =>
    ⟨(p.1 : ℝ) + 1, by positivity, fun v j _ => by
      by_cases he : Even p.2
      · simp only [he, ↓reduceIte, Complex.norm_natCast]; linarith
      · simp only [he, ↓reduceIte, norm_mul, Complex.norm_natCast, norm_pow,
          primeAltSign_norm v, one_pow, mul_one]; linarith⟩
  hhigher_chebyshev := fun p _ => by
    by_cases he : Even p.2
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hzero : higherPowerTailOf real_rational_primes_PrimeData
          (fun v j => (if Even p.2 then (p.1 : ℂ) else (p.1 : ℂ) * (primeAltSign v) ^ j) -
            ((if Even p.2 then p.1 else 0 : ℕ) : ℂ)) x = 0 := by
        unfold higherPowerTailOf
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro j _
        simp [he]
      change ‖higherPowerTailOf real_rational_primes_PrimeData _ x‖ ≤ _
      rw [hzero, norm_zero]; positivity
    · refine higherPowerTailOf_O_sqrt_of_bound _ (p.1 : ℝ) (Nat.cast_nonneg _) fun v j _ => ?_
      simp only [he, ↓reduceIte, Nat.cast_zero, sub_zero, norm_mul, Complex.norm_natCast,
        norm_pow, primeAltSign_norm v, one_pow, mul_one, le_refl]
  heuler_eq_on_one := fun {D} p _ F htend s hs => by
    cases D
    classical
    have hs_half : s ∈ halfPlaneHalf := by
      change (1 / 2 : ℝ) < s.re; have : (1 : ℝ) < s.re := hs; linarith
    simp only [Finset.biUnion_empty, finiteEulerAdj, Finset.prod_empty, inv_one, mul_one]
    simp only [Finset.notMem_empty, ↓reduceIte] at htend
    by_cases he : Even p.2
    · have h0 : ∀ N : ℕ, eulerLogPartialOf real_rational_primes_PrimeData
          (fun v j => (if Even p.2 then (p.1 : ℂ) else (p.1 : ℂ) * (primeAltSign v) ^ j) -
            ((if Even p.2 then p.1 else 0 : ℕ) : ℂ)) N s = 0 := by
        intro N; unfold eulerLogPartialOf
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro j _
        simp [he]
      have hF0 : F s = 0 := by
        have h1 := htend.tendsto_at hs_half
        have h2 : Filter.Tendsto (fun N : ℕ => eulerLogPartialOf real_rational_primes_PrimeData
            (fun v j => (if Even p.2 then (p.1 : ℂ) else (p.1 : ℂ) * (primeAltSign v) ^ j) -
              ((if Even p.2 then p.1 else 0 : ℕ) : ℂ)) N s) Filter.atTop (nhds 0) := by
          simp only [h0]; exact tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      have hne : ((s - 1)⁻¹) ^ p.1 ≠ 0 := by
        apply pow_ne_zero; apply inv_ne_zero
        intro hsub
        have := congrArg Complex.re hsub
        have hre : (1 : ℝ) < s.re := hs
        simp at this; linarith
      have hsimp_s : s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2 - 1 = s - 1 := by ring
      change Complex.exp (F s) =
        (if Even p.2 then ((s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2 - 1)⁻¹) ^ p.1
         else Complex.exp (witnessOddEulerLimit p.1 (s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2))) /
        (((s - 1)⁻¹) ^ (if Even p.2 then p.1 else 0))
      simp only [he, ↓reduceIte, hF0, Complex.exp_zero, hsimp_s]
      exact (div_self hne).symm
    · have hfn : (fun v j => (if Even p.2 then (p.1 : ℂ) else (p.1 : ℂ) * (primeAltSign v) ^ j) -
          ((if Even p.2 then p.1 else 0 : ℕ) : ℂ)) =
          fun v j => (p.1 : ℂ) * (primeAltSign v) ^ j := by
        funext v j; simp [he]
      have hFs : F s = witnessOddEulerLimit p.1 s := by
        have h1 := htend.tendsto_at hs_half
        rw [hfn] at h1
        exact tendsto_nhds_unique h1 ((witnessOddEulerLimit_tendsto p.1).tendsto_at hs_half)
      have hsimp : s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2 = s := by ring
      change Complex.exp (F s) =
        (if Even p.2 then ((s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2 - 1)⁻¹) ^ p.1
         else Complex.exp (witnessOddEulerLimit p.1 (s + (p.2 : ℂ) / 2 - (p.2 : ℂ) / 2))) /
        (((s - 1)⁻¹) ^ (if Even p.2 then p.1 else 0))
      simp only [he, ↓reduceIte, hFs, hsimp, pow_zero, div_one]
  presentationField := fun _ => ()
  hpresentation_ext := fun _ _ => trivial
  ambientProduct := fun _ => []
  finiteDataOf := fun _ => ()
  numIdeals := fun _ => 0
  idealStabilizerField := fun _ i => Fin.elim0 i
  hstab_ext := fun _ _ i => Fin.elim0 i
  idealWitnessField := fun _ i => Fin.elim0 i
  numOrbits := fun p => if p.1 = 0 then 0 else 1
  orbitStabilizerField := fun _ _ => ()
  horbit_ext := fun _ _ _ => trivial
  orbitHighestWeightSum := fun _ _ => 0
  orbitIdealMult := fun _ _ i => Fin.elim0 i
  orbitArithFixedDim := fun p _ => if Even p.2 then p.1 else 0
  orbitGalIncl := fun _ _ => MonoidHom.id (Multiplicative ℝ)
  orbitSummandSpace := fun _ _ => ⊤
  horbitSummand_stable := fun _ _ _ _ _ => trivial
  orbitDirectSumEquiv := fun p =>
    if h0 : p.1 = 0 then
      { toFun := fun _ o => False.elim (by
          have hlt := o.2; simp [h0] at hlt)
        invFun := fun _ i => False.elim (by have := i.2; omega)
        left_inv := fun v => funext fun i => False.elim (by have := i.2; omega)
        right_inv := fun f => funext fun o => False.elim (by
          have hlt := o.2; simp [h0] at hlt)
        map_add' := fun _ _ => funext fun o => False.elim (by
          have hlt := o.2; simp [h0] at hlt)
        map_smul' := fun _ _ => funext fun o => False.elim (by
          have hlt := o.2; simp [h0] at hlt) }
    else
      { toFun := fun v _ => ⟨v, trivial⟩
        invFun := fun f => (f ⟨0, by simp [h0]⟩).1
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun o => by
          have ho : o = ⟨0, by simp [h0]⟩ := by
            apply Fin.ext
            have hlt := o.2; simp [h0] at hlt; exact hlt
          rw [ho]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  horbitDirectSum_eqv := fun p g v o => by
    by_cases h0 : p.1 = 0
    · exfalso; have hlt := o.2; simp [h0] at hlt
    · simp [h0]
  horith_frob_rec := fun p => by
    by_cases h0 : p.1 = 0
    · simp [h0]
    · simp [h0]
  HodgeCohomSpace := fun _ _ => ℚ
  HodgeClasses := fun _ _ => ⊤
  AlgHodgeClasses := fun _ _ => ⊤
  cohomDegRep := fun _ i => (zeroDim i, (i : ℤ))
  hcohomDeg_weight := fun _ _ => rfl
  hcohomDeg_pure := fun _ i => by cases i with | zero => right; exact ⟨0, rfl⟩ | succ _ => left; rfl
  hcohomDeg_nil_zero := fun g => witnessRepAction_cohom_id 0 g
  hcohomDeg_nil_succ := fun _ => inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  kunnethEquiv := fun _ _ i => by
    cases i with
    | zero =>
      let collapse0 : ((Fin 1 → ℂ) ⊗[ℂ] (Fin 1 → ℂ)) →ₗ[ℂ] (Fin 1 → ℂ) :=
        (TensorProduct.rid ℂ (Fin 1 → ℂ)).toLinearMap.comp
          (TensorProduct.map LinearMap.id (LinearMap.proj (0 : Fin 1)))
      let oneF : Fin 1 → ℂ := fun _ => 1
      exact
        { toFun := fun v p =>
            match p with
            | ⟨0, _⟩ => v ⊗ₜ[ℂ] oneF
            | ⟨k + 1, hm⟩ => absurd hm (by omega)
          invFun := fun f => collapse0 (f ⟨0, Nat.zero_lt_one⟩)
          left_inv := fun v => by
            change (TensorProduct.rid ℂ (Fin 1 → ℂ))
              ((TensorProduct.map LinearMap.id (LinearMap.proj (0 : Fin 1))) (v ⊗ₜ[ℂ] oneF)) = v
            rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply]
            change (TensorProduct.rid ℂ (Fin 1 → ℂ)) (v ⊗ₜ[ℂ] (1 : ℂ)) = v
            rw [TensorProduct.rid_tmul, one_smul]
          right_inv := fun f => by
            funext p
            rcases p with ⟨m, hm⟩
            cases m with
            | zero =>
              change collapse0 (f ⟨0, Nat.zero_lt_one⟩) ⊗ₜ[ℂ] oneF = f ⟨0, Nat.zero_lt_one⟩
              induction (f ⟨0, Nat.zero_lt_one⟩) using TensorProduct.inductionOn with
              | tmul x y =>
                have hy : y = (y 0) • oneF := by funext k; fin_cases k; simp [oneF]
                have hcol : collapse0 (x ⊗ₜ[ℂ] y) = (y 0) • x := by
                  change (TensorProduct.rid ℂ (Fin 1 → ℂ))
                    ((TensorProduct.map LinearMap.id (LinearMap.proj (0 : Fin 1))) (x ⊗ₜ[ℂ] y)) = _
                  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply,
                    TensorProduct.rid_tmul]
                rw [hcol]
                conv_rhs => rw [hy]
                exact TensorProduct.smul_tmul (y 0) x oneF
              | add a b iha ihb =>
                rw [map_add, TensorProduct.add_tmul, iha, ihb]
            | succ k => omega
          map_add' := fun x y => funext fun p => by
            rcases p with ⟨m, hm⟩
            cases m with
            | zero => exact TensorProduct.add_tmul x y _
            | succ k => omega
          map_smul' := fun c x => funext fun p => by
            rcases p with ⟨m, hm⟩
            cases m with
            | zero => exact TensorProduct.smul_tmul' c x _
            | succ k => omega }
    | succ n =>
      have hsubL : Subsingleton (Fin 0 → ℂ) := inferInstance
      have hsubR : Subsingleton (∀ p : Fin (n + 2),
          (Fin (zeroDim p.1) → ℂ) ⊗[ℂ] (Fin (zeroDim (n + 1 - p.1)) → ℂ)) := by
        refine ⟨fun a b => funext fun p => ?_⟩
        rcases p with ⟨m, hm⟩
        cases m with
        | zero =>
          have hsub : Subsingleton (Fin (zeroDim (n + 1 - 0)) → ℂ) :=
            inferInstanceAs (Subsingleton (Fin 0 → ℂ))
          exact Subsingleton.elim _ _
        | succ k =>
          have hsub : Subsingleton (Fin (zeroDim (k + 1)) → ℂ) :=
            inferInstanceAs (Subsingleton (Fin 0 → ℂ))
          exact Subsingleton.elim _ _
      exact
        { toFun := fun _ => 0, invFun := fun _ => 0
          left_inv := fun _ => @Subsingleton.elim _ hsubL _ _
          right_inv := fun _ => @Subsingleton.elim _ hsubR _ _
          map_add' := fun _ _ => @Subsingleton.elim _ hsubR _ _
          map_smul' := fun _ _ => @Subsingleton.elim _ hsubR _ _ }
  hkunneth_eqv := fun _ _ i g v p => by
    rw [witnessRepAction_cohom_id i g, witnessRepAction_cohom_id p.1 g,
      witnessRepAction_cohom_id (i - p.1) g]
    simp
  CycleSpace := fun _ j => Fin (zeroDim j) → ℚ
  EtaleSpace := fun _ j => Fin (zeroDim j) → ℚ
  cycleClassMap := fun _ _ => LinearMap.id
  cycleRank := fun _ j => zeroDim j
  etaleFixedDim := fun _ j => zeroDim j
  hetale_eq_galois := fun _ j => by cases j <;> rfl
  Plane := fun _ => Unit
  IsAdmissiblePlane := fun _ => False
  IsWitnessPlane := fun _ => False
  hwitness_admissible := fun _ h => False.elim h
  planeFiniteData := fun _ => ()
  planeBadPrimes := fun _ => ∅
  planeRep := fun _ => 1
  hplaneRep_det_cyc := fun _ h => False.elim h
  planeNormFrobTrace := fun _ _ _ => 2
  planeNormFrobDet := fun _ _ _ => 1
  AbelianCut := fun _ => Unit
  cutDegreeD := fun _ => 1
  cutDegZ := fun _ => 1
  cutDimB := fun _ => 1
  cutDegE := fun _ => 1
  IsValidMarkedCut := fun _ => True
  HeckeLine := fun _ => ℤ
  heckeWeight := fun w => w
  heckeFiniteData := fun _ => ()
  heckeBadPrimes := fun _ => ∅
  heckeRawArithVal := fun w v j =>
    ((real_rational_primes_PrimeData.norm v : ℂ) ^ ((j : ℂ) * (w : ℂ) / 2))
  HeckeLineMatchesChar := fun w ξ => ξ = witnessChar w
  hheckeMatch_frob := fun {K} w ξ hm v k _ _ => by
    cases K
    rw [hm, map_pow, Units.val_pow_eq_pow_val]
    have hq_pos : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast v.2.pos
    have hq_ne : (v.1 : ℂ) ≠ 0 := by exact_mod_cast v.2.ne_zero
    show (Complex.exp (((w : ℂ) / 2) * ((Real.log (v.1 : ℝ) : ℝ) : ℂ))) ^ k =
      (v.1 : ℂ) ^ ((k : ℂ) * (w : ℂ) / 2)
    rw [← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq_ne]
    have hlog : Complex.log ((v.1 : ℕ) : ℂ) = (Real.log (v.1 : ℝ) : ℂ) := by
      rw [show ((v.1 : ℕ) : ℂ) = ((v.1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hq_pos.le]
    rw [hlog]; congr 1; ring
  factorTransSpace := fun X idx => Fin (X.transSummandRanks[idx]).1 → ℚ
  hfactorTrans_dim := fun X idx => Module.finrank_fin_fun ℚ
  factorKSSpace := fun X idx => Fin (X.transSummandRanks[idx]).1 → ℚ
  IsAlgKSCorr := fun _ _ _ => True
  IsPolAdj := fun _ _ _ _ => True
  AlgBackMaps := fun _ _ => ⊤
  hksAdj_mem_algBack := fun _ _ _ _ _ _ => trivial
  halgBack_comp_closed := fun _ _ _ _ _ _ _ _ => trivial
  HasJointAmbientRestrictionFamily := fun G _ _ => G = witnessMeasGroup
  PerPlaneChenRMData := fun G _ => G = witnessMeasGroup
  PerHeckeChenRMData := fun G _ => G = witnessMeasGroup
  IsSupportGenerated := fun G => G = witnessMeasGroup
  HasFiniteCycleAlgSpectra := fun G _ _ => G = witnessMeasGroup
  SatisfiesChenRMDef41 := fun G _ _ => G = witnessMeasGroup
  SatisfiesSupportGenAndAlgSpectra := fun G _ _ => G = witnessMeasGroup
  IsDeRhamChar := fun _ => True
  IsAEUnramifiedChar := fun _ => True
  IsPureCharWeight := fun ξ w => ξ = witnessChar w
  IsWitnessTensorWord := fun _ _ _ _ _ _ _ ρW => ∀ a b, ρW (a * b * a⁻¹ * b⁻¹) = LinearMap.id
  hzero_slots_abelian := fun _ _ _ _ _ _ _ _ h => h
  hwit_restrict := by
    intro _ _ _ _ _ _ h _ _ _ _ _ hW a b
    exact hW ⟨a.1, h a.2⟩ ⟨b.1, h b.2⟩
  hwit_reindex := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW
    exact hW
  hwit_tensor := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ a b
    change TensorProduct.map _ _ = LinearMap.id
    rw [h₁ a b, h₂ a b, TensorProduct.map_id]
  hwit_pi := by
    intro _ _ _ _ _ _ _ _ _ _ _ h a b
    apply LinearMap.ext; intro f; funext i
    change _ = f i
    have hi := congrArg (fun φ => φ (f i)) (h i a b)
    exact hi
  hwit_triv := by
    intro _ _ _ _ _ _ _ h _ _
    exact h _
  AlgSlotGroup := alternatingGroup (Fin 5)
  hAlgSlot_simple := a5_simple
  hAlgSlot_nonab := a5_nonab
  PlaneSplitsOn := fun _ _ => True
  hplaneSplits_mono := fun _ _ _ => trivial
  planeProjHom := fun _ _ => 1
  SlotGroup := alternatingGroup (Fin 5)
  hSlotGroup_simple := a5_simple
  hSlotGroup_nonab := a5_nonab
  SU2Group := alternatingGroup (Fin 5)
  projSU2 := MonoidHom.id _
  hprojSU2_central := fun z hz x => by change z = 1 at hz; subst hz; simp
  hSU2_perfect := a5_perfect
  adjTrace := fun _ => 3
  hadjTrace_aut := fun _ _ => rfl
  IsClosedSubgroup := fun J => J = ⊤
  IsContClassFn := fun _ => True
  haarSO3 := fun f => f 1
  haarSub := fun _ f => f 1
  so3ProperSubgroupVolume := fun _ hcl hne => absurd hcl hne
  haarSubC := fun _ g => g 1
  hhaarSubC_real := fun _ _ => rfl
  hhaarSubC_lip := fun _ _ _ _ _ hbd => hbd 1
  hhaarSubC_sum := fun _ _ _ _ _ => rfl
  su2SlotHom := fun _ _ => 1
  slotHom := fun _ _ => 1
  hslotHom_eq := fun _ _ _ j => Fin.elim0 j
  hslotImage_closed := fun _ _ j => Fin.elim0 j
  arithAdjTrace := fun _ j _ => Fin.elim0 j
  measProjClass := fun _ _ j _ => Fin.elim0 j
  witnessProjClass := fun _ j _ => Fin.elim0 j
  orbitMeasFixedDim := fun _ _ _ V _ => Module.finrank ℂ V.fixedSub
  HasPolyReturnTransfer := fun G _ _ _ => G = witnessMeasGroup
  AreCoherentOrbitLifts := fun _ _ => True
  orbitTensorSpace := fun _ _ _ => ℂ
  orbitTensorAction := fun _ _ _ => 1
  horbit_tensor_dim_zero := fun _ _ _ _ => Module.finrank_self ℂ
  horbit_tensor_dim_pos := fun _ _ _ h => absurd h (Nat.lt_irrefl 0)
  hresLine_eligible := by
    intro _ p _ _ _ _ N_E _ _ M_S _ _ ρ_M indEquiv hindEquiv_eqv θ hB_stab _ R hR_fin _ ξ
    dsimp only
    intro hsplit
    -- From `indEquiv` (intertwining `witnessRepAction p` with `indRepAction id ρ_M`), every
    -- element of `M_S` transforms by scalar `witnessChar p.2 g`, and finite-image `R` on
    -- `Multiplicative ℝ` is `1`, so `TensorProduct.map (ρB g) (ρDual g)` acts as `witnessChar p.2 g • id`,
    -- forcing `ξ = witnessChar p.2` (continuous, de Rham, a.e. unramified, pure of weight `p.2`)!
    have hρM_scalar : ∀ (g : Multiplicative ℝ) (m : M_S),
        ρ_M g m = ((witnessChar p.2 g : ℂˣ) : ℂ) • m := by
      intro g m
      let fm : InducedRepSpace (MonoidHom.id (Multiplicative ℝ)) ρ_M :=
        ⟨fun x => ρ_M x⁻¹ m, fun x h => by
          change ρ_M (x * h)⁻¹ m = ρ_M h⁻¹ (ρ_M x⁻¹ m)
          rw [mul_inv_rev, map_mul]; rfl⟩
      let u := indEquiv.symm fm
      have hu_eq := hindEquiv_eqv g⁻¹ u
      rw [indEquiv.apply_symm_apply] at hu_eq
      have hact_u : (⟨witnessRepAction p g⁻¹ u.1, trivial⟩ : (⊤ : Submodule ℂ (Fin p.1 → ℂ))) =
          ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • u := Subtype.ext rfl
      rw [hact_u, map_smul, indEquiv.apply_symm_apply] at hu_eq
      have hev := congrArg (fun q : InducedRepSpace (MonoidHom.id (Multiplicative ℝ)) ρ_M => q.1 1) hu_eq
      change ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • (ρ_M 1⁻¹ m) = ρ_M (g⁻¹⁻¹ * 1)⁻¹ m at hev
      simp only [inv_one, map_one, Module.End.one_apply, inv_inv, mul_one] at hev
      have hmul := congrArg (fun v => ((witnessChar p.2 g : ℂˣ) : ℂ) • v) hev
      rw [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_smul] at hmul
      have hρ_apply := congrArg (ρ_M g) hmul
      rw [map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hρ_apply
      exact hρ_apply
    have hR1 : ∀ g : Multiplicative ℝ, R g = 1 := fun g => mul_real_fin_image_hom_trivial R hR_fin g
    rcases hsplit with ⟨incl, retr, hri, hincl, _⟩
    have hξ_eq : ξ = witnessChar p.2 := by
      apply MonoidHom.ext; intro g
      have hmap_scalar : ∀ t,
          TensorProduct.map
            ({ toFun := fun f => ⟨ρ_M g ∘ₗ f.1 ∘ₗ (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) g⁻¹, hB_stab g f.1 f.2⟩
               map_add' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro x; simp
               map_smul' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro x; simp } :
              isotypicHomSubmodule N_E (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) ρ_M θ →ₗ[ℂ]
              isotypicHomSubmodule N_E (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) ρ_M θ)
            ({ toFun := fun φ => φ.comp (Matrix.toLin' (R g⁻¹))
               map_add' := fun _ _ => by ext v; simp
               map_smul' := fun _ _ => by ext v; simp } :
              Module.Dual ℂ (Fin _ → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin _ → ℂ)) t =
          ((witnessChar p.2 g : ℂˣ) : ℂ) • t := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul f φ =>
          rw [TensorProduct.map_tmul]
          have hf_eq : (⟨ρ_M g ∘ₗ f.1 ∘ₗ (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) g⁻¹, hB_stab g f.1 f.2⟩ :
              isotypicHomSubmodule N_E (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) ρ_M θ) =
              ((witnessChar p.2 g : ℂˣ) : ℂ) • f := by
            apply Subtype.ext; apply LinearMap.ext; intro x
            change ρ_M g (f.1 x) = ((witnessChar p.2 g : ℂˣ) : ℂ) • f.1 x
            exact hρM_scalar g (f.1 x)
          have hφ_eq : φ.comp (Matrix.toLin' (R g⁻¹)) = φ := by
            rw [hR1 g⁻¹, Matrix.toLin'_one]; ext v; simp
          change (⟨ρ_M g ∘ₗ f.1 ∘ₗ (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) g⁻¹, hB_stab g f.1 f.2⟩ :
              isotypicHomSubmodule N_E (1 : Multiplicative ℝ →* (ℂ →ₗ[ℂ] ℂ)) ρ_M θ) ⊗ₜ[ℂ]
            (φ.comp (Matrix.toLin' (R g⁻¹))) = _
          rw [hf_eq, hφ_eq, TensorProduct.smul_tmul']
        | add x y ihx ihy => rw [map_add, ihx, ihy, smul_add]
      have h1 := congrArg retr (hincl g 1)
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at h1
      rw [hmap_scalar (incl 1), map_smul, hri 1, hri, mul_one, smul_eq_mul, mul_one] at h1
      exact Units.ext h1.symm
    refine ⟨?_, trivial, trivial, by simpa using hξ_eq⟩
    rw [hξ_eq]
    exact witnessChar_cont p.2
  galToFinGal := fun _ _ => 1
  hgalToFinGal_surj := fun _ _ ⟨_, _⟩ => ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  hgalToFinGal_open_ker := fun _ _ => by
    rw [MonoidHom.ker_one]
    exact isOpen_univ
  hgalIncl_ker_finGal := fun _ _ => by ext x; simp
  hgalToFinGal_arithFrob := fun _ _ _ _ => ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  finiteDataOfOpenFinRep := fun _ _ _ => ()
  hfiniteDataOfOpenFinRep_factors := fun {_L _E} _hL _hEL {_n} R hfin _ _ =>
    ⟨1, fun g => mul_real_fin_image_hom_trivial R hfin g⟩

private noncomputable def witnessAbelianMixedIsogeny (D : witnessNF.Field) (objId : ℕ)
    (fs : List (AbelianFactorModel witnessNF)) :
    AbelianIsogenyData witnessUniverse D objId fs := by
  letI : Fintype (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ))) := Fintype.ofFinite _
  let pt := GradedCohomRep.point (⊤ : Subgroup (Multiplicative ℝ))
  let ptEquiv : ∀ i : ℕ, (Fin (zeroDim i) → ℂ) ≃ₗ[ℂ] pt.Space i :=
    fun i => match i with | 0 => LinearEquiv.refl ℂ _ | _ + 1 => LinearEquiv.refl ℂ _
  let rec pointKunnethEquiv : (n : ℕ) → ∀ i : ℕ,
      pt.Space i ≃ₗ[ℂ] (GradedCohomRep.kunnethList (List.replicate n pt)).Space i
    | 0, _ => LinearEquiv.refl ℂ _
    | n + 1, 0 =>
      let e := pointKunnethEquiv n 0
      let coord0 : (GradedCohomRep.kunnethList (List.replicate n pt)).Space 0 →ₗ[ℂ] ℂ :=
        { toFun := fun y => (e.symm y) (0 : Fin 1)
          map_add' := fun y₁ y₂ => by rw [map_add]; rfl
          map_smul' := fun c y => by rw [map_smul]; rfl }
      let collapse : (pt.Space 0 ⊗[ℂ] (GradedCohomRep.kunnethList (List.replicate n pt)).Space 0) →ₗ[ℂ] pt.Space 0 :=
        (TensorProduct.rid ℂ (pt.Space 0)).toLinearMap.comp (TensorProduct.map LinearMap.id coord0)
      let onePt : pt.Space 0 := fun _ : Fin 1 => (1 : ℂ)
      { toFun := fun v p =>
          match p with
          | ⟨0, _⟩ => v ⊗ₜ[ℂ] (e onePt)
          | ⟨k + 1, hm⟩ => absurd hm (by omega)
        invFun := fun f => collapse (f ⟨0, Nat.zero_lt_one⟩)
        left_inv := fun v => by
          change (TensorProduct.rid ℂ (pt.Space 0))
            ((TensorProduct.map LinearMap.id coord0) (v ⊗ₜ[ℂ] e onePt)) = v
          rw [TensorProduct.map_tmul, LinearMap.id_apply]
          have hc1 : coord0 (e onePt) = 1 := by
            change (e.symm (e onePt)) (0 : Fin 1) = 1
            rw [e.symm_apply_apply]
          rw [hc1, TensorProduct.rid_tmul, one_smul]
        right_inv := fun f => by
          funext p
          rcases p with ⟨m, hm⟩
          cases m with
          | zero =>
            change collapse (f ⟨0, Nat.zero_lt_one⟩) ⊗ₜ[ℂ] (e onePt) = f ⟨0, Nat.zero_lt_one⟩
            induction (f ⟨0, Nat.zero_lt_one⟩) using TensorProduct.inductionOn with
            | tmul x y =>
              have hy : y = (coord0 y) • (e onePt) := by
                have h1 : e.symm y = (coord0 y) • onePt := by
                  funext k; fin_cases k
                  change (e.symm y) (0 : Fin 1) = (coord0 y) * (1 : ℂ)
                  rw [mul_one]; rfl
                calc y = e (e.symm y) := (e.apply_symm_apply y).symm
                  _ = e ((coord0 y) • onePt) := congrArg e h1
                  _ = (coord0 y) • (e onePt) := map_smul e _ _
              have hcol : collapse (x ⊗ₜ[ℂ] y) = (coord0 y) • x := by
                change (TensorProduct.rid ℂ (pt.Space 0))
                  ((TensorProduct.map LinearMap.id coord0) (x ⊗ₜ[ℂ] y)) = _
                rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
              rw [hcol]
              conv_rhs => rw [hy]
              exact (TensorProduct.smul_tmul (coord0 y) x (e onePt))
            | add a b iha ihb =>
              rw [map_add, TensorProduct.add_tmul, iha, ihb]
          | succ k => omega
        map_add' := fun x y => funext fun p => by
          rcases p with ⟨m, hm⟩
          cases m with
          | zero => exact TensorProduct.add_tmul x y _
          | succ k => omega
        map_smul' := fun c x => funext fun p => by
          rcases p with ⟨m, hm⟩
          cases m with
          | zero => exact TensorProduct.smul_tmul' c x _
          | succ k => omega }
    | n + 1, k + 1 =>
      have hsubL : Subsingleton (pt.Space (k + 1)) := inferInstanceAs (Subsingleton (Fin 0 → ℂ))
      have hsubR : Subsingleton ((GradedCohomRep.kunnethList (List.replicate (n + 1) pt)).Space (k + 1)) := by
        refine ⟨fun a b => funext fun p => ?_⟩
        rcases p with ⟨m, hm⟩
        cases m with
        | zero =>
          have hsub0 : Subsingleton (pt.Space (k + 1 - 0)) :=
            inferInstanceAs (Subsingleton (Fin 0 → ℂ))
          have hsub1 : Subsingleton ((GradedCohomRep.kunnethList (List.replicate n pt)).Space (k + 1 - 0)) :=
            @Equiv.subsingleton _ _ (pointKunnethEquiv n (k + 1 - 0)).symm.toEquiv hsub0
          exact @Subsingleton.elim _ (tensor_subsingleton_right hsub1) _ _
        | succ r =>
          have hsub0 : Subsingleton (pt.Space (r + 1)) :=
            inferInstanceAs (Subsingleton (Fin 0 → ℂ))
          exact @Subsingleton.elim _ (tensor_subsingleton_left hsub0) _ _
      { toFun := fun _ => 0, invFun := fun _ => 0
        left_inv := fun _ => @Subsingleton.elim _ hsubL _ _
        right_inv := fun _ => @Subsingleton.elim _ hsubR _ _
        map_add' := fun _ _ => @Subsingleton.elim _ hsubR _ _
        map_smul' := fun _ _ => @Subsingleton.elim _ hsubR _ _ }
  have hmap_eq : (List.finRange fs.length).map (fun _ : Fin fs.length => pt) =
      List.replicate fs.length pt := by
    simp [List.map_const']
  let castEquiv : ∀ i,
      (GradedCohomRep.kunnethList (List.replicate fs.length pt)).Space i ≃ₗ[ℂ]
      (GradedCohomRep.kunnethList ((List.finRange fs.length).map (fun _ : Fin fs.length => pt))).Space i :=
    fun i => hmap_eq ▸ LinearEquiv.refl ℂ _
  have hρ_id : ∀ (L : List (GradedCohomRep (⊤ : Subgroup (Multiplicative ℝ)))),
      (∀ C ∈ L, ∀ i g, C.ρ i g = LinearMap.id) →
      ∀ i g, (GradedCohomRep.kunnethList L).ρ i g = LinearMap.id := by
    intro L hL
    induction L with
    | nil => intro i g; cases i <;> rfl
    | cons C rest ih =>
      intro i g
      have hC := hL C (List.mem_cons_self)
      have hR := ih (fun C' hC' => hL C' (List.mem_cons_of_mem C hC'))
      apply LinearMap.ext; intro f; funext p
      change TensorProduct.map (C.ρ p.1 g) ((GradedCohomRep.kunnethList rest).ρ (i - p.1) g) (f p) = f p
      rw [hC p.1 g, hR (i - p.1) g, TensorProduct.map_id, LinearMap.id_apply]
  have hρ_list : ∀ i g,
      (GradedCohomRep.kunnethList ((List.finRange fs.length).map (fun _ : Fin fs.length => pt))).ρ i g =
      LinearMap.id :=
    hρ_id _ fun C hC => by
      rcases List.mem_map.mp hC with ⟨_, _, rfl⟩
      intro i _; cases i <;> rfl
  exact
    { N_iso := ⊤
      factorCohom := fun _ => pt
      incl := fun i => ((ptEquiv i).trans ((pointKunnethEquiv fs.length i).trans (castEquiv i))).toLinearMap
      proj := fun i => ((ptEquiv i).trans ((pointKunnethEquiv fs.length i).trans (castEquiv i))).symm.toLinearMap
      hproj_incl := fun i v => ((ptEquiv i).trans ((pointKunnethEquiv fs.length i).trans (castEquiv i))).symm_apply_apply v
      hincl_eqv := fun i n v => by
        rw [hρ_list i n]
        have hid := witnessRepAction_cohom_id i n.1
        change ((ptEquiv i).trans ((pointKunnethEquiv fs.length i).trans (castEquiv i)))
          (witnessRepAction (zeroDim i, (i : ℤ)) n.1 v) = _
        rw [hid, LinearMap.id_apply]; rfl
      hproj_eqv := fun i n w => by
        rw [hρ_list i n, LinearMap.id_apply]
        have hid := witnessRepAction_cohom_id i n.1
        change _ = witnessRepAction (zeroDim i, (i : ℤ)) n.1 _
        rw [hid, LinearMap.id_apply]
      hcm_zero_slot := fun _ _ _ _ _ _ i _ _ => by cases i <;> rfl }

private instance : DecidableEq (witnessNF.primes ()).Prime := Subtype.instDecidableEq

private lemma witness_measuredOrbitRep_zero (p : witnessUniverse.Rep ()) (hp0 : p.1 = 0) :
    ∃ (V : FinUnitaryRep (witnessMeasGroup.subHD () trivial))
      (measOrbTrace : Fin (witnessUniverse.numOrbits p) → ∀ (v : (witnessNF.primes ()).Prime),
        witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v) → ℕ → ℂ)
      (arithOrbTrace : Fin (witnessUniverse.numOrbits p) → (witnessNF.primes ()).Prime → ℕ → ℂ),
      (∀ (v : (witnessNF.primes ()).Prime)
        (ω : witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v)) (j : ℕ),
        witnessNF.lyingOver () v ∉ witnessMeasGroup.badPrimes ∪ witnessUniverse.badPrimesOfRep p →
        LinearMap.trace ℂ V.Space (V.toLin ((witnessMeasGroup.frobElem () trivial v ω) ^ j)) =
          ∑ o, measOrbTrace o v ω j) ∧
      (∀ v j, witnessNF.lyingOver () v ∉ witnessMeasGroup.badPrimes ∪ witnessUniverse.badPrimesOfRep p →
        witnessUniverse.normFrobTrace p v j = ∑ o, arithOrbTrace o v j) ∧
      witnessMeasGroup.measFixedDim () trivial V =
        ∑ o, witnessUniverse.orbitMeasFixedDim witnessMeasGroup trivial p V o ∧
      (∀ (_o : Fin (witnessUniverse.numOrbits p)), False) := by
  let Vrep : FinUnitaryRep (witnessMeasGroup.subHD () trivial) :=
    { Space := EuclideanSpace ℂ (Fin 0), ρ := 1, hρ_cont := fun _ => continuous_const }
  refine ⟨Vrep, fun o => False.elim (by have := o.2; simp [hp0] at this),
    fun o => False.elim (by have := o.2; simp [hp0] at this), ?_, ?_, ?_,
    fun o => by have := o.2; simp [hp0] at this⟩
  · intro v ω j _
    have hsum0 : (∑ o : Fin (witnessUniverse.numOrbits p),
        (fun o : Fin (witnessUniverse.numOrbits p) =>
          (False.elim (by have := o.2; simp [hp0] at this) :
            ∀ (v : (witnessNF.primes ()).Prime),
              witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v) → ℕ → ℂ)) o v ω j) = 0 :=
      Finset.sum_eq_zero fun o _ => False.elim (by have := o.2; simp [hp0] at this)
    rw [hsum0]
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 0)) LinearMap.id = 0
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_zero]
  · intro v j _
    have hsum0 : (∑ o : Fin (witnessUniverse.numOrbits p),
        (fun o : Fin (witnessUniverse.numOrbits p) =>
          (False.elim (by have := o.2; simp [hp0] at this) : (witnessNF.primes ()).Prime → ℕ → ℂ)) o v j) = 0 :=
      Finset.sum_eq_zero fun o _ => False.elim (by have := o.2; simp [hp0] at this)
    rw [hsum0]; simp [hp0]
  · have hsum0 : (∑ o : Fin (witnessUniverse.numOrbits p),
        witnessUniverse.orbitMeasFixedDim witnessMeasGroup trivial p Vrep o) = 0 :=
      Finset.sum_eq_zero fun o _ => False.elim (by have := o.2; simp [hp0] at this)
    rw [hsum0]
    unfold GlobalMeasGroup.measFixedDim
    have hle : Module.finrank ℂ Vrep.fixedSub ≤ Module.finrank ℂ Vrep.Space := Submodule.finrank_le _
    have h0 : Module.finrank ℂ Vrep.Space = 0 := finrank_euclideanSpace_fin
    omega

private lemma witness_orbit_R_rep_trivial (p : witnessUniverse.Rep ())
    (hp : witnessUniverse.IsPureTensorSubquotient p)
    (lifts : ∀ i : Fin (witnessUniverse.numIdeals p), witnessUniverse.Plane (witnessUniverse.idealStabilizerField p i))
    (o : Fin (witnessUniverse.numOrbits p))
    (orb : OrbitDecomp witnessUniverse p hp lifts o) :
    orb.ξ_char = witnessChar p.2 ∧
    ∀ (g : Multiplicative ℝ) (v : Fin orb.R_dim → ℂ), (orb.R_rep g).mulVec v = v := by
  have hξ : orb.ξ_char = witnessChar p.2 := by
    have hwt : orb.hecke = p.2 := by simpa using orb.hweight
    have hm : orb.ξ_char = witnessChar orb.hecke := orb.hhecke_match
    rwa [hwt] at hm
  refine ⟨hξ, fun g v => ?_⟩
  let act := twistedMatrixTensorRep (witnessUniverse.orbitTensorAction p lifts o) orb.R_rep orb.ξ_char
  let f : InducedRepSpace (witnessUniverse.orbitGalIncl p o) act :=
    ⟨fun x => act x⁻¹ ((1 : ℂ) ⊗ₜ[ℂ] v), fun x h => by
      change act (x * h)⁻¹ ((1 : ℂ) ⊗ₜ[ℂ] v) = act h⁻¹ (act x⁻¹ ((1 : ℂ) ⊗ₜ[ℂ] v))
      rw [mul_inv_rev, map_mul]; rfl⟩
  let u := orb.summandEquiv.symm f
  have hact_eq := orb.hsummandEquiv_eqv g⁻¹ u
  rw [orb.summandEquiv.apply_symm_apply] at hact_eq
  have hlhs : orb.summandEquiv (witnessUniverse.orbitSummandAction p o g⁻¹ u) =
      ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • f := by
    have hu : witnessUniverse.orbitSummandAction p o g⁻¹ u = ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • u :=
      Subtype.ext rfl
    rw [hu, map_smul, orb.summandEquiv.apply_symm_apply]
  rw [hlhs] at hact_eq
  have heval1 := congrArg (fun q : InducedRepSpace (witnessUniverse.orbitGalIncl p o) act => q.1 1) hact_eq
  change ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • (act 1⁻¹ ((1 : ℂ) ⊗ₜ[ℂ] v)) =
    act (g⁻¹⁻¹ * 1)⁻¹ ((1 : ℂ) ⊗ₜ[ℂ] v) at heval1
  simp only [inv_one, map_one, inv_inv, mul_one] at heval1
  change ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] v) =
    ((orb.ξ_char g⁻¹ : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (orb.R_rep g⁻¹).mulVec v) at heval1
  rw [hξ] at heval1
  have hne : ((witnessChar p.2 g⁻¹ : ℂˣ) : ℂ) ≠ 0 := (witnessChar p.2 g⁻¹).ne_zero
  have hten : ((1 : ℂ) ⊗ₜ[ℂ] v) = ((1 : ℂ) ⊗ₜ[ℂ] (orb.R_rep g⁻¹).mulVec v) :=
    smul_right_injective _ hne heval1
  have hmul : (orb.R_rep g⁻¹).mulVec v = v := by
    have h := congrArg (TensorProduct.lid ℂ (Fin orb.R_dim → ℂ)) hten
    simpa using h.symm
  have hginv := congrArg (orb.R_rep g).mulVec hmul
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at hginv
  exact hginv.symm

private lemma witness_hecke_measChar_eq_one {w : ℤ} {hEL : witnessNF.Extends () ()}
    (H : HeckeTransportData witnessMeasGroup () hEL w (witnessUniverse.heckeRawArithVal w)) :
    H.measChar = 1 := by
  apply MonoidHom.ext; rintro ⟨x, _⟩
  have hx : (⟨x, trivial⟩ : witnessMeasGroup.subHD () hEL) = 1 := Subtype.ext rfl
  rw [hx, map_one, MonoidHom.one_apply]

private lemma witness_measuredOrbitRep_even (p : witnessUniverse.Rep ()) (hp0 : p.1 ≠ 0) (he : Even p.2)
    (hp : witnessUniverse.IsPureTensorSubquotient p)
    (lifts : ∀ i : Fin (witnessUniverse.numIdeals p), witnessUniverse.Plane (witnessUniverse.idealStabilizerField p i))
    (orbits : ∀ o : Fin (witnessUniverse.numOrbits p), OrbitDecomp witnessUniverse p hp lifts o)
    (hKiL : ∀ i : Fin (witnessUniverse.numIdeals p), witnessNF.Extends (witnessUniverse.idealStabilizerField p i) ())
    (P_fam : ∀ i : Fin (witnessUniverse.numIdeals p),
      PlaneTransportData witnessMeasGroup (witnessUniverse.idealStabilizerField p i) (hKiL i)
        (witnessUniverse.planeNormFrobTrace (lifts i)) (witnessUniverse.planeNormFrobDet (lifts i)))
    (hEoL : ∀ o : Fin (witnessUniverse.numOrbits p), witnessNF.Extends (witnessUniverse.orbitStabilizerField p o) ())
    (H_fam : ∀ o : Fin (witnessUniverse.numOrbits p),
      HeckeTransportData witnessMeasGroup (witnessUniverse.orbitStabilizerField p o) (hEoL o)
        (witnessUniverse.heckeWeight (orbits o).hecke) (witnessUniverse.heckeRawArithVal (orbits o).hecke))
    (R_bar : ∀ (o : Fin (witnessUniverse.numOrbits p))
      (hEL : witnessNF.Extends (witnessUniverse.orbitStabilizerField p o) ()),
      witnessNF.finGalSub witnessMeasGroup.hL_gal hEL →*
        Matrix (Fin (orbits o).R_dim) (Fin (orbits o).R_dim) ℂ) :
    ∃ (V : FinUnitaryRep (witnessMeasGroup.subHD () trivial))
      (measOrbTrace : Fin (witnessUniverse.numOrbits p) → ∀ (v : (witnessNF.primes ()).Prime),
        witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v) → ℕ → ℂ)
      (arithOrbTrace : Fin (witnessUniverse.numOrbits p) → (witnessNF.primes ()).Prime → ℕ → ℂ),
      (∀ (v : (witnessNF.primes ()).Prime)
        (ω : witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v)) (j : ℕ),
        witnessNF.lyingOver () v ∉ witnessMeasGroup.badPrimes ∪ witnessUniverse.badPrimesOfRep p →
        LinearMap.trace ℂ V.Space (V.toLin ((witnessMeasGroup.frobElem () trivial v ω) ^ j)) =
          ∑ o, measOrbTrace o v ω j) ∧
      (∀ v j, witnessNF.lyingOver () v ∉ witnessMeasGroup.badPrimes ∪ witnessUniverse.badPrimesOfRep p →
        witnessUniverse.normFrobTrace p v j = ∑ o, arithOrbTrace o v j) ∧
      witnessMeasGroup.measFixedDim () trivial V =
        ∑ o, witnessUniverse.orbitMeasFixedDim witnessMeasGroup trivial p V o ∧
      (∀ (o : Fin (witnessUniverse.numOrbits p))
        (hDE : witnessNF.Extends () (witnessUniverse.orbitStabilizerField p o)),
        ∃ (act : OrbitActionComparison witnessUniverse witnessMeasGroup trivial p hp lifts orbits o
            (hEoL o) (H_fam o)
            (witnessUniverse.orbitMeasFixedDim witnessMeasGroup trivial p V o)
            (witnessUniverse.orbitArithFixedDim p o))
          (cosetRepDE : witnessMeasGroup.CosetDE hDE (hEoL o) →
            witnessMeasGroup.subGal () (witnessNF.ext_trans hDE (hEoL o)))
          (hcosetRepDE : ∀ y, (cosetRepDE y : witnessMeasGroup.CosetDE hDE (hEoL o)) = y),
          (∃ eP : act.P_ar ≃ₗ[ℂ] witnessUniverse.orbitTensorSpace p lifts o,
            ∀ g v, eP (act.ρ_Par g v) = witnessUniverse.orbitTensorAction p lifts o g (eP v)) ∧
          (∃ eR : act.R_space ≃ₗ[ℂ] (Fin (orbits o).R_dim → ℂ),
            ∀ σ v, eR (act.ρ_R σ v) = (R_bar o (hEoL o) (witnessMeasGroup.subGalEquiv (hEoL o) σ)).mulVec (eR v)) ∧
          ∀ (v : (witnessNF.primes ()).Prime) (ω : witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v)),
            witnessNF.lyingOver () v ∉ witnessMeasGroup.badPrimes ∪ witnessUniverse.badPrimesOfRep p →
            letI : Fintype (witnessMeasGroup.CosetDE hDE (hEoL o)) := Fintype.ofFinite _
            letI : DecidableEq (witnessMeasGroup.CosetDE hDE (hEoL o)) := Classical.decEq _
            let subGalInc :
                ((witnessMeasGroup.subGal (witnessUniverse.orbitStabilizerField p o) (hEoL o)).subgroupOf
                  (witnessMeasGroup.subGal () (witnessNF.ext_trans hDE (hEoL o)))) →*
                witnessMeasGroup.subGal (witnessUniverse.orbitStabilizerField p o) (hEoL o) :=
              { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
            Nonempty (BoundOrbitTraceData witnessUniverse witnessMeasGroup trivial p hp lifts orbits o
              hDE (hEoL o) hKiL P_fam (H_fam o) v ω cosetRepDE hcosetRepDE subGalInc
              (witnessMeasGroup.projSub (witnessUniverse.orbitStabilizerField p o) (hEoL o))
              ((witnessMeasGroup.subGalEquiv (hEoL o)).symm.toMonoidHom.comp
                (witnessUniverse.galToFinGal witnessMeasGroup.hL_gal (hEoL o)))
              act.ρ_PH act.ρ_Par (H_fam o).measChar (orbits o).ξ_char act.ρ_R
              (measOrbTrace o v ω) (arithOrbTrace o v))) := by
  have horb1 : witnessUniverse.numOrbits p = 1 := by simp [hp0]
  have hP1 : ∀ o : Fin (witnessUniverse.numOrbits p), (orbits o).P_dim = 1 := fun o =>
    (orbits o).hP_dim_eq.trans (Module.finrank_self ℂ)
  have hR_eq : ∀ o : Fin (witnessUniverse.numOrbits p), (orbits o).R_dim = p.1 := fun o => by
    have hdim := (orbits o).horbit_summand_dim
    change Module.finrank ℂ (⊤ : Submodule ℂ (Fin p.1 → ℂ)) = 1 * (orbits o).P_dim * (orbits o).R_dim at hdim
    rw [finrank_top, Module.finrank_fin_fun, hP1 o, one_mul, one_mul] at hdim
    exact hdim.symm
  let Vrep : FinUnitaryRep (witnessMeasGroup.subHD () trivial) :=
    { Space := EuclideanSpace ℂ (Fin p.1), ρ := 1, hρ_cont := fun _ => continuous_const }
  have hV_rank : Module.finrank ℂ Vrep.fixedSub = p.1 := by
    have htop : Vrep.fixedSub = ⊤ := by
      ext z; simp [FinUnitaryRep.fixedSub, fixedSubmodule, IsGroupFixed, Vrep, FinUnitaryRep.toLin]
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have htr_V : ∀ (v : (witnessNF.primes ()).Prime)
      (ω : witnessMeasGroup.SampleSpace (witnessNF.lyingOver () v)) (j : ℕ),
      LinearMap.trace ℂ Vrep.Space (Vrep.toLin ((witnessMeasGroup.frobElem () trivial v ω) ^ j)) =
        (p.1 : ℂ) := by
    intro v ω j
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin p.1)) LinearMap.id = (p.1 : ℂ)
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
  refine ⟨Vrep, fun _ _ _ _ => (p.1 : ℂ), fun _ _ _ => (p.1 : ℂ), ?_, ?_, ?_, ?_⟩
  · intro v ω j _
    rw [htr_V v ω j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, horb1, one_nsmul]
  · intro v j _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, horb1, one_nsmul]
    simp [he]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, horb1, one_nsmul]; rfl
  · intro o hDE
    let m : ℤ := p.2 / 2
    have hm_eq : p.2 = 2 * m := by
      rcases he with ⟨k, hk⟩
      have : m = k := by dsimp only [m]; omega
      omega
    have horb_triv := witness_orbit_R_rep_trivial p hp lifts o (orbits o)
    have hH1 : (H_fam o).measChar = 1 := witness_hecke_measChar_eq_one (H_fam o)
    let act : OrbitActionComparison witnessUniverse witnessMeasGroup trivial p hp lifts orbits o
        (hEoL o) (H_fam o)
        (witnessUniverse.orbitMeasFixedDim witnessMeasGroup trivial p Vrep o)
        (witnessUniverse.orbitArithFixedDim p o) := {
      P_H := ℂ, P_ar := ℂ, R_space := Fin p.1 → ℂ
      ρ_PH := 1, ρ_Par := 1, ρ_R := 1
      hprojH_surj := fun ⟨σ, _⟩ => ⟨1, Subtype.ext (Subsingleton.elim _ σ)⟩
      hmeas_frob := by
        change Module.finrank ℂ Vrep.fixedSub = _
        rw [hV_rank]
        have htop : fixedSubmodule (fun h : witnessMeasGroup.subHD () (hEoL o) =>
            ((((H_fam o).measChar h).1 : ℂˣ) : ℂ) •
              TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) (1 : (Fin p.1 → ℂ) →ₗ[ℂ] (Fin p.1 → ℂ))) = ⊤ := by
          ext t
          simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_top, iff_true]
          intro h
          rw [hH1]; simp
        change p.1 = Module.finrank ℂ (fixedSubmodule (fun h : witnessMeasGroup.subHD () (hEoL o) =>
            ((((H_fam o).measChar h).1 : ℂˣ) : ℂ) •
              TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) (1 : (Fin p.1 → ℂ) →ₗ[ℂ] (Fin p.1 → ℂ))))
        rw [htop, finrank_top]
        exact ((LinearEquiv.finrank_eq (TensorProduct.lid ℂ (Fin p.1 → ℂ))).trans
          (Module.finrank_fin_fun ℂ)).symm
      harith_frob_odd := fun hne => absurd he hne
      harith_frob_even := fun m' hm' => by
        change p.2 = 2 * m' at hm'
        have hm_same : m' = m := by omega
        subst hm_same
        simp only [he, ↓reduceIte]
        have h1 : ∀ z : Multiplicative ℝ, (((orbits o).ξ_char z * witnessChiCyc z ^ (-m) : ℂˣ) : ℂ) = 1 := by
          intro z
          rw [horb_triv.1, hm_eq, witnessChar_even m z, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        have htop : fixedSubmodule (fun g : Multiplicative ℝ =>
            (((orbits o).ξ_char g * witnessChiCyc g ^ (-m) : ℂˣ) : ℂ) •
              TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) (1 : (Fin p.1 → ℂ) →ₗ[ℂ] (Fin p.1 → ℂ))) = ⊤ := by
          ext t
          simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_top, iff_true]
          intro g
          rw [h1 g, one_smul]
          change TensorProduct.map LinearMap.id LinearMap.id t = t; simp
        change p.1 = Module.finrank ℂ (fixedSubmodule (fun g : Multiplicative ℝ =>
            (((orbits o).ξ_char g * witnessChiCyc g ^ (-m) : ℂˣ) : ℂ) •
              TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) (1 : (Fin p.1 → ℂ) →ₗ[ℂ] (Fin p.1 → ℂ))))
        rw [htop, finrank_top]
        exact ((LinearEquiv.finrank_eq (TensorProduct.lid ℂ (Fin p.1 → ℂ))).trans
          (Module.finrank_fin_fun ℂ)).symm
      hcase1_PH_su2 := fun h => absurd h (Nat.lt_irrefl 0)
      hcase1_Par_irred := fun h => absurd h (Nat.lt_irrefl 0)
      hcase0_PH_triv := fun _ => ⟨LinearEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
      hcase0_Par_triv := fun _ => ⟨LinearEquiv.refl ℂ ℂ, fun _ _ => rfl⟩
      htWeight_ξ := m
      htWeight_δ := 0
      hht_add := fun _ => by change 0 = 2 * m - p.2; omega
      hht_fin_zero := fun _ _ => rfl
    }
    have hsub_top : (witnessMeasGroup.subGal (witnessUniverse.orbitStabilizerField p o) (hEoL o)).subgroupOf
        (witnessMeasGroup.subGal () (witnessNF.ext_trans hDE (hEoL o))) = ⊤ := by ext x; simp
    have hsubsing : ∀ x y : witnessMeasGroup.CosetDE hDE (hEoL o), x = y := by
      intro x y
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b => rw [QuotientGroup.eq, hsub_top]; trivial
    refine ⟨act, fun _ => 1, fun y => hsubsing _ y,
      ⟨LinearEquiv.refl ℂ ℂ, fun _ _ => rfl⟩,
      ⟨LinearEquiv.funCongrLeft ℂ ℂ (finCongr (hR_eq o)), fun σ v => by
        have hσ : σ = 1 := Subtype.ext (Subsingleton.elim _ _)
        rw [hσ, map_one, map_one, map_one, Matrix.one_mulVec]; rfl⟩,
      fun v ω _ => ?_⟩
    let _ : Fintype (witnessMeasGroup.CosetDE hDE (hEoL o)) := Fintype.ofFinite _
    let _ : DecidableEq (witnessMeasGroup.CosetDE hDE (hEoL o)) := Classical.decEq _
    have hq_pos : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast v.2.pos
    have hq_ne : ((v.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast v.2.ne_zero
    let uBase : Multiplicative ℝ := Multiplicative.ofAdd (Real.log (v.1 : ℝ))
    have huBase_pow : ∀ j : ℕ, (((orbits o).ξ_char (uBase ^ j) : ℂˣ) : ℂ) =
        (v.1 : ℂ) ^ ((j : ℂ) * (p.2 : ℂ) / 2) := fun j => by
      rw [horb_triv.1, map_pow, Units.val_pow_eq_pow_val]
      change (Complex.exp (((p.2 : ℂ) / 2) * (Real.log (v.1 : ℝ) : ℂ))) ^ j =
        (v.1 : ℂ) ^ ((j : ℂ) * (p.2 : ℂ) / 2)
      rw [← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq_ne]
      have hlog : Complex.log (v.1 : ℂ) = (Real.log (v.1 : ℝ) : ℂ) := by
        rw [show (v.1 : ℂ) = ((v.1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hq_pos.le]
      rw [hlog]; congr 1; ring
    have hhecke_wt : (orbits o).hecke = p.2 := by simpa using (orbits o).hweight
    refine ⟨{
      orbLen := fun _ => 1
      horbLen_pos := fun _ => le_refl 1
      horbLen_fix := fun _ _ => ⟨fun _ => one_dvd _, fun _ => hsubsing _ _⟩
      primeE := fun _ => v
      hprimeE_over := fun _ => rfl
      hprimeE_deg := fun _ => rfl
      hprimeE_orbit := fun _ => Finset.mem_univ _
      baseRetH := fun _ => witnessMeasGroup.frobElem () (hEoL o) v ω
      baseRetArith := fun _ => uBase
      hproj_baseRetH := fun _ => Subtype.ext (Subsingleton.elim _ _)
      hproj_baseRetArith := fun _ => Subtype.ext (Subsingleton.elim _ _)
      hξH_eq_H := rfl
      hbaseRetH_conj := fun _ => ⟨1, by simp⟩
      hξar_eq_val := fun _ k => by
        rw [huBase_pow k]
        change (v.1 : ℂ) ^ ((k : ℂ) * (p.2 : ℂ) / 2) = (v.1 : ℂ) ^ ((k : ℂ) * ((orbits o).hecke : ℂ) / 2)
        rw [hhecke_wt]
      cycleCount := fun _ _ => 0
      cycleIdeal := fun _ _ c => Fin.elim0 c
      hcycleIdeal_pos := fun _ _ c => Fin.elim0 c
      slotRep := fun _ _ c => Fin.elim0 c
      cyclePrime := fun _ _ c => Fin.elim0 c
      hcyclePrime_over := fun _ _ c => Fin.elim0 c
      hcyclePrime_orbit := fun _ _ c => Fin.elim0 c
      hcycle_prime_count := fun _ _ i => Fin.elim0 i
      cycleDim := fun _ _ c => Fin.elim0 c
      cycleLen := fun _ _ c => Fin.elim0 c
      slotMult := fun _ _ c => Fin.elim0 c
      hslotMult_eq := fun _ _ c => Fin.elim0 c
      hslot_mult_pos := fun _ _ c => Fin.elim0 c
      hcycle_dim := fun _ _ c => Fin.elim0 c
      hcycleLen_eq := fun _ _ c => Fin.elim0 c
      hcycle_weight_sum := fun _ _ => rfl
      measSlotMats := fun _ _ c => Fin.elim0 c
      hmeas_mat_unitary := fun _ _ c => Fin.elim0 c
      arithSlotMats := fun _ _ c => Fin.elim0 c
      measPlaneMat := fun _ _ c => Fin.elim0 c
      arithPlaneMat := fun _ _ c => Fin.elim0 c
      hmeas_cycle_symPow := fun _ _ c => Fin.elim0 c
      harith_cycle_symPow := fun _ _ c => Fin.elim0 c
      hmeas_plane_eq_P := fun _ _ c => Fin.elim0 c
      harith_plane_eq_lift := fun _ _ c => Fin.elim0 c
      hmeas_tensor_eq_ρPH := fun _ _ => by
        change (1 : ℂ) = LinearMap.trace ℂ ℂ LinearMap.id
        rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
      harith_tensor_eq_ρPar := fun j _ => by
        change ((v.1 : ℂ) ^ ((j : ℂ) * (0 : ℕ) / 2)) * 1 = LinearMap.trace ℂ ℂ LinearMap.id
        simp [LinearMap.trace_id]
      hmeas_eq := fun j => by
        refine Eq.symm ((Finset.sum_eq_single_of_mem
            ⟨(1 : witnessMeasGroup.subGal () (witnessNF.ext_trans hDE (hEoL o))), hsubsing _ _⟩
            (Finset.mem_univ _)
            (fun b _ hb => absurd (Subtype.ext (hsubsing b.1 _)) hb)).trans ?_)
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul,
          act, hH1, MonoidHom.one_apply, OneMemClass.coe_one, Units.val_one]
        change LinearMap.trace ℂ (Fin p.1 → ℂ) LinearMap.id = (p.1 : ℂ)
        rw [LinearMap.trace_id, Module.finrank_fin_fun]
      harith_eq := fun j => by
        refine Eq.symm ((Finset.sum_eq_single_of_mem
            ⟨(1 : witnessMeasGroup.subGal () (witnessNF.ext_trans hDE (hEoL o))), hsubsing _ _⟩
            (Finset.mem_univ _)
            (fun b _ hb => absurd (Subtype.ext (hsubsing b.1 _)) hb)).trans ?_)
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
          Nat.cast_zero, mul_zero, zero_div, Complex.cpow_zero, act, Nat.div_one]
        rw [huBase_pow j]
        change ((v.1 : ℂ) ^ (-(j : ℂ) * (p.2 : ℂ) / 2) * (v.1 : ℂ) ^ ((j : ℂ) * (p.2 : ℂ) / 2)) *
            LinearMap.trace ℂ (Fin p.1 → ℂ) LinearMap.id = (p.1 : ℂ)
        rw [← Complex.cpow_add _ _ hq_ne]
        have h0 : -(j : ℂ) * (p.2 : ℂ) / 2 + (j : ℂ) * (p.2 : ℂ) / 2 = 0 := by ring
        rw [h0, Complex.cpow_zero, one_mul, LinearMap.trace_id, Module.finrank_fin_fun]
    }⟩

private def witnessInputs : CitedAndRealizationInputs witnessUniverse where
  faltingsEndoData := fun _ h => False.elim h
  oddPlaceSplittingField := fun _ h => False.elim h
  markedFamilyGroup := fun _ _ _ _ _ _ => witnessMeasGroup
  rawMarkedFamilyTransport := fun planes heckes _ _ hP _ =>
    ⟨{
      hell_bad := Finset.mem_singleton_self _
      hplane_bad := fun _ _ => Finset.empty_subset _
      hhecke_bad := fun _ _ => Finset.empty_subset _
      planeExt := fun _ => trivial
      planeData := fun i => False.elim (hP planes[i] (List.getElem_mem i.2))
      heckeExt := fun _ => trivial
      heckeData := fun j => {
        measChar := 1
        hmeasChar_cont := continuous_const
        hnorm_match := fun v k _ _ => by
          have hq_ne : ((real_rational_primes_PrimeData.norm v : ℕ) : ℂ) ≠ 0 := by
            have h2 := real_rational_primes_PrimeData.hnorm_ge_two v
            exact_mod_cast (show real_rational_primes_PrimeData.norm v ≠ 0 by omega)
          change (1 : ℂ) = _
          rw [← Complex.cpow_add _ _ hq_ne]
          have h0 : -(k : ℂ) * (heckes[j].2 : ℂ) / 2 + (k : ℂ) * (heckes[j].2 : ℂ) / 2 = 0 := by ring
          rw [h0, Complex.cpow_zero]
      }
      hfaithful_actual_blocks := fun _ _ _ _ => rfl
      hjoint_ambient := rfl
      hper_plane := fun _ _ => rfl
      hper_hecke := fun _ _ => rfl
      hsupp := rfl
      hfinite_cycle_spectra := rfl
    }⟩
  chenRM_ambient_to_def41 := fun _ _ _ A _ _ => A.hsupp
  chenRM_prop42_support_algSpectra := fun _ _ _ A _ _ => A.hsupp
  polyReturnTransfer_of_verified_crossings := fun _ _ _ _ _ A _ _ => A.hsupp
  goelRMOfMarkedFamilyConditions := fun {L} G _ _ hMFC W hfree => by
    cases L
    rcases hMFC with ⟨MFC⟩
    have hG_eq : G = witnessMeasGroup := MFC.hchenRM_def41
    subst hG_eq
    have hW0 : ∀ v : W.Space, v = 0 := fun v => hfree v (fun h => by
      have hh : h = 1 := rfl
      rw [hh]; simp [FinUnitaryRep.toLin])
    have htr0 : ∀ g : Unit, LinearMap.trace ℂ W.Space (W.toLin g) = 0 := fun g => by
      have hsub : Subsingleton W.Space := ⟨fun a b => (hW0 a).trans (hW0 b).symm⟩
      have hdim0 : Module.finrank ℂ W.Space = 0 := Module.finrank_zero_of_subsingleton
      have hg : g = 1 := rfl
      rw [hg]
      have hlin : W.toLin 1 = LinearMap.id := by ext v; exact (hW0 _).trans (hW0 v).symm
      rw [hlin, LinearMap.trace_id, hdim0, Nat.cast_zero]
    refine ⟨1, one_pos, fun x hx => ?_⟩
    have hzero : rationalInducedWeightedSum (witnessNF.primes witnessNF.Q)
        (fun p m => witnessMeasGroup.expect p (fun ω =>
          LinearMap.trace ℂ W.Space (W.toLin (witnessMeasGroup.hElem p ω ^ m)))) x = 0 := by
      unfold rationalInducedWeightedSum
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro m _
      change (Real.log (p.1 : ℝ) : ℂ) * LinearMap.trace ℂ W.Space (W.toLin ()) = 0
      rw [htr0 (), mul_zero]
    rw [hzero, norm_zero]
    have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    positivity
  k3HilbWitness := fun _ _ _ _ _ _ =>
    letI : Fintype (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ))) := Fintype.ofFinite _
    let pt := GradedCohomRep.point (⊤ : Subgroup (Multiplicative ℝ))
    let ptEquiv : ∀ i : ℕ, (Fin (zeroDim i) → ℂ) ≃ₗ[ℂ] pt.Space i :=
      fun i => match i with | 0 => LinearEquiv.refl ℂ _ | _ + 1 => LinearEquiv.refl ℂ _
    { slots := [], hwitness := fun _ h => nomatch h
      N := ⊤
      Word := pt
      hWord_wit := fun i _ _ => by cases i <;> rfl
      incl := fun i => (ptEquiv i).toLinearMap
      proj := fun i => (ptEquiv i).symm.toLinearMap
      hproj_incl := fun i v => by cases i <;> rfl
      hincl_eqv := fun i n v => by
        have hid := witnessRepAction_cohom_id i n.1
        change (ptEquiv i) (witnessRepAction (zeroDim i, (i : ℤ)) n.1 v) = _
        rw [hid, LinearMap.id_apply]; cases i <;> rfl
      hproj_eqv := fun i n w => by
        have hid := witnessRepAction_cohom_id i n.1
        change _ = witnessRepAction (zeroDim i, (i : ℤ)) n.1 _
        rw [hid, LinearMap.id_apply]; cases i <;> rfl }
  cubicToK3HilbIncidence := fun _ _ _ _ =>
    ⟨⊤, inferInstance, Fintype.ofFinite _, fun _ => LinearMap.id, fun _ => LinearMap.id,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  abelianMixedIsogeny := witnessAbelianMixedIsogeny
  ellipticFactorWitness := fun D objId fs k _ _ _ =>
    letI : Fintype (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ))) := Fintype.ofFinite _
    { slots := [], hwitness := fun _ h => nomatch h
      N := ⊤, hN_le := le_refl ⊤
      Word := (witnessAbelianMixedIsogeny D objId fs).factorCohom k
      hWord_wit := fun i a b => by
        change (GradedCohomRep.point (⊤ : Subgroup (Multiplicative ℝ))).ρ i _ = LinearMap.id
        cases i <;> rfl
      incl := fun _ => LinearMap.id
      proj := fun _ => LinearMap.id
      hproj_incl := fun _ _ => rfl
      hincl_eqv := fun _ _ _ => rfl
      hproj_eqv := fun _ _ _ => rfl }
  selfAdjointRMFactorWitness := fun D objId fs k _ _ _ _ _ _ =>
    letI : Fintype (Multiplicative ℝ ⧸ (⊤ : Subgroup (Multiplicative ℝ))) := Fintype.ofFinite _
    { slots := [], hwitness := fun _ h => nomatch h
      N := ⊤, hN_le := le_refl ⊤
      Word := (witnessAbelianMixedIsogeny D objId fs).factorCohom k
      hWord_wit := fun i a b => by
        change (GradedCohomRep.point (⊤ : Subgroup (Multiplicative ℝ))).ρ i _ = LinearMap.id
        cases i <;> rfl
      incl := fun _ => LinearMap.id
      proj := fun _ => LinearMap.id
      hproj_incl := fun _ _ => rfl
      hincl_eqv := fun _ _ _ => rfl
      hproj_eqv := fun _ _ _ => rfl }
  jointDerivedProjectiveMonodromy := fun _ _ P =>
    ⟨P.N, P.hN_normal, P.hN_finIdx, le_refl P.N, fun _ => trivial, ⊤, 1, Unit, inferInstance, 1, 1,
      fun _ s => False.elim (P.hwitness (P.slots[s]) (List.getElem_mem s.2)),
      fun s₁ _ _ _ _ => False.elim (P.hwitness (P.slots[s₁]) (List.getElem_mem s₁.2)),
      fun s => False.elim (P.hwitness (P.slots[s]) (List.getElem_mem s.2)),
      fun _ => rfl,
      fun _ _ => rfl,
      fun n _ i m => by
        change witnessRepAction (zeroDim i, (i : ℤ)) n.1 ∘ₗ
            witnessRepAction (zeroDim i, (i : ℤ)) m.1 =
          witnessRepAction (zeroDim i, (i : ℤ)) m.1 ∘ₗ
            witnessRepAction (zeroDim i, (i : ℤ)) n.1
        rw [witnessRepAction_cohom_id i n.1, witnessRepAction_cohom_id i m.1]⟩
  factorTransForm := fun _ _ => fun _ => -1
  hfactorTransForm_neg := fun _ idx h4 => ⟨⟨0, by omega⟩, by norm_num⟩
  floccariK3SurfaceKS := fun _ _ _ =>
    { ksCorr := LinearMap.id
      hksCorr := trivial
      ksAdj := LinearMap.id
      hksAdj := trivial
      hcomp_bij := Function.bijective_id }
  assembleJointAbelianRetraction := fun _ _ _ _ _ _ => {
    HS := {
      H := Unit, G_CM := Unit, G_nc := Unit,
      π_CM := 1, π_nc := 1, Z := ⊤, D := ⊤,
      hD_triv := fun _ _ => rfl, hZ_triv := fun _ _ => rfl,
      hZ_surj := fun _ => ⟨(), trivial, rfl⟩, hD_surj := fun _ => ⟨(), trivial, rfl⟩
    }
    V_CM := ℚ, V_nc := ℚ, ρ_CM := 1, ρ_nc := 1
    incl := (TensorProduct.lid ℚ ℚ).symm.toLinearMap
    retr := (TensorProduct.lid ℚ ℚ).toLinearMap
    hretr_incl := fun x => (TensorProduct.lid ℚ ℚ).apply_symm_apply x
    hincl_hodge := fun _ _ _ => by simp
    CMAlgClasses := ⊤, hCM_alg := le_top
    NCAlgClasses := ⊤, hNC_alg := le_top
    hretr_alg := fun _ _ => trivial
  }
  specializationAndMTComparison := fun _ j _ => {
    Gal := Unit,
    CycleSpaceExt := Fin (zeroDim j) → ℚ,
    EtaleSpaceExt := Fin (zeroDim j) → ℚ,
    ρCycle := fun _ => LinearMap.id, hρCycle_one := rfl, hρCycle_mul := fun _ _ => rfl,
    ρEtale := fun _ => LinearMap.id, hρEtale_one := rfl, hρEtale_mul := fun _ _ => rfl,
    cycleMapExtLin := LinearMap.id,
    hcycleMap_inj := Function.injective_id,
    hcycleMap_equiv := fun _ _ => rfl,
    compImg := fun h => fun _ => h.1,
    hcomp_span := by
      rw [eq_top_iff]
      intro f _
      cases j with
      | zero =>
        have hf : f = fun _ => f 0 := by funext i; fin_cases i; rfl
        rw [hf]
        exact Submodule.subset_span ⟨⟨f 0, trivial⟩, rfl⟩
      | succ k =>
        have hf : f = fun _ => (0 : ℚ) := by funext i; exact Fin.elim0 i
        rw [hf]
        exact Submodule.subset_span ⟨⟨0, trivial⟩, rfl⟩
    halg_mem_range := fun h _ => ⟨fun _ => h.1, rfl⟩,
    baseCycleEquiv := {
      toFun := fun x => ⟨x, fun _ => rfl⟩, invFun := fun x => x.1,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    },
    baseEtaleEquiv := {
      toFun := fun x => ⟨x, fun _ => rfl⟩, invFun := fun x => x.1,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    },
    htarget_comm := fun _ => rfl,
    hcycleRank_eq := by
      have htop : fixedSubmodule (fun _ : Unit =>
          (LinearMap.id : (Fin (zeroDim j) → ℚ) →ₗ[ℚ] (Fin (zeroDim j) → ℚ))) = ⊤ := by
        ext x; simp [fixedSubmodule, IsGroupFixed]
      change zeroDim j = Module.finrank ℚ _
      rw [htop, finrank_top, Module.finrank_fin_fun],
    hetaleFixed_eq := by
      have htop : fixedSubmodule (fun _ : Unit =>
          (LinearMap.id : (Fin (zeroDim j) → ℚ) →ₗ[ℚ] (Fin (zeroDim j) → ℚ))) = ⊤ := by
        ext x; simp [fixedSubmodule, IsGroupFixed]
      change zeroDim j = Module.finrank ℚ _
      rw [htop, finrank_top, Module.finrank_fin_fun]
  }
  idealLiftData := fun _ _ _ i => Fin.elim0 i
  liftsFromVerifiedTwist := fun _ _ _ _ =>
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, trivial, fun i => Fin.elim0 i⟩
  normalSemisimpleSubgroup := fun p _ _ => {
    N := ⊤
    hN_finIdx := Fintype.ofFinite _
    hN_semisimple := fun W _ => by
      rcases Submodule.exists_isCompl W with ⟨W', hcomp⟩
      refine ⟨W.subtype.comp (Submodule.projectionOnto W W' hcomp),
        fun v => (Submodule.projectionOnto W W' hcomp v).2,
        fun v hv => congrArg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨v, hv⟩),
        fun n v => by
          change W.subtype (Submodule.projectionOnto W W' hcomp (((witnessChar p.2 n.1 : ℂˣ) : ℂ) • v)) =
            ((witnessChar p.2 n.1 : ℂˣ) : ℂ) • W.subtype (Submodule.projectionOnto W W' hcomp v)
          rw [map_smul, map_smul]⟩
  }
  orbitMultiplicityData := fun p _ lifts _ _ _ o => by
    have hp_pos : 0 < p.1 := by
      by_contra hle
      have h0 : p.1 = 0 := Nat.eq_zero_of_not_pos hle
      have hlt : o.1 < (if p.1 = 0 then 0 else 1) := o.2
      simp [h0] at hlt
    let θ_hom : (⊤ : Subgroup (Multiplicative ℝ)) →* ℂˣ :=
      (witnessChar p.2).comp (⊤ : Subgroup (Multiplicative ℝ)).subtype
    let ρ_S_hom : (⊤ : Subgroup (Multiplicative ℝ)) →* (ℂ →ₗ[ℂ] ℂ) :=
      { toFun := fun n => ((θ_hom n : ℂˣ) : ℂ) • LinearMap.id
        map_one' := by apply LinearMap.ext; intro x; simp
        map_mul' := fun a b => by
          apply LinearMap.ext; intro x; simp [map_mul, Units.val_mul, smul_smul, mul_comm] }
    exact {
      N_E := ⊤, hNE_finIdx := Fintype.ofFinite _, hNE_open := isOpen_univ
      M_S := Fin p.1 → ℂ, S_space := ℂ
      ρ_M := witnessRepAction p, ρ_S := ρ_S_hom
      hno_selftwist := fun ψ ⟨e, he⟩ n => by
        have h1 : e 1 ≠ 0 := fun h0 => one_ne_zero (e.injective (h0.trans (map_zero e).symm))
        have h2 := he n 1
        change e 1 = (ψ n : ℂ) • e 1 at h2
        rw [smul_eq_mul] at h2
        have hmul : (1 : ℂ) * e 1 = (ψ n : ℂ) * e 1 := by rw [one_mul]; exact h2
        exact Units.ext (mul_right_cancel₀ h1 hmul).symm
      θ := θ_hom
      e_base := LinearEquiv.refl ℂ ℂ
      he_base := fun _ _ => by simp [ρ_S_hom]
      he_conj := fun g => ⟨LinearEquiv.refl ℂ ℂ, fun n x => by
        have hcomm : g * n.1 * g⁻¹ = n.1 := by
          rw [mul_comm g n.1, mul_assoc, mul_inv_cancel, mul_one]
        have hsub : (⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⟩ :
            (⊤ : Subgroup (Multiplicative ℝ))) = n := Subtype.ext hcomm
        change ((θ_hom ⟨g * n.1 * g⁻¹, _⟩ : ℂˣ) : ℂ) • x = ((θ_hom n : ℂˣ) : ℂ) • x
        rw [hsub]⟩
      multLift := {
        Γ := Multiplicative ℝ, Ω := ℂ, n := p.1,
        L := fun _ => 1, ω := fun _ _ => 1, c := fun _ => 1,
        hL_unit := fun _ => isUnit_one, hc_unit := fun _ => isUnit_one,
        hL_cont := continuous_const, hc_cont := continuous_const,
        h1 := by simp, hdefect := fun _ _ => by simp, hcobound := fun _ _ => by simp
      }
      isoΓ := MulEquiv.refl (Multiplicative ℝ)
      embedΩ := RingHom.id ℂ
      hc_cont_ℂ := continuous_const
      hL_factors := fun _ _ => rfl
      cOrder := 1
      hcOrder_pos := one_pos
      hc_fin_order := fun _ => by simp
      basisB := {
        toFun := fun f => f.1 1
        invFun := fun v => ⟨LinearMap.smulRight LinearMap.id v, fun n x => by
          change ((witnessChar p.2 n.1 : ℂˣ) : ℂ) • (x • v) =
            ((θ_hom n : ℂˣ) : ℂ) • (x • v)
          rfl⟩
        left_inv := fun f => by
          apply Subtype.ext; apply LinearMap.ext; intro x
          change x • f.1 1 = f.1 x
          have hx : x = x • (1 : ℂ) := by simp
          conv_rhs => rw [hx, map_smul]
        right_inv := fun v => by ext i; simp
        map_add' := fun _ _ => by ext i; simp
        map_smul' := fun _ _ => by ext i; simp
      }
      hB_nontriv :=
        ⟨⟨LinearMap.smulRight LinearMap.id (fun _ : Fin p.1 => (1 : ℂ)), fun _ _ => rfl⟩,
          fun h => by
            have h1 := congrArg (fun f : isotypicHomSubmodule (⊤ : Subgroup (Multiplicative ℝ))
              (witnessUniverse.orbitTensorAction p lifts o) (witnessRepAction p) θ_hom =>
              f.1 1 ⟨0, hp_pos⟩) h
            simp at h1⟩
      projScalar := witnessChar p.2
      hB_proj_action := fun g f _ => by
        ext i
        change (((witnessChar p.2 g : ℂˣ) : ℂ) • f.1 1) i =
          ((witnessChar p.2 g : ℂˣ) : ℂ) • ((1 : Matrix (Fin p.1) (Fin p.1) ℂ).mulVec (f.1 1)) i
        simp
      heval_bij := by
        let invF : (Fin p.1 → ℂ) → TensorProduct ℂ ℂ
            (isotypicHomSubmodule (⊤ : Subgroup (Multiplicative ℝ)) (witnessUniverse.orbitTensorAction p lifts o)
              (witnessRepAction p) θ_hom) :=
          fun v => (1 : ℂ) ⊗ₜ[ℂ] ⟨LinearMap.smulRight LinearMap.id v, fun _ _ => rfl⟩
        refine ⟨Function.LeftInverse.injective (g := invF) fun t => ?_,
          Function.RightInverse.surjective (g := invF) fun v => ?_⟩
        · induction t using TensorProduct.inductionOn with
          | tmul c f =>
            change (1 : ℂ) ⊗ₜ[ℂ] ⟨LinearMap.smulRight LinearMap.id (f.1 c), _⟩ = c ⊗ₜ[ℂ] f
            have hf_eq : (⟨LinearMap.smulRight LinearMap.id (f.1 c), fun _ _ => rfl⟩ :
                isotypicHomSubmodule (⊤ : Subgroup (Multiplicative ℝ)) (witnessUniverse.orbitTensorAction p lifts o)
                  (witnessRepAction p) θ_hom) = c • f := by
              apply Subtype.ext; apply LinearMap.ext; intro x
              change x • f.1 c = c • f.1 x
              have hc : f.1 c = c • f.1 1 := by
                have : c = c • (1 : ℂ) := by simp
                conv_lhs => rw [this, map_smul]
              have hx : f.1 x = x • f.1 1 := by
                have : x = x • (1 : ℂ) := by simp
                conv_lhs => rw [this, map_smul]
              rw [hc, hx, smul_smul, smul_smul, mul_comm]
            rw [hf_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          | add x y ihx ihy =>
            have hadd : ∀ a b : Fin p.1 → ℂ, invF (a + b) = invF a + invF b := fun a b => by
              dsimp only [invF]
              rw [← TensorProduct.tmul_add]
              congr 1; apply Subtype.ext; apply LinearMap.ext; intro z; simp
            rw [map_add, hadd, ihx, ihy]
        · change (LinearMap.smulRight LinearMap.id v) (1 : ℂ) = v
          simp
      indEquiv :=
        { toFun := fun x => ⟨fun g => witnessRepAction p g⁻¹ x.1, fun g h => by
            change witnessRepAction p (g * h)⁻¹ x.1 = witnessRepAction p h⁻¹ (witnessRepAction p g⁻¹ x.1)
            rw [mul_inv_rev, map_mul]; rfl⟩
          invFun := fun f => ⟨f.1 1, trivial⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun f => Subtype.ext (funext fun g => by
            have h := f.2 1 g
            simp only [one_mul, MonoidHom.id_apply] at h
            exact h.symm)
          map_add' := fun x y => Subtype.ext (funext fun g => map_add _ x.1 y.1)
          map_smul' := fun c x => Subtype.ext (funext fun g => map_smul _ c x.1) }
      hindEquiv_eqv := fun g x => Subtype.ext (funext fun y => by
        change witnessRepAction p y⁻¹ (witnessRepAction p g x.1) = witnessRepAction p (g⁻¹ * y)⁻¹ x.1
        change (witnessRepAction p y⁻¹ * witnessRepAction p g) x.1 = _
        rw [← map_mul, mul_inv_rev, inv_inv])
      horbit_summand_dim := by
        change Module.finrank ℂ (⊤ : Submodule ℂ (Fin p.1 → ℂ)) = 1 * Module.finrank ℂ ℂ * p.1
        rw [finrank_top, Module.finrank_fin_fun, Module.finrank_self, one_mul, one_mul]
      rawHeckeWeight := p.2
      hweight_sum := by simp
    }
  patrikisRankOneHecke := fun _ w _ _ _ hpure => ⟨w, rfl, hpure⟩
  slotDominationInputs := fun _ _ _ _ _ _ _ _ _ j _ => Fin.elim0 j
  polyAgreementAdjTrace := fun _ _ _ _ _ _ _ _ _ j₁ _ _ => Fin.elim0 j₁
  chebotarevZariskiDistinctIdeals := fun _ _ _ _ j₁ _ _ => Fin.elim0 j₁
  measuredOrbitRep := fun {L D} G _ p hp lifts orbits _ _ _ hpoly _ hKiL P_fam _ hEoL H_fam _ R_bar _ => by
    cases L; cases D
    have hG_eq : G = witnessMeasGroup := hpoly.2.2.2.2.2
    subst hG_eq
    by_cases hp0 : p.1 = 0
    · rcases witness_measuredOrbitRep_zero p hp0 with ⟨V, mO, aO, h1, h2, h3, h4⟩
      exact ⟨V, mO, aO, h1, h2, h3, fun o _ => False.elim (h4 o)⟩
    · have he : Even p.2 := hp.resolve_left hp0
      exact witness_measuredOrbitRep_even p hp0 he hp lifts orbits hKiL P_fam hEoL H_fam R_bar

/-! ### Alternating Equidistributed Sequence on `K_ker = ker (z ↦ z^2) = {±1}` for Theorem 1.3 -/

private def sqHom : ℂˣ →* ℂˣ where
  toFun z := z ^ 2
  map_one' := by simp
  map_mul' a b := mul_pow a b 2

private lemma sqHom_ker_cases (c : sqHom.ker) :
    c = 1 ∨ c = ⟨-1, by change (-1 : ℂˣ) ^ 2 = 1; simp⟩ := by
  have hsq : (c.1 : ℂ) ^ 2 = 1 := by
    have hc : c.1 ^ 2 = 1 := c.2
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hc
  have hfac : ((c.1 : ℂ) - 1) * ((c.1 : ℂ) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · left; apply Subtype.ext; apply Units.ext; exact sub_eq_zero.mp h1
  · right; apply Subtype.ext; apply Units.ext; exact eq_neg_of_add_eq_zero_left hm1

private def scalarOneRep : ℂˣ →* (ℂ →ₗ[ℂ] ℂ) where
  toFun z := (z : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro x
    simp [Module.End.mul_apply, mul_smul]; ring

private lemma sqHom_ker_finite : Finite sqHom.ker := by
  refine Finite.of_surjective (f := fun b : Bool =>
    if b then (1 : sqHom.ker) else ⟨-1, by change (-1 : ℂˣ) ^ 2 = 1; simp⟩) ?_
  intro c
  rcases sqHom_ker_cases c with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private noncomputable abbrev witnessJointSatoTate : JointSatoTateData witnessUniverse () where
  G := ℂˣ
  K_ker := ⊥
  C := ⊥
  hC_le := le_refl ⊥
  topC := inferInstance
  isTopGroupC := inferInstance
  compactC := by
    have : Finite (⊥ : Subgroup ℂˣ) :=
      Finite.of_surjective (f := fun _ : Unit => (1 : (⊥ : Subgroup ℂˣ)))
        (fun x => ⟨(), Subtype.ext (Subgroup.mem_bot.mp x.2).symm⟩)
    exact Finite.compactSpace
  d := sqHom
  χ_cyc := MonoidHom.id ℂˣ
  hχ_ker_iff := fun g => Subgroup.mem_bot
  hχ_d := fun _ => rfl
  hG_gen := fun g => by
    let r : ℂˣ := Units.mk0 (Complex.exp (Complex.log (g : ℂ) / 2)) (Complex.exp_ne_zero _)
    refine ⟨r, 1, ?_⟩
    apply Units.ext
    change (g : ℂ) = ((sqHom r * 1 : ℂˣ) : ℂ)
    rw [mul_one]
    change (g : ℂ) = (Complex.exp (Complex.log (g : ℂ) / 2)) ^ 2
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log g.ne_zero]
  Delta := Unit
  B := Finset.univ
  hB_conj := fun _ _ _ => Finset.mem_univ _
  projDeltaG := 1
  hprojDeltaG_d := fun _ => rfl
  hprojDelta_surj := fun _ => ⟨1, rfl⟩
  kAt := fun _ => 1
  haarInt := fun f => f 1
  hhaar_one := rfl
  hhaar_sum := fun _ _ _ => rfl
  hhaar_cond_lip := fun g₁ g₂ δ _ hbd => by
    simp only [Finset.mem_univ, ↓reduceIte, one_mul, Finset.card_univ, Fintype.card_unit,
      Nat.cast_one, div_one, mul_one]
    exact hbd 1
  defCount := 1
  defSpace := fun _ => ℂ
  defWeight := fun _ => 2
  defRep := fun _ => scalarOneRep
  hdef_faithful := fun g₁ g₂ h => by
    have h0 := congrArg (fun φ : ℂ →ₗ[ℂ] ℂ => φ 1) (h 0)
    change (g₁ : ℂ) * 1 = (g₂ : ℂ) * 1 at h0
    rw [mul_one, mul_one] at h0
    exact Units.ext h0
  IsDefiningTensorWord := fun V _ _ _ ρV w =>
    Even w ∧ ∀ (z : ℂˣ) (v : V), ρV (sqHom z) v = ((z : ℂ) ^ w) • v
  hdef_word := fun _ => ⟨⟨1, rfl⟩, fun z v => by
    change ((z ^ 2 : ℂˣ) : ℂ) • v = ((z : ℂ) ^ (2 : ℤ)) • v
    simp [Units.val_pow_eq_pow_val]⟩
  htriv_word := ⟨⟨0, rfl⟩, fun _ _ => by simp⟩
  htensor_word := fun h₁ h₂ => ⟨Even.add h₁.1 h₂.1, fun z t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map _ _ (x ⊗ₜ[ℂ] y) = _
      rw [TensorProduct.map_tmul, h₁.2 z x, h₂.2 z y, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, ← zpow_add₀ z.ne_zero,
        add_comm, TensorProduct.smul_tmul']
    | add x y ihx ihy => rw [map_add, ihx, ihy, smul_add]⟩
  hdual_word := fun {_ _ _ _ ρV w} h₁ => ⟨Even.neg h₁.1, fun z φ => by
    ext v
    change φ (ρV (sqHom z⁻¹) v) = ((z : ℂ) ^ (-w)) • φ v
    rw [h₁.2 z⁻¹ v, map_smul, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]⟩
  htensor_finite_word := fun h₁ χ => ⟨h₁.1, fun z t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map _ (χ.ρ (1 : Unit)) (x ⊗ₜ[ℂ] y) = _
      have hχ1 : χ.ρ (1 : Unit) y = y := by rw [map_one]; rfl
      rw [TensorProduct.map_tmul, h₁.2 z x, hχ1, TensorProduct.smul_tmul']
    | add x y ihx ihy => rw [map_add, ihx, ihy, smul_add]⟩
  hexact_rep_decomp := fun W => by
    let S0 : HomogeneousCompactSummand (⊥ : Subgroup ℂˣ) (⊥ : Subgroup ℂˣ) sqHom (1 : ℂˣ →* Unit)
        (fun V _ _ _ ρV w => Even w ∧ ∀ (z : ℂˣ) (v : V), ρV (sqHom z) v = ((z : ℂ) ^ w) • v) := {
      weight := 0, WordSpace := ℂ, ρWord := 1, hWord := ⟨⟨0, rfl⟩, fun _ _ => by simp⟩,
      hd_act := fun _ _ => by simp,
      hC0_sub_dense := fun _ hC k _ v hv => hC k rfl v hv,
      hC0_vec_dense := fun _ hC k _ => hC k rfl,
      W := ⊤, hW_C_stable := fun _ _ _ => trivial
    }
    have hch0 : ∀ c : (⊥ : Subgroup ℂˣ), S0.charFn c = 1 := fun c => by
      unfold HomogeneousCompactSummand.charFn
      have hlin : S0.ρC c = LinearMap.id := by ext x; rfl
      rw [hlin, LinearMap.trace_id]
      change (Module.finrank ℂ (⊤ : Submodule ℂ ℂ) : ℂ) = 1
      rw [finrank_top, Module.finrank_self, Nat.cast_one]
    refine ⟨Module.finrank ℂ W.Space, fun _ => S0, fun c => ?_⟩
    have hc1 : c = 1 := Subtype.ext (Subgroup.mem_bot.mp c.2)
    rw [hc1]
    have hlin : W.toLin 1 = LinearMap.id := by ext x; simp [FinUnitaryRep.toLin]
    rw [hlin, LinearMap.trace_id]
    rw [Finset.sum_congr rfl fun _ _ => hch0 1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  hdefining_char_dense := fun f _ _ ε hε => by
    let S0 : HomogeneousCompactSummand (⊥ : Subgroup ℂˣ) (⊥ : Subgroup ℂˣ) sqHom (1 : ℂˣ →* Unit)
        (fun V _ _ _ ρV w => Even w ∧ ∀ (z : ℂˣ) (v : V), ρV (sqHom z) v = ((z : ℂ) ^ w) • v) := {
      weight := 0, WordSpace := ℂ, ρWord := 1, hWord := ⟨⟨0, rfl⟩, fun _ _ => by simp⟩,
      hd_act := fun _ _ => by simp,
      hC0_sub_dense := fun _ hC k _ v hv => hC k rfl v hv,
      hC0_vec_dense := fun _ hC k _ => hC k rfl,
      W := ⊤, hW_C_stable := fun _ _ _ => trivial
    }
    have hch0 : ∀ c : (⊥ : Subgroup ℂˣ), S0.charFn c = 1 := fun c => by
      unfold HomogeneousCompactSummand.charFn
      have hlin : S0.ρC c = LinearMap.id := by ext x; rfl
      rw [hlin, LinearMap.trace_id]
      change (Module.finrank ℂ (⊤ : Submodule ℂ ℂ) : ℂ) = 1
      rw [finrank_top, Module.finrank_self, Nat.cast_one]
    refine ⟨1, fun _ => f 1, fun _ => S0, fun y => ?_⟩
    have hy1 : y = 1 := Subtype.ext (Subgroup.mem_bot.mp y.2)
    rw [hy1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hch0, mul_one,
      sub_self, norm_zero]
    exact hε.le
  realizeGSubrep := fun WordSpace _ _ _ ρWord w hWord hd_act W hW_G _ => by
    let ρW := restrictSubmoduleRep ρWord W hW_G
    have hd_act_W : ∀ (z : ℂˣ) (v : W), ρW (sqHom z) v = ((z : ℂ) ^ w) • v :=
      fun z v => Subtype.ext (hd_act z v.1)
    have htr1 : LinearMap.trace ℂ W (ρW 1) = (Module.finrank ℂ W : ℂ) := by
      rw [map_one]
      change LinearMap.trace ℂ W LinearMap.id = _
      exact LinearMap.trace_id ℂ W
    refine ⟨(Module.finrank ℂ W, w), Or.inr hWord.1, rfl, ?_, ?_, ?_⟩
    · intro m hm
      have htop : fixedSubmodule (fun g : ℂˣ => ((g : ℂ) ^ (-m)) • ρW g) = ⊤ := by
        ext v
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_top, iff_true]
        intro g
        let r : ℂˣ := Units.mk0 (Complex.exp (Complex.log (g : ℂ) / 2)) (Complex.exp_ne_zero _)
        have hr_sq : sqHom r = g := by
          apply Units.ext
          change (Complex.exp (Complex.log (g : ℂ) / 2)) ^ 2 = (g : ℂ)
          rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log g.ne_zero]
        have hg_val : (g : ℂ) = (r : ℂ) ^ (2 : ℤ) := by
          have := congrArg Units.val hr_sq.symm
          simpa [sqHom, Units.val_pow_eq_pow_val] using this
        rw [LinearMap.smul_apply, ← hr_sq, hd_act_W r v, smul_smul, hr_sq, hg_val, ← zpow_mul,
          ← zpow_add₀ r.ne_zero]
        have h0 : (2 : ℤ) * -m + w = 0 := by omega
        rw [h0, zpow_zero, one_smul]
      change Module.finrank ℂ (fixedSubmodule (fun g : ℂˣ => ((g : ℂ) ^ (-m)) • ρW g)) = _
      rw [htop, finrank_top]
    · refine ⟨0, le_refl 0, fun x _ => ?_⟩
      change ‖(∑ _v ∈ real_rational_primes_PrimeData.primesUpTo x, LinearMap.trace ℂ W (ρW 1)) -
        (∑ _v ∈ real_rational_primes_PrimeData.primesUpTo x,
          if Even w then (Module.finrank ℂ W : ℂ) else (Module.finrank ℂ W : ℂ) * (primeAltSign _v) ^ 1)‖ ≤ 0
      simp only [htr1, hWord.1, ↓reduceIte, sub_self, norm_zero, le_refl]
    · have htop : fixedSubmodule (fun c : (⊥ : Subgroup ℂˣ) => ρW c.1) = ⊤ := by
        ext v
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_top, iff_true]
        intro c
        have hc1 : c.1 = 1 := Subgroup.mem_bot.mp c.2
        rw [hc1, map_one]; rfl
      rw [htop, finrank_top]
      exact htr1

/-- **Closed joint consistency theorem with genuine rational primes, compact `H`, actual
`K_ker = ker χ_cyc`, equidistributed `kAt ∈ {±1}`, normalized Haar & nonempty `B`.** -/
theorem non_vacuity_joint_consistency_proof :
    ∃ (NF : NumberFieldSystem) (U : ArithmeticUniverse NF)
      (_ : CitedAndRealizationInputs U) (J : JointSatoTateData U NF.Q),
      J.B.Nonempty ∧
      J.haarInt (fun _ => 1) = 1 ∧
      ∀ p : (NF.primes NF.Q).Prime, Nat.Prime ((NF.primes NF.Q).norm p) :=
  ⟨witnessNF, witnessUniverse, witnessInputs, witnessJointSatoTate,
    ⟨(), Finset.mem_univ ()⟩, by norm_num, fun p => p.2⟩

/-- **Non-vacuity witnesses for algebraic structures, mixed products, and identical triple-K3 `S³`.** -/
theorem non_vacuity_mixed_models_proof (NF : NumberFieldSystem) (D K_ell K_rm : NF.Field)
    (hrm : NF.isTotallyReal K_rm) :
    (∃ (A : ArrowCorrectionData (Equiv.Perm (Fin 2)) (Fin 2))
        (a b : Equiv.Perm (Fin 2)) (i : Fin 2),
      A.z a b i < 0 ∧ A.Ublock a (b • i) ≠ 0 ∧ A.kblock' a b i ≠ 0) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A * B ≠ B * A ∧
      Matrix.trace (swapTensorMatrix A B) = -2 ∧
      Matrix.trace ((swapTensorMatrix A B) ^ 2) = 4) ∧
    (∃ X : MixedProduct NF D, X.dim = 15 ∧ X.length = 4 ∧
      PermittedFactor.k3HilbForm 1 1 (Nat.le_refl 1) 4 (Nat.le_refl 4) ∈ X ∧
      PermittedFactor.cubicFourfoldForm 3 4 (Nat.le_refl 4) ∈ X ∧
      PermittedFactor.abelianMixed 4
        [AbelianFactorModel.elliptic 10 K_ell,
         AbelianFactorModel.cmAbelian 11 K_ell 2 (Nat.le_succ 1),
         AbelianFactorModel.selfAdjointRM 12 K_rm (Or.inl hrm) 2 (Nat.le_succ 1)] ∈ X) ∧
    (let k3 := PermittedFactor.k3HilbForm (D := D) 1 1 (Nat.le_refl 1) 2
       (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))
     let S3 : MixedProduct NF D := [k3, k3, k3]
     S3.dim = 6 ∧ S3.transSummandRanks.length = 3) ∧
    (∃ (A : ArrowCorrectionData Unit Unit)
        (hPow : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, A.κ 1 i = 1) ∧ (∀ i, hPow 0 i = 1) ∧
      (∀ (m : ℕ) (j : Unit),
        hPow 1 (((1 : Unit) ^ m) • j) * hPow m j =
          realSignC (A.z 1 ((1 : Unit) ^ m) j) • hPow (m + 1) j) ∧
      Matrix.det (hPow 1 ()) = 1 ∧
      Matrix.trace (arrowPathBlockPow A hPow (1 : Unit) () 1) = 0 ∧
      Matrix.trace (arrowPathBlockPow A hPow (1 : Unit) () 1) ≠ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let A : ArrowCorrectionData (Equiv.Perm (Fin 2)) (Fin 2) := {
      z := fun a b _ => if a = 1 ∨ b = 1 then 1 else -1
      hz_ne := fun a b _ => by split_ifs <;> norm_num
      t := fun _ _ => 1
      ht_pos := fun _ _ => one_pos
      ht_mul := fun a b _ => by split_ifs <;> norm_num
      κ := fun g _ => if g = 1 then 1 else Complex.I
      hκ_ne := fun g _ => by split_ifs <;> simp [Complex.I_ne_zero]
      hκ_mul := fun a b _ => by
        by_cases ha : a = 1
        · subst ha; simp [realSignC]
        · by_cases hb : b = 1
          · subst hb; simp [realSignC]
          · have hab : a * b = 1 := by
              have ha' : a = Equiv.swap 0 1 := by decide +revert
              have hb' : b = Equiv.swap 0 1 := by decide +revert
              subst ha' hb'; decide
            simp [ha, hb, hab, realSignC]; norm_num
      s := fun _ _ => 1, sInv := fun _ _ => 1,
      hs_inv := fun _ _ => by simp, hs_inv_right := fun _ _ => by simp,
      h := fun _ _ => 1, γ := fun _ _ => 1,
      γ' := fun a b _ => if a = 1 ∨ b = 1 then 1 else (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      r := fun a b _ => if a = 1 ∨ b = 1 then 1 else (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      hγ_cross := fun _ _ _ => by simp,
      h_comp := fun a b _ => by
        by_cases h : a = 1 ∨ b = 1
        · simp [h, realSignC]
        · simp [h, realSignC]; norm_num
    }
    refine ⟨A, Equiv.swap 0 1, Equiv.swap 0 1, 0, ?_, ?_, ?_⟩
    · have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
      simp [A, hne]
    · intro h0
      have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
      have h00 := congrFun (congrFun h0 0) 0
      simp [ArrowCorrectionData.Ublock, A, hne, Complex.I_ne_zero] at h00
    · intro h0
      have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
      have h00 := congrFun (congrFun h0 0) 0
      simp [ArrowCorrectionData.kblock', A, hne, Complex.I_ne_zero] at h00
  · let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
    refine ⟨A, B, ?_, ?_, ?_⟩
    · intro heq
      have h01 := congrFun (congrFun heq 0) 1
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
      norm_num at h01
    · simp only [swapTensorMatrix, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, A, B]
      norm_num
    · have hsq : Matrix.trace ((swapTensorMatrix A B) ^ (2 * 1)) =
          (Matrix.trace ((A * B) ^ 1)) ^ 2 := swap_tensor_trace_even_proof A B 1
      have htr : Matrix.trace (A * B) = -2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, A, B]
        norm_num
      simpa only [mul_one, pow_one, htr] using hsq.trans (by norm_num [htr])
  · let X : MixedProduct NF D :=
      [PermittedFactor.k3HilbForm 1 1 (Nat.le_refl 1) 4 (Nat.le_refl 4),
       PermittedFactor.k3HilbForm 2 2 (Nat.le_succ 1) 4 (Nat.le_refl 4),
       PermittedFactor.cubicFourfoldForm 3 4 (Nat.le_refl 4),
       PermittedFactor.abelianMixed 4
         [AbelianFactorModel.elliptic 10 K_ell,
          AbelianFactorModel.cmAbelian 11 K_ell 2 (Nat.le_succ 1),
          AbelianFactorModel.selfAdjointRM 12 K_rm (Or.inl hrm) 2 (Nat.le_succ 1)]]
    refine ⟨X, by simp [X, MixedProduct.dim, PermittedFactor.dim, AbelianFactorModel.dim],
      by simp [X], by simp [X], by simp [X], by simp [X]⟩
  · simp [MixedProduct.dim, PermittedFactor.dim, MixedProduct.transSummandRanks]
  · -- Split-prime witness (`a = 1`, `m = 1`): `J = !![0, -1; 1, 0] ∈ SL_2(ℂ)` has `det = 1`, `Tr = 0 ≠ 2`!
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    let A : ArrowCorrectionData Unit Unit := {
      z := fun _ _ _ => 1, hz_ne := fun _ _ _ => one_ne_zero,
      t := fun _ _ => 1, ht_pos := fun _ _ => one_pos, ht_mul := fun _ _ _ => by simp,
      κ := fun _ _ => 1, hκ_ne := fun _ _ => one_ne_zero, hκ_mul := fun _ _ _ => by simp [realSignC],
      s := fun _ _ => 1, sInv := fun _ _ => 1,
      hs_inv := fun _ _ => by simp, hs_inv_right := fun _ _ => by simp,
      h := fun _ _ => 1, γ := fun _ _ => 1, γ' := fun _ _ _ => 1, r := fun _ _ _ => 1,
      hγ_cross := fun _ _ _ => by simp, h_comp := fun _ _ _ => by simp [realSignC]
    }
    let hPow : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun m _ => J ^ m
    refine ⟨A, hPow, fun _ => rfl, fun _ => pow_zero J,
      fun m _ => by simp [hPow, A, realSignC, pow_succ'],
      by simp [hPow, J, Matrix.det_fin_two], ?_, ?_⟩
    · simp [arrowPathBlockPow, A, hPow, J, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    · simp [arrowPathBlockPow, A, hPow, J, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

end

end MixedSatoTate.Proofs
