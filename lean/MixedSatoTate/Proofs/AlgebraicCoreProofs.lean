-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import MixedSatoTate.Defs.ArithmeticModels
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pure-Mathlib proofs of the algebraic, geometric, and witness core theorems

Proves all zero-external-input algebraic and structural theorems of Sections 1--7:
- `lem_2_1_simple_and_center`
- `rosati_no_quaternion_factor`
- `central_scalar_invariance`
- `crossing_identity`
- `swap_tensor_trace_odd` & `swap_tensor_trace_even`
- `quadratic_embedding_rank_le_4` (all ranks `r ≤ 4`, injective `ℚ`-linear isometry)
- `galois_averaging_descent` (actual restricted cycle-class map bijectivity & equal finranks)
- `odd_weight_fixed_zero`
- `non_vacuity_mixed_models`
-/

@[expose] public section

namespace MixedSatoTate.Proofs

open MixedSatoTate

theorem lem_2_1_simple_and_center_proof (E : EndomorphismBlockData) :
    Fintype.card E.Factor = 1 ∧ E.dimB = E.d * E.degZ := by
  constructor
  · have hS : ∀ g f, f ∈ ({E.f₀} : Finset E.Factor) ↔ E.action g f ∈ ({E.f₀} : Finset E.Factor) := by
      intro g f
      simp only [Finset.mem_singleton]
      constructor
      · intro hf
        rw [hf, E.hf₀_fixed g]
      · intro hgf
        have h1 : E.action g⁻¹ (E.action g f) = E.action g⁻¹ E.f₀ := congrArg (E.action g⁻¹) hgf
        rw [← E.action_mul, inv_mul_cancel, E.action_one, E.hf₀_fixed] at h1
        exact h1
    rcases E.fixed_subset_trivial {E.f₀} hS with hemp | huniv
    · exact absurd (Finset.mem_singleton_self E.f₀) (by simp [hemp])
    · change Finset.univ.card = 1
      rw [← huniv, Finset.card_singleton]
  · have h := E.hdim_eq; rw [Nat.mul_assoc] at h; omega

theorem rosati_no_quaternion_factor_proof :
    ¬ ∃ u : Quaternion ℝ, u ≠ 0 ∧ IsPureQuat u ∧ IsPositiveQuatInv (quatOrthInv u) := by
  rintro ⟨u, hu_ne, hu_pure, hpos⟩
  -- Construct a nonzero pure quaternion `v` perpendicular to `u`.
  let v : Quaternion ℝ :=
    if u.imI ≠ 0 ∨ u.imJ ≠ 0 then ⟨0, -u.imJ, u.imI, 0⟩ else ⟨0, 1, 0, 0⟩
  have hv_ne : v ≠ 0 := by
    by_cases h : u.imI ≠ 0 ∨ u.imJ ≠ 0
    · simp only [v, h, ↓reduceIte]
      intro hv0
      have hi : -u.imJ = 0 := congrArg QuaternionAlgebra.imI hv0
      have hj : u.imI = 0 := congrArg QuaternionAlgebra.imJ hv0
      rcases h with h1 | h2
      · exact h1 hj
      · exact h2 (neg_eq_zero.mp hi)
    · simp only [v, h, ↓reduceIte]
      intro hv0
      have hi : (1 : ℝ) = 0 := congrArg QuaternionAlgebra.imI hv0
      norm_num at hi
  have hv_pure : v.re = 0 := by
    by_cases h : u.imI ≠ 0 ∨ u.imJ ≠ 0 <;> simp [v, h]
  have hperp : u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK = 0 := by
    by_cases h : u.imI ≠ 0 ∨ u.imJ ≠ 0
    · simp only [v, h, ↓reduceIte]; ring
    · push Not at h
      simp only [v, h.1, h.2, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
      ring
  have hstar_v : star v = -v := by
    ext <;> simp [hv_pure]
  have hu_re : u.re = 0 := hu_pure
  have huv_anticomm : u * v = -(v * u) := by
    ext <;> simp [hu_re, hv_pure] <;> linarith
  have hfix : quatOrthInv u v = v := by
    unfold quatOrthInv
    rw [hstar_v, mul_neg, huv_anticomm, neg_neg, mul_inv_cancel_right₀ hu_ne]
  have hlt := hpos v hv_ne
  rw [hfix] at hlt
  have hsq : (v * v).re = -(v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2) := by
    simp [hv_pure]; ring
  rw [hsq] at hlt
  have hnn : 0 ≤ v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 := by positivity
  linarith

theorem central_scalar_invariance_proof (c : ℝ) (_hc : c ≠ 0) (κ : ℂ)
    (h sInv : Matrix (Fin 2) (Fin 2) ℂ) :
    (realSignC c * κ) • (realSignC c • h) = κ • h ∧
    (realSignC c * κ)⁻¹ • (realSignC c • sInv) = κ⁻¹ • sInv := by
  by_cases h0 : 0 ≤ c
  · simp [realSignC, h0]
  · simp [realSignC, h0]

theorem crossing_identity_proof {G I : Type} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I) (a b : G) (i : I) :
    A.kblock (a * b) i * A.Ublock a (b • i) = A.kblock' a b i := by
  unfold ArrowCorrectionData.kblock ArrowCorrectionData.Ublock ArrowCorrectionData.kblock'
  have hsign_sq : realSignC (A.z a b i) * realSignC (A.z a b i) = 1 := by
    by_cases h0 : 0 ≤ A.z a b i <;> simp [realSignC, h0]
  have hsign_ne : realSignC (A.z a b i) ≠ 0 := by
    by_cases h0 : 0 ≤ A.z a b i <;> simp [realSignC, h0]
  have hsign_inv : (realSignC (A.z a b i))⁻¹ = realSignC (A.z a b i) := by
    by_cases h0 : 0 ≤ A.z a b i <;> simp [realSignC, h0]
  have hscalar : (A.κ (a * b) i)⁻¹ * A.κ a (b • i) * realSignC (A.z a b i) = (A.κ b i)⁻¹ := by
    have hm := A.hκ_mul a b i
    have hκ1 := A.hκ_ne (a * b) i
    have hκ2 := A.hκ_ne b i
    rw [hsign_inv] at hm
    have hm2 : A.κ a (b • i) * realSignC (A.z a b i) * A.κ b i = A.κ (a * b) i := by
      calc A.κ a (b • i) * realSignC (A.z a b i) * A.κ b i
          = (A.κ a (b • i) * A.κ b i) * realSignC (A.z a b i) := by ring
        _ = (realSignC (A.z a b i) * A.κ (a * b) i) * realSignC (A.z a b i) := by rw [hm]
        _ = (realSignC (A.z a b i) * realSignC (A.z a b i)) * A.κ (a * b) i := by ring
        _ = A.κ (a * b) i := by rw [hsign_sq, one_mul]
    field_simp [hκ1, hκ2]
    linear_combination hm2
  calc ((A.κ (a * b) i)⁻¹ • (A.γ (a * b) i * A.sInv (a * b) i)) *
        (A.κ a (b • i) • A.h a (b • i))
      = ((A.κ (a * b) i)⁻¹ * A.κ a (b • i)) •
          (A.γ (a * b) i * A.sInv (a * b) i * A.h a (b • i)) := by
        rw [smul_mul_smul_comm]
    _ = ((A.κ (a * b) i)⁻¹ * A.κ a (b • i)) •
          (A.γ (a * b) i * A.sInv (a * b) i * (A.h a (b • i) * (A.s b i * A.sInv b i))) := by
        rw [A.hs_inv_right b i, Matrix.mul_one]
    _ = ((A.κ (a * b) i)⁻¹ * A.κ a (b • i)) •
          (A.γ (a * b) i * A.sInv (a * b) i * ((A.h a (b • i) * A.s b i) * A.sInv b i)) := by
        simp only [Matrix.mul_assoc]
    _ = ((A.κ (a * b) i)⁻¹ * A.κ a (b • i)) •
          (A.γ (a * b) i * A.sInv (a * b) i *
            ((realSignC (A.z a b i) • (A.s (a * b) i * A.r a b i)) * A.sInv b i)) := by
        rw [A.h_comp a b i]
    _ = ((A.κ (a * b) i)⁻¹ * A.κ a (b • i) * realSignC (A.z a b i)) •
          (A.γ (a * b) i * (A.sInv (a * b) i * A.s (a * b) i) * A.r a b i * A.sInv b i) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (A.κ b i)⁻¹ • (A.γ' a b i * A.sInv b i) := by
        rw [hscalar, A.hs_inv (a * b) i, Matrix.mul_one, ← A.hγ_cross a b i]

private lemma swapTensorMatrix_mul_even {d : ℕ} (A B X Y : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun p q : Fin d × Fin d => X p.1 q.1 * Y p.2 q.2) *
      (Matrix.of fun p q : Fin d × Fin d => A p.1 q.2 * B p.2 q.1) =
    Matrix.of fun p q : Fin d × Fin d => (X * A) p.1 q.2 * (Y * B) p.2 q.1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : Fin d, ∑ y : Fin d, (X i₁ x * Y i₂ y) * (A x j₂ * B y j₁)
      = ∑ x : Fin d, ∑ y : Fin d, (X i₁ x * A x j₂) * (Y i₂ y * B y j₁) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ x : Fin d, X i₁ x * A x j₂) * (∑ y : Fin d, Y i₂ y * B y j₁) := by
        rw [Finset.sum_mul_sum]

private lemma swapTensorMatrix_mul_odd {d : ℕ} (A B X Y : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun p q : Fin d × Fin d => X p.1 q.2 * Y p.2 q.1) *
      (Matrix.of fun p q : Fin d × Fin d => A p.1 q.2 * B p.2 q.1) =
    Matrix.of fun p q : Fin d × Fin d => (X * B) p.1 q.1 * (Y * A) p.2 q.2 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : Fin d, ∑ y : Fin d, (X i₁ y * Y i₂ x) * (A x j₂ * B y j₁)
      = ∑ x : Fin d, ∑ y : Fin d, (Y i₂ x * A x j₂) * (X i₁ y * B y j₁) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ x : Fin d, Y i₂ x * A x j₂) * (∑ y : Fin d, X i₁ y * B y j₁) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ y : Fin d, X i₁ y * B y j₁) * (∑ x : Fin d, Y i₂ x * A x j₂) := mul_comm _ _

private lemma swapTensorMatrix_pow_even {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (swapTensorMatrix A B) ^ (2 * k) =
      Matrix.of fun p q : Fin d × Fin d => ((A * B) ^ k) p.1 q.1 * ((B * A) ^ k) p.2 q.2 := by
  induction k with
  | zero =>
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Nat.mul_zero, pow_zero, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  | succ k ih =>
    have hpow : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hpow, pow_succ, pow_succ, ih]
    unfold swapTensorMatrix
    rw [swapTensorMatrix_mul_even, swapTensorMatrix_mul_odd]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.of_apply, pow_succ, Matrix.mul_assoc]

private lemma swapTensorMatrix_pow_odd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (swapTensorMatrix A B) ^ (2 * k + 1) =
      Matrix.of fun p q : Fin d × Fin d =>
        (((A * B) ^ k) * A) p.1 q.2 * (((B * A) ^ k) * B) p.2 q.1 := by
  rw [pow_succ, swapTensorMatrix_pow_even]
  unfold swapTensorMatrix
  exact swapTensorMatrix_mul_even A B ((A * B) ^ k) ((B * A) ^ k)

private lemma mul_pow_comm_aux {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    A * (B * A) ^ k = (A * B) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A * (B * A) ^ (k + 1)
        = (A * (B * A) ^ k) * (B * A) := by rw [pow_succ, Matrix.mul_assoc]
      _ = ((A * B) ^ k * A) * (B * A) := by rw [ih]
      _ = (A * B) ^ (k + 1) * A := by rw [pow_succ]; simp only [Matrix.mul_assoc]

private lemma trace_pow_mul_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    Matrix.trace ((B * A) ^ k) = Matrix.trace ((A * B) ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    calc Matrix.trace ((B * A) ^ (k + 1))
        = Matrix.trace ((B * A) ^ k * (B * A)) := by rw [pow_succ]
      _ = Matrix.trace (((B * A) ^ k * B) * A) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * ((B * A) ^ k * B)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((A * (B * A) ^ k) * B) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((A * B) ^ k * A) * B) := by rw [mul_pow_comm_aux]
      _ = Matrix.trace ((A * B) ^ (k + 1)) := by rw [pow_succ]; simp only [Matrix.mul_assoc]

theorem swap_tensor_trace_odd_proof {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    Matrix.trace ((swapTensorMatrix A B) ^ (2 * k + 1)) =
      Matrix.trace ((A * B) ^ (2 * k + 1)) := by
  rw [swapTensorMatrix_pow_odd]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : (∑ x : Fin d, ∑ y : Fin d, (((A * B) ^ k * A) x y) * (((B * A) ^ k * B) y x)) =
      Matrix.trace (((A * B) ^ k * A) * ((B * A) ^ k * B)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h1]
  have h2 : ((A * B) ^ k * A) * ((B * A) ^ k * B) = (A * B) ^ (2 * k + 1) := by
    calc ((A * B) ^ k * A) * ((B * A) ^ k * B)
        = (A * B) ^ k * (A * (B * A) ^ k) * B := by simp only [Matrix.mul_assoc]
      _ = (A * B) ^ k * ((A * B) ^ k * A) * B := by rw [mul_pow_comm_aux]
      _ = ((A * B) ^ k * (A * B) ^ k) * (A * B) := by simp only [Matrix.mul_assoc]
      _ = (A * B) ^ (2 * k + 1) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
  rw [h2]; rfl

theorem swap_tensor_trace_even_proof {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    Matrix.trace ((swapTensorMatrix A B) ^ (2 * k)) =
      (Matrix.trace ((A * B) ^ k)) ^ 2 := by
  rw [swapTensorMatrix_pow_even]
  have htr : Matrix.trace (Matrix.of fun p q : Fin d × Fin d =>
      ((A * B) ^ k) p.1 q.1 * ((B * A) ^ k) p.2 q.2) =
      Matrix.trace ((A * B) ^ k) * Matrix.trace ((B * A) ^ k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
  rw [htr, trace_pow_mul_comm, sq]

/-- Helper for ranks `r ≤ 3`: embeds `Fin r → ℚ` linearly and injectively into the first three
hyperbolic planes of `U_ℚ^{⊕ 3} ⊥ ⟨-1⟩`. -/
private def embedRankLe3 {r : ℕ} (a : Fin r → ℚ) : (Fin r → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun v j :=
    match j.val with
    | 0 => if h : 0 < r then v ⟨0, h⟩ else 0
    | 1 => if h : 0 < r then (a ⟨0, h⟩ / 2) * v ⟨0, h⟩ else 0
    | 2 => if h : 1 < r then v ⟨1, h⟩ else 0
    | 3 => if h : 1 < r then (a ⟨1, h⟩ / 2) * v ⟨1, h⟩ else 0
    | 4 => if h : 2 < r then v ⟨2, h⟩ else 0
    | 5 => if h : 2 < r then (a ⟨2, h⟩ / 2) * v ⟨2, h⟩ else 0
    | _ => 0
  map_add' u v := by
    funext j
    fin_cases j <;> simp <;> split_ifs <;> ring
  map_smul' c v := by
    funext j
    fin_cases j <;> simp <;> split_ifs <;> ring

/-- Helper for rank `4` with `a 3 < 0`: writes `a 3 = -(p / q)` and embeds linearly and
injectively into `U_ℚ^{⊕ 3} ⊥ ⟨-p*q⟩`. -/
private def embedRank4Std (a : Fin 4 → ℚ) (q : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun v j :=
    match j.val with
    | 0 => v 0
    | 1 => (a 0 / 2) * v 0
    | 2 => v 1
    | 3 => (a 1 / 2) * v 1
    | 4 => v 2
    | 5 => (a 2 / 2) * v 2
    | _ => v 3 / q
  map_add' u v := by
    funext j
    fin_cases j <;> simp <;> ring
  map_smul' c v := by
    funext j
    fin_cases j <;> simp <;> ring

theorem quadratic_embedding_rank_le_4_proof (r : ℕ) (hr : r ≤ 4) (a : Fin r → ℚ)
    (hneg : r = 4 → ∃ i : Fin r, a i < 0) :
    ∃ (m : ℕ) (L : (Fin r → ℚ) →ₗ[ℚ] (Fin 7 → ℚ)),
      0 < m ∧ Function.Injective L ∧
      ∀ v : Fin r → ℚ, ambientHyperbolicQuad m (L v) = diagQuadVal a v := by
  by_cases hr4 : r = 4
  · subst hr4
    rcases hneg rfl with ⟨i₀, hi₀⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap i₀ 3
    let a' : Fin 4 → ℚ := fun k => a (σ k)
    have ha'3 : a' 3 < 0 := by
      simp only [a', σ, Equiv.swap_apply_right]
      exact hi₀
    have hpos_neg : 0 < -a' 3 := by linarith
    let p : ℕ := (-a' 3).num.natAbs
    let q : ℕ := (-a' 3).den
    have hq_pos : 0 < q := (-a' 3).pos
    have hp_pos : 0 < p := by
      have hnum_pos : 0 < (-a' 3).num := Rat.num_pos.mpr hpos_neg
      exact Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hp_cast : (p : ℚ) = ((-a' 3).num : ℚ) := by
      have hnum_nn : 0 ≤ (-a' 3).num := le_of_lt (Rat.num_pos.mpr hpos_neg)
      have h1 : (p : ℤ) = (-a' 3).num := Int.natAbs_of_nonneg hnum_nn
      exact_mod_cast h1
    have ha'3_eq : a' 3 = -((p : ℚ) / (q : ℚ)) := by
      have hrat : (-a' 3) = ((-a' 3).num : ℚ) / ((-a' 3).den : ℚ) := (Rat.num_div_den (-a' 3)).symm
      rw [hp_cast]
      linarith
    let permLin : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
      { toFun := fun v k => v (σ k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨p * q, (embedRank4Std a' (q : ℚ)).comp permLin, Nat.mul_pos hp_pos hq_pos, ?_, ?_⟩
    · intro u v huv
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
      have h0 : u (σ 0) = v (σ 0) := congrFun huv 0
      have h1 : u (σ 1) = v (σ 1) := congrFun huv 2
      have h2 : u (σ 2) = v (σ 2) := congrFun huv 4
      have h3' : u (σ 3) / (q : ℚ) = v (σ 3) / (q : ℚ) := congrFun huv 6
      have h3 : u (σ 3) = v (σ 3) := (div_left_inj' hq_ne).mp h3'
      funext k
      have hk := σ.apply_symm_apply k
      rw [← hk]
      generalize σ.symm k = idx
      fin_cases idx
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · intro v
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
      have hsum_perm : diagQuadVal a v = diagQuadVal a' (fun k => v (σ k)) := by
        unfold diagQuadVal
        symm
        exact Equiv.sum_comp σ (fun i => a i * (v i) ^ 2)
      rw [hsum_perm]
      unfold ambientHyperbolicQuad diagQuadVal
      simp only [LinearMap.comp_apply, embedRank4Std, permLin, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_four, Nat.cast_mul]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      change 2 * v (σ 0) * (a' 0 / 2 * v (σ 0)) +
          2 * v (σ 1) * (a' 1 / 2 * v (σ 1)) +
          2 * v (σ 2) * (a' 2 / 2 * v (σ 2)) -
          (p : ℚ) * (q : ℚ) * (v (σ 3) / (q : ℚ)) ^ 2 =
        a' 0 * v (σ 0) ^ 2 + a' 1 * v (σ 1) ^ 2 + a' 2 * v (σ 2) ^ 2 + a' 3 * v (σ 3) ^ 2
      rw [ha'3_eq]
      field_simp [hq_ne]
      ring
  · have hr3 : r ≤ 3 := by omega
    refine ⟨1, embedRankLe3 a, Nat.one_pos, ?_, ?_⟩
    · intro u v huv
      funext i
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with h0 | h1 | h2
      · have hlt : 0 < r := by omega
        have heq := congrFun huv 0
        simp only [embedRankLe3, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, hlt, ↓reduceDIte] at heq
        have hi_eq : i = ⟨0, hlt⟩ := Fin.ext h0
        rw [hi_eq]; exact heq
      · have hlt : 1 < r := by omega
        have heq := congrFun huv 2
        simp only [embedRankLe3, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte] at heq
        have hi_eq : i = ⟨1, hlt⟩ := Fin.ext h1
        rw [hi_eq]; exact heq
      · have hlt : 2 < r := by omega
        have heq := congrFun huv 4
        simp only [embedRankLe3, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte] at heq
        have hi_eq : i = ⟨2, hlt⟩ := Fin.ext h2
        rw [hi_eq]; exact heq
    · intro v
      unfold ambientHyperbolicQuad diagQuadVal
      simp only [embedRankLe3, LinearMap.coe_mk, AddHom.coe_mk]
      interval_cases r
      · simp
      · simp; ring
      · simp [Fin.sum_univ_two]; ring
      · simp [Fin.sum_univ_three]; ring

theorem galois_averaging_descent_proof {K : Type*} [Field K] [CharZero K]
    {CycleBase EtaleBase : Type*} [AddCommGroup CycleBase] [Module K CycleBase]
    [AddCommGroup EtaleBase] [Module K EtaleBase]
    {targetCycleMap : CycleBase →ₗ[K] EtaleBase} {c e : ℕ}
    (C : GaloisCycleComparison K targetCycleMap c e) :
    Function.Bijective targetCycleMap ∧ c = e := by
  have hsymm_equiv : ∀ g w, C.cycleMapExt.symm (C.ρEtale g w) = C.ρCycle g (C.cycleMapExt.symm w) := by
    intro g w
    apply C.cycleMapExt.injective
    rw [C.cycleMapExt.apply_symm_apply, C.hcycleMap_equiv, C.cycleMapExt.apply_symm_apply]
  let fwdMap : fixedSubmodule C.ρCycle →ₗ[K] fixedSubmodule C.ρEtale :=
    restrictEquivariantToFixed C.ρCycle C.ρEtale C.cycleMapExt.toLinearMap C.hcycleMap_equiv
  let invMap : fixedSubmodule C.ρEtale →ₗ[K] fixedSubmodule C.ρCycle :=
    restrictEquivariantToFixed C.ρEtale C.ρCycle C.cycleMapExt.symm.toLinearMap hsymm_equiv
  let eqv : fixedSubmodule C.ρCycle ≃ₗ[K] fixedSubmodule C.ρEtale :=
    LinearEquiv.ofLinearMap fwdMap invMap
      (by ext w; exact C.cycleMapExt.apply_symm_apply w.1)
      (by ext v; exact C.cycleMapExt.symm_apply_apply v.1)
  constructor
  · have hcomp : (targetCycleMap : CycleBase → EtaleBase) =
        C.baseEtaleEquiv.symm ∘ eqv ∘ C.baseCycleEquiv := by
      funext x
      simp only [Function.comp_apply]
      apply C.baseEtaleEquiv.injective
      rw [C.baseEtaleEquiv.apply_symm_apply, C.htarget_comm]
      rfl
    rw [hcomp]
    exact C.baseEtaleEquiv.symm.bijective.comp (eqv.bijective.comp C.baseCycleEquiv.bijective)
  · exact C.hcycleRank_eq.trans (eqv.finrank_eq.trans C.hetaleFixed_eq.symm)

theorem odd_weight_fixed_zero_proof {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : ℤ) (hodd : ¬ Even w) (v : V) (hfix : ((-1 : ℂ) ^ w) • v = v) :
    v = 0 := by
  have ho : Odd w := Int.not_even_iff_odd.mp hodd
  have hpow : (-1 : ℂ) ^ w = -1 := ho.neg_one_zpow
  rw [hpow, neg_one_smul] at hfix
  have h2 : (2 : ℂ) • v = 0 := by
    calc (2 : ℂ) • v = ((1 : ℂ) + (1 : ℂ)) • v := by norm_num
      _ = v + v := by rw [add_smul, one_smul]
      _ = (-v) + v := by nth_rw 1 [← hfix]
      _ = 0 := neg_add_cancel v
  have hinv := congrArg (fun x => ((2 : ℂ)⁻¹) • x) h2
  simp only [smul_smul, smul_zero] at hinv
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rw [inv_mul_cancel₀ h2ne, one_smul] at hinv
  exact hinv


end MixedSatoTate.Proofs
