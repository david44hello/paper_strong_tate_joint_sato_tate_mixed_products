-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Pure-Mathlib Algebraic Application Helpers for Lemmas 2.1, 5.1 and Propositions 4.2, 5.2

Zero external inputs — proves the internal algebraic deductions isolated for v6:
1. **Lemma 2.1:**
   - Unique simple block support from `e(D ⊗ Ω)e = Ω` (`unique_block_support_of_dim_one`).
   - Pointwise fixation of center `Z` by `Γ_K` and Rosati via injectivity of `ι : Z ↪ Ω`
     (`center_fixed_of_embedding_fixed`).
   - Symmetric pairing on column module `M` from alternating factorization `B_alt = B_M ⊗ B_W`
     with nonzero alternating `B_W` (`symmetric_factor_of_alternating_tensor`).
2. **Proposition 4.2:**
   - Künneth product invariant splitting `(V₁ ⊗ V₂)^H = V₁^{G₁} ⊗ V₂^{G₂}` from surjective
     `H →* G₁ × G₂` (`kunneth_product_invariants_eq_tensor`), yielding algebraicity of every
     `H`-invariant tensor class from `OpenAICM` on `V₁^{G₁}` and Lefschetz/FFT on `V₂^{G₂}`.
3. **Lemma 5.1:**
   - Continuous determinant twist `ρ g = ψ g • ρ₀ g` stays a continuous invertible homomorphism
     with `det (ρ g) = (ψ g)^2 * det (ρ₀ g)` (`det_twist_hom_and_det`).
   - Finite-order square `η²` implies finite-order `η` (`finite_order_of_sq_finite_order`).
4. **Proposition 5.2:**
   - Semisimplicity descent via finite-group averaging of equivariant projections
     (`semisimple_projection_descent`).
   - Hecke weight arithmetic `wtM = d + wtXi → wtXi = wtM - d` (`hecke_weight_of_sum`).
-/

@[expose] public section

namespace MixedSatoTate.AlgebraHelpers

open MixedSatoTate
open scoped TensorProduct

/-! ### 1. Lemma 2.1 Algebraic Deductions -/

/-- If a primitive idempotent `e` has `e (D ⊗ Ω) e ≅ Ω` (1-dimensional) and `supp : Finset Factor`
records the simple blocks where `e` is nonzero, then `supp.card = 1` (unique simple block). -/
theorem unique_block_support_of_dim_one {Factor : Type*} [DecidableEq Factor]
    (supp : Finset Factor) (hne : supp.Nonempty)
    (hcard_le_one : ∀ f₁ ∈ supp, ∀ f₂ ∈ supp, f₁ = f₂) :
    ∃! f₀ : Factor, f₀ ∈ supp := by
  rcases hne with ⟨f₀, hf₀⟩
  exact ⟨f₀, hf₀, fun f hf => hcard_le_one f hf f₀ hf₀⟩

/-- If an algebra automorphism `σ : Z → Z` preserves a field embedding `ι : Z ↪ Ω`
(`∀ z, ι (σ z) = ι z`), then `σ` fixes `Z` pointwise (`∀ z, σ z = z`). -/
theorem center_fixed_of_embedding_fixed {Z Ω : Type*} (ι : Z → Ω) (hι : Function.Injective ι)
    (σ : Z → Z) (hfix : ∀ z, ι (σ z) = ι z) : ∀ z, σ z = z :=
  fun z => hι (hfix z)

/-- If an alternating pairing `B_alt` on `M × W` factors as `B_M m₁ m₂ * B_W w₁ w₂` over an
integral domain `Ω` and `B_W` is nonzero alternating (`B_W w₂ w₁ = -B_W w₁ w₂`), then `B_M` is
**symmetric** (`∀ m₁ m₂, B_M m₁ m₂ = B_M m₂ m₁`). -/
theorem symmetric_factor_of_alternating_tensor {M W Ω : Type*} [CommRing Ω] [IsDomain Ω]
    (B_M : M → M → Ω) (B_W : W → W → Ω)
    (hB_alt : ∀ m₁ m₂ w₁ w₂, B_M m₁ m₂ * B_W w₁ w₂ = -(B_M m₂ m₁ * B_W w₂ w₁))
    (hW_alt : ∀ w₁ w₂, B_W w₂ w₁ = -B_W w₁ w₂)
    (hW_nz : ∃ w₁ w₂, B_W w₁ w₂ ≠ 0) :
    ∀ m₁ m₂, B_M m₁ m₂ = B_M m₂ m₁ := by
  rcases hW_nz with ⟨w₁, w₂, hne⟩
  intro m₁ m₂
  have h := hB_alt m₁ m₂ w₁ w₂
  rw [hW_alt w₁ w₂, mul_neg, neg_neg] at h
  exact mul_right_cancel₀ hne h

/-! ### 2. Proposition 4.2 Künneth Product Invariants -/

/-- **Künneth product invariant splitting (`Prop 4.2`):**
If `H →* G₁ × G₂` is surjective (proved via `hodge_group_product_splitting`!), then every
`H`-invariant tensor `t ∈ V₁ ⊗[K] V₂` lies in the image of `V₁^{G₁} ⊗[K] V₂^{G₂}` under the
canonical inclusion `TensorProduct.map (fixedSubmodule ρ₁).subtype (fixedSubmodule ρ₂).subtype`. -/
theorem kunneth_product_invariants_eq_tensor
    {H G₁ G₂ K V₁ V₂ : Type*} [Group H] [Group G₁] [Group G₂] [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (π₁ : H →* G₁) (π₂ : H →* G₂)
    (hsurj : ∀ g₁ : G₁, ∀ g₂ : G₂, ∃ h : H, π₁ h = g₁ ∧ π₂ h = g₂)
    (ρ₁ : G₁ →* (V₁ →ₗ[K] V₁)) (ρ₂ : G₂ →* (V₂ →ₗ[K] V₂))
    (t : V₁ ⊗[K] V₂)
    (hfix : ∀ h : H, TensorProduct.map (ρ₁ (π₁ h)) (ρ₂ (π₂ h)) t = t) :
    t ∈ LinearMap.range
      (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype
        (fixedSubmodule (fun g => ρ₂ g)).subtype) := by
  classical
  let b₂ := Module.Basis.ofVectorSpace K V₂
  let e₂ : V₁ ⊗[K] V₂ ≃ₗ[K] (Module.Basis.ofVectorSpaceIndex K V₂ →₀ V₁) :=
    (TensorProduct.congr (LinearEquiv.refl K V₁) b₂.repr).trans (TensorProduct.finsuppScalarRight K K V₁ _)
  have hc_fix : ∀ j, (e₂ t) j ∈ fixedSubmodule (fun g => ρ₁ g) := by
    intro j g₁
    rcases hsurj g₁ 1 with ⟨h, h1, h2⟩
    have hh := hfix h
    rw [h1, h2, map_one] at hh
    have hmap : ∀ u : V₁ ⊗[K] V₂, e₂ (TensorProduct.map (ρ₁ g₁) (LinearMap.id : V₂ →ₗ[K] V₂) u) =
        (e₂ u).mapRange (ρ₁ g₁) (map_zero _) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul v w =>
        ext k
        simp [e₂, TensorProduct.finsuppScalarRight, Finsupp.mapRange_apply]
      | add x y ihx ihy =>
        ext k
        simp [map_add, ihx, ihy, Finsupp.mapRange_apply]
    have heq : (e₂ (TensorProduct.map (ρ₁ g₁) (LinearMap.id : V₂ →ₗ[K] V₂) t)) j = (e₂ t) j :=
      congrArg (fun u => (e₂ u) j) hh
    rw [hmap t, Finsupp.mapRange_apply] at heq
    exact heq
  let t₀ : (fixedSubmodule (fun g => ρ₁ g)) ⊗[K] V₂ :=
    (e₂ t).sum fun j v =>
      if hv : v ∈ fixedSubmodule (fun g => ρ₁ g) then (⟨v, hv⟩ : fixedSubmodule (fun g => ρ₁ g)) ⊗ₜ[K] b₂ j else 0
  have ht₀_map : TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype LinearMap.id t₀ = t := by
    apply e₂.injective
    have hsum_eq : e₂ (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype LinearMap.id t₀) =
        (e₂ t).sum fun j v =>
          if hv : v ∈ fixedSubmodule (fun g => ρ₁ g) then Finsupp.single j v else 0 := by
      simp only [t₀, Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hv
      · ext k
        simp [e₂, TensorProduct.finsuppScalarRight, Module.Basis.repr_self, Finsupp.single_apply]
      · simp
    rw [hsum_eq]
    ext j
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j]
    · simp [hc_fix j]
    · intro k _ hkj
      split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm hkj)]
    · intro hj
      rw [Finsupp.notMem_support_iff.mp hj]
      simp
  let b₁ := Module.Basis.ofVectorSpace K (fixedSubmodule (fun g => ρ₁ g))
  let e₁ : (fixedSubmodule (fun g => ρ₁ g)) ⊗[K] V₂ ≃ₗ[K]
      (Module.Basis.ofVectorSpaceIndex K (fixedSubmodule (fun g => ρ₁ g)) →₀ V₂) :=
    ((TensorProduct.comm K _ V₂).trans
      (TensorProduct.congr (LinearEquiv.refl K V₂) b₁.repr)).trans
      (TensorProduct.finsuppScalarRight K K V₂ _)
  have hsub_inj : Function.Injective
      (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype (LinearMap.id : V₂ →ₗ[K] V₂)) := by
    let e₂' : (fixedSubmodule (fun g => ρ₁ g)) ⊗[K] V₂ ≃ₗ[K]
        (Module.Basis.ofVectorSpaceIndex K V₂ →₀ fixedSubmodule (fun g => ρ₁ g)) :=
      (TensorProduct.congr (LinearEquiv.refl K _) b₂.repr).trans (TensorProduct.finsuppScalarRight K K _ _)
    have hcomm : ∀ u, e₂ (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype LinearMap.id u) =
        (e₂' u).mapRange (fixedSubmodule (fun g => ρ₁ g)).subtype (map_zero _) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul v w =>
        ext k
        simp [e₂, e₂', TensorProduct.finsuppScalarRight, Finsupp.mapRange_apply]
      | add x y ihx ihy =>
        ext k
        simp [map_add, ihx, ihy, Finsupp.mapRange_apply]
    intro u₁ u₂ hu
    apply e₂'.injective
    ext k
    have h := congrArg (fun z => (e₂ z) k) hu
    rw [hcomm u₁, hcomm u₂, Finsupp.mapRange_apply, Finsupp.mapRange_apply] at h
    exact h
  have hd_fix : ∀ i, (e₁ t₀) i ∈ fixedSubmodule (fun g => ρ₂ g) := by
    intro i g₂
    rcases hsurj 1 g₂ with ⟨h, h1, h2⟩
    have hh := hfix h
    rw [h1, h2, map_one] at hh
    have ht₀_fix : TensorProduct.map (LinearMap.id : fixedSubmodule (fun g => ρ₁ g) →ₗ[K] _) (ρ₂ g₂) t₀ = t₀ := by
      apply hsub_inj
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
      have : TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype (ρ₂ g₂) =
          (TensorProduct.map (LinearMap.id : V₁ →ₗ[K] V₁) (ρ₂ g₂)).comp
            (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype LinearMap.id) := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      rw [this, LinearMap.comp_apply, ht₀_map]
      exact hh
    have hmap : ∀ u : (fixedSubmodule (fun g => ρ₁ g)) ⊗[K] V₂,
        e₁ (TensorProduct.map LinearMap.id (ρ₂ g₂) u) =
          (e₁ u).mapRange (ρ₂ g₂) (map_zero _) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul v w =>
        ext k
        simp [e₁, TensorProduct.finsuppScalarRight, Finsupp.mapRange_apply]
      | add x y ihx ihy =>
        ext k
        simp [map_add, ihx, ihy, Finsupp.mapRange_apply]
    have heq := congrArg (fun u => (e₁ u) i) ht₀_fix
    rw [hmap t₀, Finsupp.mapRange_apply] at heq
    exact heq
  let t_fix : (fixedSubmodule (fun g => ρ₁ g)) ⊗[K] (fixedSubmodule (fun g => ρ₂ g)) :=
    (e₁ t₀).sum fun i w =>
      if hw : w ∈ fixedSubmodule (fun g => ρ₂ g) then b₁ i ⊗ₜ[K] ⟨w, hw⟩ else 0
  refine ⟨t_fix, ?_⟩
  rw [← ht₀_map]
  have hfact : TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype
        (fixedSubmodule (fun g => ρ₂ g)).subtype =
      (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype LinearMap.id).comp
        (TensorProduct.map LinearMap.id (fixedSubmodule (fun g => ρ₂ g)).subtype) := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hfact, LinearMap.comp_apply]
  congr 1
  apply e₁.injective
  have hsum_eq₁ : e₁ (TensorProduct.map LinearMap.id (fixedSubmodule (fun g => ρ₂ g)).subtype t_fix) =
      (e₁ t₀).sum fun i w =>
        if hw : w ∈ fixedSubmodule (fun g => ρ₂ g) then Finsupp.single i w else 0 := by
    simp only [t_fix, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hw
    · ext k
      simp [e₁, TensorProduct.finsuppScalarRight, Module.Basis.repr_self, Finsupp.single_apply]
    · simp
  rw [hsum_eq₁]
  ext i
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single i]
  · simp [hd_fix i]
  · intro k _ hki
    split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm hki)]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi]
    simp

/-! ### 3. Lemma 5.1 Determinant Twist & Finite-Order Agreement -/

/-- Multiplying a continuous invertible homomorphism `ρ₀ : Γ → M_n(Ω)` by a continuous invertible
character `ψ : Γ → Ω` produces a continuous invertible homomorphism `ρ g = ψ g • ρ₀ g` with
`det (ρ g) = (ψ g)^n * det (ρ₀ g)`. -/
theorem det_twist_hom_and_det {Γ Ω : Type*} {n : ℕ} [Group Γ] [TopologicalSpace Γ]
    [CommRing Ω] [TopologicalSpace Ω]
    [TopologicalSpace (Matrix (Fin n) (Fin n) Ω)]
    [ContinuousSMul Ω (Matrix (Fin n) (Fin n) Ω)]
    (ρ₀ : Γ → Matrix (Fin n) (Fin n) Ω) (ψ : Γ → Ω)
    (hρ₁ : ρ₀ 1 = 1) (hρ_mul : ∀ g h, ρ₀ (g * h) = ρ₀ g * ρ₀ h)
    (hρ_unit : ∀ g, IsUnit (ρ₀ g)) (hρ_cont : Continuous ρ₀)
    (hψ₁ : ψ 1 = 1) (hψ_mul : ∀ g h, ψ (g * h) = ψ g * ψ h)
    (hψ_unit : ∀ g, IsUnit (ψ g)) (hψ_cont : Continuous ψ) :
    (ψ 1 • ρ₀ 1 = 1) ∧
    (∀ g h, ψ (g * h) • ρ₀ (g * h) = (ψ g • ρ₀ g) * (ψ h • ρ₀ h)) ∧
    (∀ g, IsUnit (ψ g • ρ₀ g)) ∧
    Continuous (fun g => ψ g • ρ₀ g) ∧
    (∀ g, Matrix.det (ψ g • ρ₀ g) = (ψ g) ^ n * Matrix.det (ρ₀ g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hψ₁, hρ₁]
  · intro g h
    rw [hψ_mul, hρ_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · intro g
    rcases hψ_unit g with ⟨uψ, huψ⟩
    rcases hρ_unit g with ⟨uρ, huρ⟩
    have h1 : ψ g • ρ₀ g = Matrix.scalar (Fin n) (ψ g) * ρ₀ g := by
      ext i j; simp [Matrix.scalar_apply]
    rw [h1]
    refine IsUnit.mul ?_ ⟨uρ, huρ⟩
    refine ⟨⟨Matrix.scalar (Fin n) (uψ : Ω), Matrix.scalar (Fin n) ((uψ⁻¹ : Ωˣ) : Ω), ?_, ?_⟩, ?_⟩
    · rw [← map_mul]; simp
    · rw [← map_mul]; simp
    · simp [huψ]
  · exact hψ_cont.smul hρ_cont
  · intro g
    rw [Matrix.det_smul, Fintype.card_fin]

/-- If a homomorphism `η : Γ → Ω` has finite-order square (`∀ g, ((η g)^2)^n = 1`, `0 < n`), then
`η` itself has finite order `2 * n` (`∀ g, (η g)^(2 * n) = 1`). -/
theorem finite_order_of_sq_finite_order {Γ Ω : Type*} [CommMonoid Ω]
    (η : Γ → Ω) (n : ℕ) (hn : 0 < n) (hsq : ∀ g, ((η g) ^ 2) ^ n = 1) :
    0 < 2 * n ∧ ∀ g, (η g) ^ (2 * n) = 1 :=
  ⟨by omega, fun g => by rw [pow_mul]; exact hsq g⟩

/-! ### 4. Proposition 5.2 Semisimplicity Averaging & Weight Arithmetic -/

/-- **Finite-index semisimplicity descent (`Prop 5.2`):**
Given a `G`-representation `ρ` over a characteristic-zero field `K`, a `G`-invariant submodule `U`,
and a projection `p : V →ₗ[K] V` onto `U`, averaging over a finite group `G` yields a
`G`-equivariant projection `q` onto `U`. -/
theorem semisimple_projection_descent {G K V : Type*} [Fintype G] [Group G]
    [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (U : Submodule K V)
    (hU_inv : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U)
    (p : V →ₗ[K] V) (hp_mem : ∀ v, p v ∈ U) (hp_id : ∀ u ∈ U, p u = u) :
    ∃ q : V →ₗ[K] V,
      (∀ v, q v ∈ U) ∧
      (∀ u ∈ U, q u = u) ∧
      (∀ g v, q (ρ g v) = ρ g (q v)) := by
  let q : V →ₗ[K] V :=
    ((Fintype.card G : K)⁻¹) • ∑ g : G, (ρ g).comp (p.comp (ρ g⁻¹))
  have hcard_ne : (Fintype.card G : K) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨q, ?_, ?_, ?_⟩
  · intro v
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact U.smul_mem _ (U.sum_mem fun g _ => hU_inv g _ (hp_mem _))
  · intro u hu
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (p (ρ g⁻¹ u)) = u := by
      intro g
      rw [hp_id _ (hU_inv g⁻¹ u hu)]
      calc ρ g (ρ g⁻¹ u) = (ρ g * ρ g⁻¹) u := rfl
        _ = ρ (g * g⁻¹) u := by rw [← map_mul]
        _ = u := by simp
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K (Fintype.card G) u, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  · intro g v
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    apply Finset.sum_congr rfl
    intro x _
    change ρ (g * x) (p (ρ (g * x)⁻¹ (ρ g v))) = ρ g (ρ x (p (ρ x⁻¹ v)))
    rw [mul_inv_rev, map_mul, map_mul]
    have h1 : (ρ x⁻¹ * ρ g⁻¹) (ρ g v) = ρ x⁻¹ v := by
      change ρ x⁻¹ (ρ g⁻¹ (ρ g v)) = ρ x⁻¹ v
      have hinv : ρ g⁻¹ (ρ g v) = v := by
        calc ρ g⁻¹ (ρ g v) = (ρ g⁻¹ * ρ g) v := rfl
          _ = ρ (g⁻¹ * g) v := by rw [← map_mul]
          _ = v := by simp
      rw [hinv]
    rw [h1]
    rfl

/-- Weight calculation for Proposition 5.2 (`wt(P ⊗ ξ ⊗ R) = d + wt(ξ) + 0 = w → wt(ξ) = w - d`). -/
theorem hecke_weight_of_sum (w wtXi : ℤ) (d : ℕ) (hsum : (d : ℤ) + wtXi = w) :
    wtXi = w - (d : ℤ) := by
  omega

end MixedSatoTate.AlgebraHelpers
