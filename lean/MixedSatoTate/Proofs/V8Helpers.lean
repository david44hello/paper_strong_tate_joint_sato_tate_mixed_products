-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Proofs.AlgebraicDeductions
public import MixedSatoTate.Proofs.V6MathlibHelpers
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Pure-Mathlib application helpers for arrow paths, subdirect simple blocks, central covers, fixed spaces, and Schur multiplicity

This module proves six standalone pure-Mathlib application blocks with zero external hypotheses:
1. `arrowPathBlock` & `arrow_path_block_eq` (Section 3, Theorem 3.1(i)): `m`-step sign cancellation
   along arrow paths.
2. `subdirect_simple_diagonal_blocks` (Section 4, Proposition 4.1): subdirect product of
   nonabelian simple groups decomposes into independent diagonal blocks.
3. `perfect_central_cover_product_surjective` (Section 6, Lemma 6.1): lifting surjectivity from
   `SO(3)^m` to a perfect central cover `SU(2)^m`.
4. `tensor_fixed_zero_of_left_fixed_free` & `scalar_nontriv_fixed_zero` (Section 6, Eq. (6.2)):
   vanishing of fixed spaces in the positive-derived and infinite-character cases.
5. `compact_subrep_extends_to_global` & `compact_odd_weight_fixed_zero` (Section 7, Theorem 1.3):
   extending compact subrepresentations to global subrepresentations and odd-weight fixed vanishing.
6. `schur_multiplicity_twist_unique` & `isotypic_hom_equivariant` (Section 5, Proposition 5.2):
   uniqueness of the scalar twist and equivariance of the isotypic Hom multiplicity space.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

/-! ### 1. `m`-step arrow path sign cancellation (Section 3, Theorem 3.1(i)) -/

private lemma realSignC_ne_zero (x : ℝ) : realSignC x ≠ 0 := by
  unfold realSignC
  split_ifs <;> norm_num

/-- **Section 3 (Theorem 3.1(i) — `m`-step sign cancellation along arrow paths):**
The `m`-fold product of corrected transition blocks equals the single corrected block at `a ^ m`,
with all central signs `ε` and `ε⁻¹` canceling at every concatenation. -/
theorem arrow_path_block_eq {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (h_one : ∀ i, A.h 1 i = 1) (hκ_one : ∀ i, A.κ 1 i = 1)
    (h_step_mul : ∀ a b i, A.h a (b • i) * A.h b i = realSignC (A.z a b i) • A.h (a * b) i)
    (a : G) (j : I) (m : ℕ) :
    arrowPathBlock A a j m = A.Ublock (a ^ m) j := by
  induction m with
  | zero =>
    simp [arrowPathBlock, ArrowCorrectionData.Ublock, h_one, hκ_one]
  | succ m ih =>
    rw [arrowPathBlock, ih]
    simp only [ArrowCorrectionData.Ublock]
    rw [smul_mul_smul_comm, A.hκ_mul a (a ^ m) j, h_step_mul a (a ^ m) j, smul_smul]
    have hε : realSignC (A.z a (a ^ m) j) ≠ 0 := realSignC_ne_zero _
    have hcancel : (realSignC (A.z a (a ^ m) j))⁻¹ * A.κ (a * a ^ m) j *
        realSignC (A.z a (a ^ m) j) = A.κ (a ^ (m + 1)) j := by
      rw [← pow_succ']
      calc (realSignC (A.z a (a ^ m) j))⁻¹ * A.κ (a ^ (m + 1)) j * realSignC (A.z a (a ^ m) j)
          = ((realSignC (A.z a (a ^ m) j))⁻¹ * realSignC (A.z a (a ^ m) j)) *
              A.κ (a ^ (m + 1)) j := by ring
        _ = 1 * A.κ (a ^ (m + 1)) j := by rw [inv_mul_cancel₀ hε]
        _ = A.κ (a ^ (m + 1)) j := one_mul _
    rw [hcancel, ← pow_succ']

/-- **Section 3 (Theorem 3.1(i) — power-indexed `m`-step sign cancellation):**
Separates the Frobenius power `m : ℕ` from the finite Galois label `a : G`: requires ONLY
`hPow 0 i = 1` (0-step empty path) and `κ 1 i = 1`, NEVER `hPow 1 i = 1` when `a = 1`, so
split rational primes (`a = 1`) and returns at `m = ord(a)` preserve genuine non-identity
normalized `p^m`-Frobenius matrices while canceling all `m` central signs `ε` and `ε⁻¹`! -/
theorem arrow_path_block_pow_eq {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (hPow : ℕ → I → Matrix (Fin 2) (Fin 2) ℂ) (a : G)
    (hκ_one : ∀ i, A.κ 1 i = 1)
    (hPow_zero : ∀ i, hPow 0 i = 1)
    (hPow_step : ∀ (m : ℕ) (j : I),
      hPow 1 ((a ^ m) • j) * hPow m j = realSignC (A.z a (a ^ m) j) • hPow (m + 1) j)
    (j : I) (m : ℕ) :
    arrowPathBlockPow A hPow a j m = A.κ (a ^ m) j • hPow m j := by
  induction m with
  | zero =>
    simp [arrowPathBlockPow, hκ_one, hPow_zero]
  | succ m ih =>
    rw [arrowPathBlockPow, ih, smul_mul_smul_comm, A.hκ_mul a (a ^ m) j, hPow_step m j, smul_smul]
    have hε : realSignC (A.z a (a ^ m) j) ≠ 0 := realSignC_ne_zero _
    have hcancel : (realSignC (A.z a (a ^ m) j))⁻¹ * A.κ (a * a ^ m) j *
        realSignC (A.z a (a ^ m) j) = A.κ (a ^ (m + 1)) j := by
      rw [← pow_succ']
      calc (realSignC (A.z a (a ^ m) j))⁻¹ * A.κ (a ^ (m + 1)) j * realSignC (A.z a (a ^ m) j)
          = ((realSignC (A.z a (a ^ m) j))⁻¹ * realSignC (A.z a (a ^ m) j)) *
              A.κ (a ^ (m + 1)) j := by ring
        _ = 1 * A.κ (a ^ (m + 1)) j := by rw [inv_mul_cancel₀ hε]
        _ = A.κ (a ^ (m + 1)) j := one_mul _
    rw [hcancel]

/-- **Section 3 (Theorem 3.1(i) — power-indexed `m`-step crossing identity):**
Combines `arrow_path_block_pow_eq` with the `m`-step quaternion composition law to derive exact
crossing `(k_{a^m b} · U^{(m)})_{i, bi} = k'_{m, b}` for every power `m : ℕ` (including split
primes `a = 1` and `m = ord(a)`). -/
theorem crossing_identity_pow {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (hPow : ℕ → I → Matrix (Fin 2) (Fin 2) ℂ)
    (rPow γPow' : ℕ → G → I → Matrix (Fin 2) (Fin 2) ℂ) (a : G)
    (hκ_one : ∀ i, A.κ 1 i = 1)
    (hPow_zero : ∀ i, hPow 0 i = 1)
    (hPow_step : ∀ (m : ℕ) (j : I),
      hPow 1 ((a ^ m) • j) * hPow m j = realSignC (A.z a (a ^ m) j) • hPow (m + 1) j)
    (hγ_cross_pow : ∀ m b i, γPow' m b i = A.γ (a ^ m * b) i * rPow m b i)
    (h_comp_pow : ∀ m b i,
      hPow m (b • i) * A.s b i = realSignC (A.z (a ^ m) b i) • (A.s (a ^ m * b) i * rPow m b i))
    (m : ℕ) (b : G) (i : I) :
    A.kblock (a ^ m * b) i * arrowPathBlockPow A hPow a (b • i) m = A.kblockPow' γPow' m b i := by
  rw [arrow_path_block_pow_eq A hPow a hκ_one hPow_zero hPow_step (b • i) m]
  unfold ArrowCorrectionData.kblock ArrowCorrectionData.kblockPow'
  have hε : realSignC (A.z (a ^ m) b i) ≠ 0 := realSignC_ne_zero _
  have hκ_ab : A.κ (a ^ m * b) i ≠ 0 := A.hκ_ne (a ^ m * b) i
  have hκ_b : A.κ b i ≠ 0 := A.hκ_ne b i
  have hκ_rel : (A.κ (a ^ m * b) i)⁻¹ * A.κ (a ^ m) (b • i) =
      (realSignC (A.z (a ^ m) b i))⁻¹ * (A.κ b i)⁻¹ := by
    have hmul := A.hκ_mul (a ^ m) b i
    apply mul_right_cancel₀ hκ_b
    apply mul_left_cancel₀ hκ_ab
    calc A.κ (a ^ m * b) i * (((A.κ (a ^ m * b) i)⁻¹ * A.κ (a ^ m) (b • i)) * A.κ b i)
        = (A.κ (a ^ m * b) i * (A.κ (a ^ m * b) i)⁻¹) * (A.κ (a ^ m) (b • i) * A.κ b i) := by ring
      _ = 1 * ((realSignC (A.z (a ^ m) b i))⁻¹ * A.κ (a ^ m * b) i) := by
          rw [mul_inv_cancel₀ hκ_ab, hmul]
      _ = A.κ (a ^ m * b) i * ((realSignC (A.z (a ^ m) b i))⁻¹ * ((A.κ b i)⁻¹ * A.κ b i)) := by
          rw [inv_mul_cancel₀ hκ_b]; ring
      _ = A.κ (a ^ m * b) i * (((realSignC (A.z (a ^ m) b i))⁻¹ * (A.κ b i)⁻¹) * A.κ b i) := by ring
  have hmat : A.sInv (a ^ m * b) i * hPow m (b • i) =
      realSignC (A.z (a ^ m) b i) • (rPow m b i * A.sInv b i) := by
    have hc := congrArg (fun M => A.sInv (a ^ m * b) i * M * A.sInv b i) (h_comp_pow m b i)
    simp only [Matrix.mul_smul, Matrix.smul_mul] at hc
    have hlhs : A.sInv (a ^ m * b) i * (hPow m (b • i) * A.s b i) * A.sInv b i =
        A.sInv (a ^ m * b) i * hPow m (b • i) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, A.hs_inv_right b i, Matrix.mul_one]
    have hrhs : A.sInv (a ^ m * b) i * (A.s (a ^ m * b) i * rPow m b i) * A.sInv b i =
        rPow m b i * A.sInv b i := by
      rw [← Matrix.mul_assoc (A.sInv (a ^ m * b) i), A.hs_inv (a ^ m * b) i, Matrix.one_mul]
    rw [hlhs, hrhs] at hc
    exact hc
  rw [smul_mul_smul_comm, hκ_rel, Matrix.mul_assoc, hmat, Matrix.mul_smul, smul_smul]
  have hsc : (realSignC (A.z (a ^ m) b i))⁻¹ * (A.κ b i)⁻¹ * realSignC (A.z (a ^ m) b i) =
      (A.κ b i)⁻¹ := by
    calc (realSignC (A.z (a ^ m) b i))⁻¹ * (A.κ b i)⁻¹ * realSignC (A.z (a ^ m) b i)
        = ((realSignC (A.z (a ^ m) b i))⁻¹ * realSignC (A.z (a ^ m) b i)) * (A.κ b i)⁻¹ := by ring
      _ = 1 * (A.κ b i)⁻¹ := by rw [inv_mul_cancel₀ hε]
      _ = (A.κ b i)⁻¹ := one_mul _
  rw [hsc, ← Matrix.mul_assoc, ← hγ_cross_pow m b i]

/-! ### 2. Subdirect product of nonabelian simple groups (Section 4, Proposition 4.1) -/

/-- **Section 4 (Proposition 4.1 — subdirect product of nonabelian simple groups):**
Any subgroup `G ≤ (Fin k → S)` of a finite power of a nonabelian simple group `S` with surjective
coordinate projections decomposes into `m` independent diagonal blocks on which `G` surjects onto
the full `m`-fold product `Fin m → S`. -/
theorem subdirect_simple_diagonal_blocks {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (k : ℕ) (G : Subgroup (Fin k → S))
    (hsurj : ∀ j : Fin k, Function.Surjective (fun g : G => g.1 j)) :
    ∃ (m : ℕ) (blockOf : Fin k → Fin m) (rep : Fin m → Fin k) (iso : Fin k → (S ≃* S)),
      (∀ b : Fin m, blockOf (rep b) = b) ∧
      (∀ j : Fin k, ∀ g : G, g.1 j = iso j (g.1 (rep (blockOf j)))) ∧
      Function.Surjective (fun g : G => fun b : Fin m => g.1 (rep b)) := by
  classical
  let rel : Fin k → Fin k → Prop := fun j₁ j₂ =>
    ∃ φ : S ≃* S, ∀ g : G, g.1 j₂ = φ (g.1 j₁)
  have hrel_equiv : Equivalence rel :=
    { refl := fun _ => ⟨MulEquiv.refl S, fun _ => rfl⟩
      symm := fun ⟨φ, hφ⟩ => ⟨φ.symm, fun g => by rw [hφ g, MulEquiv.symm_apply_apply]⟩
      trans := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ => ⟨φ₁.trans φ₂, fun g => by rw [h₂ g, h₁ g]; rfl⟩ }
  let st : Setoid (Fin k) := ⟨rel, hrel_equiv⟩
  let Q := Quotient st
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let m : ℕ := Fintype.card Q
  let blockOf : Fin k → Fin m := fun j => eQ (Quotient.mk st j)
  let rep : Fin m → Fin k := fun b => Classical.choose (Quotient.exists_rep (eQ.symm b))
  have hrep_mk : ∀ b : Fin m, Quotient.mk st (rep b) = eQ.symm b :=
    fun b => Classical.choose_spec (Quotient.exists_rep (eQ.symm b))
  have hblock_rep : ∀ b : Fin m, blockOf (rep b) = b := by
    intro b
    dsimp only [blockOf]
    rw [hrep_mk b, Equiv.apply_symm_apply]
  have hrel_rep : ∀ j : Fin k, rel (rep (blockOf j)) j := by
    intro j
    apply Quotient.exact (s := st)
    rw [hrep_mk (blockOf j)]
    dsimp only [blockOf]
    exact Equiv.symm_apply_apply eQ (Quotient.mk st j)
  let iso : Fin k → (S ≃* S) := fun j => Classical.choose (hrel_rep j)
  have hiso : ∀ j : Fin k, ∀ g : G, g.1 j = iso j (g.1 (rep (blockOf j))) :=
    fun j => Classical.choose_spec (hrel_rep j)
  let π : (Fin k → S) →* (Fin m → S) :=
    { toFun := fun f b => f (rep b)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let H : Subgroup (Fin m → S) := G.map π
  have hH_surj : ∀ b : Fin m, Function.Surjective (fun h : H => h.1 b) := by
    intro b s
    rcases hsurj (rep b) s with ⟨⟨g, hg⟩, hgs⟩
    exact ⟨⟨π g, g, hg, rfl⟩, hgs⟩
  have hH_nograph : ∀ b₁ b₂ : Fin m, b₁ ≠ b₂ → ∀ φ : S ≃* S,
      ¬ ∀ h : H, h.1 b₂ = φ (h.1 b₁) := by
    intro b₁ b₂ hne φ hall
    have hrel_b : rel (rep b₁) (rep b₂) :=
      ⟨φ, fun ⟨g, hg⟩ => hall ⟨π g, g, hg, rfl⟩⟩
    have hmk_eq : Quotient.mk st (rep b₁) = Quotient.mk st (rep b₂) :=
      Quotient.sound hrel_b
    have hb_eq : b₁ = b₂ := by
      rw [← hblock_rep b₁, ← hblock_rep b₂]
      exact congrArg eQ hmk_eq
    exact hne hb_eq
  have hH_top : H = ⊤ :=
    goursat_product_simple_surjective hsimple hnonab m H hH_surj hH_nograph
  refine ⟨m, blockOf, rep, iso, hblock_rep, hiso, ?_⟩
  intro y
  have hy : y ∈ H := hH_top ▸ Subgroup.mem_top y
  rcases hy with ⟨g, hg, hgy⟩
  exact ⟨⟨g, hg⟩, hgy⟩

/-! ### 3. Lifting surjectivity to a perfect central cover (Section 6, Lemma 6.1) -/

/-- **Section 6 (Lemma 6.1 — lifting product surjectivity from `SO(3)^m` to `SU(2)^m`):**
If `π : SU2 →* SO3` has central kernel and `SU2` is perfect, then any subgroup `G ≤ (Fin m → SU2)`
surjecting onto `Fin m → SO3` via `π` must equal `⊤`. -/
theorem perfect_central_cover_product_surjective {SU2 SO3 : Type*} [Group SU2] [Group SO3]
    (π : SU2 →* SO3)
    (hker_central : ∀ z : SU2, π z = 1 → ∀ x : SU2, z * x = x * z)
    (hperfect : Subgroup.closure { c : SU2 | ∃ a b : SU2, c = a * b * a⁻¹ * b⁻¹ } = ⊤)
    (m : ℕ) (G : Subgroup (Fin m → SU2))
    (hproj_surj : Function.Surjective (fun g : G => fun j : Fin m => π (g.1 j))) :
    G = ⊤ := by
  classical
  have hcomm_mem : ∀ a b : Fin m → SU2, a * b * a⁻¹ * b⁻¹ ∈ G := by
    intro a b
    rcases hproj_surj (fun j => π (a j)) with ⟨⟨g₁, hg₁⟩, h₁⟩
    rcases hproj_surj (fun j => π (b j)) with ⟨⟨g₂, hg₂⟩, h₂⟩
    have heq : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = a * b * a⁻¹ * b⁻¹ := by
      funext j
      have h1j : π (g₁ j) = π (a j) := congrFun h₁ j
      have h2j : π (g₂ j) = π (b j) := congrFun h₂ j
      let z₁ : SU2 := g₁ j * (a j)⁻¹
      let z₂ : SU2 := g₂ j * (b j)⁻¹
      have hz₁_ker : π z₁ = 1 := by simp [z₁, map_mul, map_inv, h1j]
      have hz₂_ker : π z₂ = 1 := by simp [z₂, map_mul, map_inv, h2j]
      have hz₁_inv_ker : π z₁⁻¹ = 1 := by simp [map_inv, hz₁_ker]
      have hz₂_inv_ker : π z₂⁻¹ = 1 := by simp [map_inv, hz₂_ker]
      have hg₁_eq : g₁ j = z₁ * a j := by simp [z₁]
      have hg₂_eq : g₂ j = z₂ * b j := by simp [z₂]
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [hg₁_eq, hg₂_eq, mul_inv_rev z₁ (a j), mul_inv_rev z₂ (b j)]
      have hcomm1 : a j * z₂ = z₂ * a j := (hker_central z₂ hz₂_ker (a j)).symm
      have hcomm2 : (a j * b j * (a j)⁻¹) * z₁⁻¹ = z₁⁻¹ * (a j * b j * (a j)⁻¹) :=
        (hker_central z₁⁻¹ hz₁_inv_ker (a j * b j * (a j)⁻¹)).symm
      have hcomm3 : z₂ * z₁⁻¹ = z₁⁻¹ * z₂ := hker_central z₂ hz₂_ker z₁⁻¹
      have hcomm4 : z₂ * (a j * b j * (a j)⁻¹ * (b j)⁻¹) =
          (a j * b j * (a j)⁻¹ * (b j)⁻¹) * z₂ :=
        hker_central z₂ hz₂_ker (a j * b j * (a j)⁻¹ * (b j)⁻¹)
      calc z₁ * a j * (z₂ * b j) * ((a j)⁻¹ * z₁⁻¹) * ((b j)⁻¹ * z₂⁻¹)
          = z₁ * (a j * z₂) * b j * (a j)⁻¹ * z₁⁻¹ * (b j)⁻¹ * z₂⁻¹ := by group
        _ = z₁ * (z₂ * a j) * b j * (a j)⁻¹ * z₁⁻¹ * (b j)⁻¹ * z₂⁻¹ := by rw [hcomm1]
        _ = z₁ * z₂ * ((a j * b j * (a j)⁻¹) * z₁⁻¹) * (b j)⁻¹ * z₂⁻¹ := by group
        _ = z₁ * z₂ * (z₁⁻¹ * (a j * b j * (a j)⁻¹)) * (b j)⁻¹ * z₂⁻¹ := by rw [hcomm2]
        _ = z₁ * (z₂ * z₁⁻¹) * (a j * b j * (a j)⁻¹ * (b j)⁻¹) * z₂⁻¹ := by group
        _ = z₁ * (z₁⁻¹ * z₂) * (a j * b j * (a j)⁻¹ * (b j)⁻¹) * z₂⁻¹ := by rw [hcomm3]
        _ = (z₂ * (a j * b j * (a j)⁻¹ * (b j)⁻¹)) * z₂⁻¹ := by group
        _ = ((a j * b j * (a j)⁻¹ * (b j)⁻¹) * z₂) * z₂⁻¹ := by rw [hcomm4]
        _ = a j * b j * (a j)⁻¹ * (b j)⁻¹ := by group
    rw [← heq]
    exact G.mul_mem (G.mul_mem (G.mul_mem hg₁ hg₂) (G.inv_mem hg₁)) (G.inv_mem hg₂)
  let single : Fin m → SU2 → (Fin m → SU2) := fun j x => Pi.mulSingle (M := fun _ => SU2) j x
  have hsingle_mem : ∀ (j : Fin m) (x : SU2), single j x ∈ G := by
    intro j
    let Sj : Subgroup SU2 :=
      { carrier := { x : SU2 | single j x ∈ G }
        one_mem' := by show single j 1 ∈ G; simp [single, G.one_mem]
        mul_mem' := fun {x y} hx hy => by
          show single j (x * y) ∈ G
          have hmul : single j (x * y) = single j x * single j y := by
            funext i
            by_cases h : i = j
            · subst h; simp [single]
            · simp [single, Pi.mulSingle_eq_of_ne h]
          rw [hmul]
          exact G.mul_mem hx hy
        inv_mem' := fun {x} hx => by
          show single j x⁻¹ ∈ G
          have hinv : single j x⁻¹ = (single j x)⁻¹ := by
            funext i
            by_cases h : i = j
            · subst h; simp [single]
            · simp [single, Pi.mulSingle_eq_of_ne h]
          rw [hinv]
          exact G.inv_mem hx }
    have hSj_top : Sj = ⊤ := by
      rw [eq_top_iff, ← hperfect, Subgroup.closure_le]
      rintro c ⟨u, v, rfl⟩
      show single j (u * v * u⁻¹ * v⁻¹) ∈ G
      have hms : single j (u * v * u⁻¹ * v⁻¹) =
          single j u * single j v * (single j u)⁻¹ * (single j v)⁻¹ := by
        funext i
        by_cases h : i = j
        · subst h; simp [single]
        · simp [single, Pi.mulSingle_eq_of_ne h]
      rw [hms]
      exact hcomm_mem (single j u) (single j v)
    intro x
    have hx : x ∈ Sj := hSj_top ▸ Subgroup.mem_top x
    exact hx
  rw [eq_top_iff]
  intro f _
  have hlist_prod_apply : ∀ (L : List (Fin m)), L.Nodup → ∀ i : Fin m,
      ((L.map fun j => single j (f j)).prod) i = if i ∈ L then f i else 1 := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a tl ihL =>
      intro hnd i
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons]
      rw [ihL hnd.2 i]
      by_cases hia : i = a
      · subst hia; simp [single, hnd.1]
      · simp [single, hia]
  have hf_eq : ((List.finRange m).map fun j => single j (f j)).prod = f := by
    funext i
    rw [hlist_prod_apply (List.finRange m) (List.nodup_finRange m) i]
    simp [List.mem_finRange]
  rw [← hf_eq]
  refine G.list_prod_mem fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
  exact hsingle_mem j (f j)

/-! ### 4. Orbit fixed-space vanishing for Cases 1 & 2 of Eq. (6.2) (Section 6) -/

/-- **Section 6 (Eq. (6.2), Case `d > 0`):**
If `H_L ≤ H_E` acts trivially on `R` and the commutator subgroup `[H_L, H_L]` has no nonzero fixed
vectors in `P`, then `(P ⊗ R)` twisted by any character `ξ : H_E →* ℂˣ` has no nonzero `H_E`-fixed
vectors. -/
theorem tensor_fixed_zero_of_left_fixed_free
    {H_E P R : Type*} [Group H_E]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (H_L : Subgroup H_E)
    (ρ_P : H_E →* (P →ₗ[ℂ] P)) (ξ : H_E →* ℂˣ) (ρ_R : H_E →* (R →ₗ[ℂ] R))
    (hR_triv : ∀ h : H_L, ρ_R h.1 = LinearMap.id)
    (hP_free : ∀ v : P,
      (∀ a b : H_L, ρ_P (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) v = v) → v = 0)
    (t : TensorProduct ℂ P R)
    (hfix : ∀ h : H_E, ((ξ h : ℂ) • TensorProduct.map (ρ_P h) (ρ_R h)) t = t) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ R
  let ι := Module.Basis.ofVectorSpaceIndex ℂ R
  let coord : ι → (R →ₗ[ℂ] ℂ) := fun i => (Finsupp.lapply i).comp b.repr.toLinearMap
  let proj : ι → (TensorProduct ℂ P R →ₗ[ℂ] P) := fun i =>
    (TensorProduct.rid ℂ P).toLinearMap.comp (TensorProduct.map LinearMap.id (coord i))
  have hproj_tmul : ∀ (i : ι) (p : P) (r : R), proj i (p ⊗ₜ[ℂ] r) = (b.repr r i) • p := by
    intro i p r
    simp [proj, coord, TensorProduct.rid_tmul]
  have hproj_comm : ∀ (i : ι) (g : H_E) (x : TensorProduct ℂ P R),
      proj i (TensorProduct.map (ρ_P g) LinearMap.id x) = ρ_P g (proj i x) := by
    intro i g x
    induction x using TensorProduct.inductionOn with
    | tmul p r =>
      simp [TensorProduct.map_tmul, hproj_tmul, map_smul]
    | add x y ihx ihy =>
      simp [map_add, ihx, ihy]
  have hproj_zero : ∀ i : ι, proj i t = 0 := by
    intro i
    apply hP_free (proj i t)
    intro a c
    let g : H_E := a.1 * c.1 * a.1⁻¹ * c.1⁻¹
    have hg_mem : g ∈ H_L :=
      H_L.mul_mem (H_L.mul_mem (H_L.mul_mem a.2 c.2) (H_L.inv_mem a.2)) (H_L.inv_mem c.2)
    have hξg : (ξ g : ℂ) = 1 := by
      have hu : ξ g = 1 := by
        simp only [g, map_mul, map_inv]
        calc ξ a.1 * ξ c.1 * (ξ a.1)⁻¹ * (ξ c.1)⁻¹
            = (ξ a.1 * (ξ a.1)⁻¹) * (ξ c.1 * (ξ c.1)⁻¹) := by ac_rfl
          _ = 1 * 1 := by rw [mul_inv_cancel, mul_inv_cancel]
          _ = 1 := mul_one 1
      simp [hu]
    have hRg : ρ_R g = LinearMap.id := hR_triv ⟨g, hg_mem⟩
    have ht_fix : TensorProduct.map (ρ_P g) LinearMap.id t = t := by
      have h1 := hfix g
      rw [hξg, one_smul, hRg] at h1
      exact h1
    rw [← hproj_comm i g t, ht_fix]
  have hreconstruct : ∀ x : TensorProduct ℂ P R,
      ∃ s : Finset ι, (∀ i ∉ s, proj i x = 0) ∧
        x = ∑ i ∈ s, (proj i x) ⊗ₜ[ℂ] b i := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul p r =>
      refine ⟨(b.repr r).support, ?_, ?_⟩
      · intro i hi
        rw [hproj_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
      · have hr : ∑ i ∈ (b.repr r).support, (b.repr r i) • b i = r := by
          have hlin := b.linearCombination_repr r
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
          exact hlin
        conv_lhs => rw [← hr]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hproj_tmul, TensorProduct.smul_tmul]
    | add x y ihx ihy =>
      rcases ihx with ⟨sx, hsx0, hx_eq⟩
      rcases ihy with ⟨sy, hsy0, hy_eq⟩
      refine ⟨sx ∪ sy, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_union, not_or] at hi
        rw [map_add, hsx0 i hi.1, hsy0 i hi.2, add_zero]
      · have hx' : x = ∑ i ∈ sx ∪ sy, (proj i x) ⊗ₜ[ℂ] b i := by
          conv_lhs => rw [hx_eq]
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          rw [hsx0 i hi, TensorProduct.zero_tmul]
        have hy' : y = ∑ i ∈ sx ∪ sy, (proj i y) ⊗ₜ[ℂ] b i := by
          conv_lhs => rw [hy_eq]
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          rw [hsy0 i hi, TensorProduct.zero_tmul]
        conv_lhs => rw [hx', hy']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, TensorProduct.add_tmul]
  rcases hreconstruct t with ⟨s, _, ht_eq⟩
  rw [ht_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hproj_zero i, TensorProduct.zero_tmul]

/-- **Section 6 (Eq. (6.2), Case `d = 0` infinite `δ`):**
If `H_L ≤ H_E` acts trivially on `R` and `ξ|_{H_L}` is nontrivial, then `ξ ⊗ R` has no nonzero
`H_E`-fixed vectors. -/
theorem scalar_nontriv_fixed_zero
    {H_E R : Type*} [Group H_E] [AddCommGroup R] [Module ℂ R]
    (H_L : Subgroup H_E)
    (ξ : H_E →* ℂˣ) (ρ_R : H_E →* (R →ₗ[ℂ] R))
    (hR_triv : ∀ h : H_L, ρ_R h.1 = LinearMap.id)
    (hξ_nontriv : ∃ h : H_L, (ξ h.1 : ℂ) ≠ 1)
    (v : R)
    (hfix : ∀ h : H_E, ((ξ h : ℂ) • ρ_R h) v = v) :
    v = 0 := by
  rcases hξ_nontriv with ⟨h, hne⟩
  have h1 := hfix h.1
  rw [hR_triv h] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
  have hsub : ((ξ h.1 : ℂ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-! ### 5. Compact subrepresentation extension and odd-weight vanishing (Section 7, Theorem 1.3) -/

/-- **Section 7 (Theorem 1.3 — extending `C`-subrepresentations to `G`-subrepresentations):**
If `C` is Zariski-dense in `K_ker` (for submodule stability) and `G = d(ℂˣ) · K_ker` where `d(z)`
acts by the scalar `z ^ w`, then every `C`-stable subspace `W` is `G`-stable. -/
theorem compact_subrep_extends_to_global
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (K_ker C : Subgroup G)
    (d : ℂˣ →* G)
    (hG_gen : ∀ g : G, ∃ (z : ℂˣ) (k : K_ker), g = d z * k.1)
    (ρ : G →* (V →ₗ[ℂ] V)) (w : ℤ)
    (hd_act : ∀ (z : ℂˣ) (v : V), ρ (d z) v = ((z : ℂ) ^ w) • v)
    (hC_sub_dense : ∀ W : Submodule ℂ V,
      (∀ c : C, ∀ v ∈ W, ρ c.1 v ∈ W) → (∀ k : K_ker, ∀ v ∈ W, ρ k.1 v ∈ W))
    (W : Submodule ℂ V) (hW : ∀ c : C, ∀ v ∈ W, ρ c.1 v ∈ W) :
    ∀ g : G, ∀ v ∈ W, ρ g v ∈ W := by
  have hWK : ∀ k : K_ker, ∀ v ∈ W, ρ k.1 v ∈ W := hC_sub_dense W hW
  intro g v hv
  rcases hG_gen g with ⟨z, k, rfl⟩
  rw [map_mul]
  change ρ (d z) (ρ k.1 v) ∈ W
  rw [hd_act z (ρ k.1 v)]
  exact W.smul_mem _ (hWK k v hv)

/-- **Section 7 (Theorem 1.3 — odd-weight `C`-fixed vanishing via `d(-1) ∈ ker χ`):**
When the weight `w` is odd, `d(-1) ∈ K_ker` acts as `-1`, so density of `C ≤ K_ker` forces every
`C`-fixed vector to vanish. -/
theorem compact_odd_weight_fixed_zero
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (K_ker C : Subgroup G)
    (d : ℂˣ →* G) (χ_cyc : G →* ℂˣ)
    (hχ_ker_iff : ∀ g : G, g ∈ K_ker ↔ χ_cyc g = 1)
    (hχ_d : ∀ z : ℂˣ, χ_cyc (d z) = z ^ (2 : ℕ))
    (ρ : G →* (V →ₗ[ℂ] V)) (w : ℤ) (hodd : ¬ Even w)
    (hd_act : ∀ (z : ℂˣ) (v : V), ρ (d z) v = ((z : ℂ) ^ w) • v)
    (hC_dense : ∀ v : V, (∀ c : C, ρ c.1 v = v) ↔ (∀ k : K_ker, ρ k.1 v = v))
    (v : V) (hfix : ∀ c : C, ρ c.1 v = v) :
    v = 0 := by
  have hK : ∀ k : K_ker, ρ k.1 v = v := (hC_dense v).mp hfix
  have hd_neg1_mem : d (-1 : ℂˣ) ∈ K_ker := by
    rw [hχ_ker_iff, hχ_d]
    simp
  have hact := hK ⟨d (-1 : ℂˣ), hd_neg1_mem⟩
  rw [hd_act (-1 : ℂˣ) v] at hact
  have hpow : ((-1 : ℂˣ) : ℂ) ^ w = -1 := by
    have hodd' : Odd w := Int.not_even_iff_odd.mp hodd
    simpa using hodd'.neg_one_zpow (α := ℂ)
  rw [hpow, neg_one_smul] at hact
  have htwo : (2 : ℂ) • v = 0 := by
    calc (2 : ℂ) • v = v + v := two_smul ℂ v
      _ = -v + v := congrArg (· + v) hact.symm
      _ = 0 := neg_add_cancel v
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-! ### 6. Uniqueness of scalar twist and isotypic Hom equivariance (Section 5, Proposition 5.2) -/

/-- **Section 5 (Proposition 5.2 — uniqueness of the scalar twist `θ` on an irreducible type):**
If `P` has no nontrivial self-twist, then any two twists `θ₁, θ₂` realizing `P ⊗ θ_i ≃ S`
must coincide. -/
theorem schur_multiplicity_twist_unique
    {Γ P S : Type*} [Group Γ]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]
    (ρ_P : Γ →* (P →ₗ[ℂ] P)) (ρ_S : Γ →* (S →ₗ[ℂ] S))
    (hno_selftwist : ∀ θ : Γ →* ℂˣ,
      (∃ T : P ≃ₗ[ℂ] P, ∀ g p, T (ρ_P g p) = (θ g : ℂ) • ρ_P g (T p)) →
      ∀ g, θ g = 1)
    (θ₁ θ₂ : Γ →* ℂˣ)
    (e₁ : P ≃ₗ[ℂ] S) (he₁ : ∀ g p, e₁ ((θ₁ g : ℂ) • ρ_P g p) = ρ_S g (e₁ p))
    (e₂ : P ≃ₗ[ℂ] S) (he₂ : ∀ g p, e₂ ((θ₂ g : ℂ) • ρ_P g p) = ρ_S g (e₂ p)) :
    θ₁ = θ₂ := by
  let T : P ≃ₗ[ℂ] P := e₁.trans e₂.symm
  let θ : Γ →* ℂˣ :=
    { toFun := fun g => (θ₁ g)⁻¹ * θ₂ g
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        simp only [map_mul, mul_inv_rev]
        ac_rfl }
  have hT_intertwine : ∀ g p, T (ρ_P g p) = (θ g : ℂ) • ρ_P g (T p) := by
    intro g p
    have h1 : e₁ (ρ_P g p) = ((θ₁ g)⁻¹ : ℂ) • ρ_S g (e₁ p) := by
      have h := he₁ g p
      rw [map_smul] at h
      have hmul := congrArg (fun x => ((θ₁ g)⁻¹ : ℂ) • x) h
      rw [smul_smul, inv_mul_cancel₀ (θ₁ g).ne_zero, one_smul] at hmul
      exact hmul
    have h2 : e₂.symm (ρ_S g (e₁ p)) = (θ₂ g : ℂ) • ρ_P g (T p) := by
      have h := he₂ g (T p)
      have he₂T : e₂ (T p) = e₁ p := e₂.apply_symm_apply (e₁ p)
      rw [he₂T] at h
      have hsym := congrArg e₂.symm h
      rw [e₂.symm_apply_apply] at hsym
      exact hsym.symm
    change e₂.symm (e₁ (ρ_P g p)) = _
    rw [h1, map_smul, h2, smul_smul]
    simp [θ]
  have hθ_one : ∀ g, θ g = 1 := hno_selftwist θ ⟨T, hT_intertwine⟩
  apply MonoidHom.ext
  intro g
  have hg : (θ₁ g)⁻¹ * θ₂ g = 1 := hθ_one g
  exact inv_mul_eq_one.mp hg

/-- **Section 5 (Proposition 5.2 — `Γ_E`-stability and evaluation equivariance of `B = Hom_N(P, M)_θ`):**
If `θ : N →* ℂˣ` is invariant under conjugation by `Γ_E`, then the `θ`-isotypic Hom space `B` is
stable under `f ↦ ρ_M g ∘ f ∘ ρ_P g⁻¹`, and the evaluation map `P ⊗ B → M` is `Γ_E`-equivariant. -/
theorem isotypic_hom_equivariant
    {Γ_E P M : Type*} [Group Γ_E]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
    (N : Subgroup Γ_E) [N.Normal]
    (ρ_P : Γ_E →* (P →ₗ[ℂ] P)) (ρ_M : Γ_E →* (M →ₗ[ℂ] M))
    (θ : N →* ℂˣ)
    (hθ_inv : ∀ (g : Γ_E) (n : N),
      θ ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› n.1 n.2 g⟩ = θ n) :
    (∀ (g : Γ_E) (f : P →ₗ[ℂ] M), f ∈ isotypicHomSubmodule N ρ_P ρ_M θ →
      (ρ_M g ∘ₗ f ∘ₗ ρ_P g⁻¹) ∈ isotypicHomSubmodule N ρ_P ρ_M θ) ∧
    (∀ (g : Γ_E) (p : P) (f : isotypicHomSubmodule N ρ_P ρ_M θ),
      (ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹) (ρ_P g p) = ρ_M g (f.1 p)) := by
  constructor
  · intro g f hf n p
    simp only [LinearMap.comp_apply]
    have hn'_mem : g⁻¹ * n.1 * g ∈ N := by
      have h := Subgroup.Normal.conj_mem ‹N.Normal› n.1 n.2 g⁻¹
      simpa using h
    let n' : N := ⟨g⁻¹ * n.1 * g, hn'_mem⟩
    have hconj_eq : g * n'.1 * g⁻¹ = n.1 := by
      dsimp only [n']; group
    have hθ_eq : θ n' = θ n := by
      have h := hθ_inv g n'
      have hsub : (⟨g * n'.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› n'.1 n'.2 g⟩ : N) = n :=
        Subtype.ext hconj_eq
      rw [hsub] at h
      exact h.symm
    have hM_comm : ρ_M n.1 (ρ_M g (f (ρ_P g⁻¹ p))) = ρ_M g (ρ_M n'.1 (f (ρ_P g⁻¹ p))) := by
      change (ρ_M n.1 * ρ_M g) (f (ρ_P g⁻¹ p)) = (ρ_M g * ρ_M n'.1) (f (ρ_P g⁻¹ p))
      rw [← map_mul, ← map_mul]
      congr 2
      dsimp only [n']; group
    have hP_comm : ρ_P n'.1 (ρ_P g⁻¹ p) = ρ_P g⁻¹ (ρ_P n.1 p) := by
      change (ρ_P n'.1 * ρ_P g⁻¹) p = (ρ_P g⁻¹ * ρ_P n.1) p
      rw [← map_mul, ← map_mul]
      congr 2
      dsimp only [n']; group
    rw [hM_comm, hf n' (ρ_P g⁻¹ p), map_smul, hθ_eq, hP_comm]
  · intro g p f
    simp only [LinearMap.comp_apply]
    have hcancel : ρ_P g⁻¹ (ρ_P g p) = p := by
      change (ρ_P g⁻¹ * ρ_P g) p = p
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hcancel]

/-- **Section 5 (Proposition 5.2 — finite-image `R_o` and constructed residual character `ξ_res`):**
From coset-factored projective representatives `L`, finite-order root-of-unity cochain `c`, and
a nonzero isotypic multiplicity space `B`, proves that `R_o = (c • L).map embedΩ` is a
`MonoidHom` with **finite image** AND constructs the unique residual character homomorphism
`ξ_res : Γ_E →* ℂˣ` directly from `hB_proj`! -/
theorem multiplicity_residual_char_hom_and_finite_image
    {Γ_E B : Type*} [Group Γ_E] [TopologicalSpace Γ_E] [IsTopologicalGroup Γ_E]
    [AddCommGroup B] [Module ℂ B]
    (N_E : Subgroup Γ_E) [N_E.Normal] [Fintype (Γ_E ⧸ N_E)]
    (hNE_open : IsOpen (N_E : Set Γ_E))
    (P : ProjectiveLiftData) (isoΓ : Γ_E ≃* P.Γ) (embedΩ : P.Ω →+* ℂ)
    (hc_cont : Continuous (fun g : Γ_E => embedΩ (P.c (isoΓ g))))
    (hL_factors : ∀ (g : Γ_E) (n : N_E), P.L (isoΓ (g * n.1)) = P.L (isoΓ g))
    (cOrder : ℕ) (hcOrder_pos : 0 < cOrder) (hc_fin : ∀ g, (P.c g) ^ cOrder = 1)
    (ρB : Γ_E →* (B →ₗ[ℂ] B))
    (basisB : B ≃ₗ[ℂ] (Fin P.n → ℂ)) (hB_nontriv : ∃ b : B, b ≠ 0)
    (projScalar : Γ_E → ℂˣ)
    (hB_proj : ∀ (g : Γ_E) (b : B),
      basisB (ρB g b) = (projScalar g : ℂ) • ((P.L (isoΓ g)).map embedΩ).mulVec (basisB b)) :
    let R_o : Γ_E → Matrix (Fin P.n) (Fin P.n) ℂ :=
      fun g => (P.c (isoΓ g) • P.L (isoΓ g)).map embedΩ
    (R_o 1 = 1 ∧ ∀ g₁ g₂, R_o (g₁ * g₂) = R_o g₁ * R_o g₂) ∧
    Set.Finite (Set.range R_o) ∧
    IsOpen { g : Γ_E | R_o g = 1 } ∧
    ∃ ξ_res : Γ_E →* ℂˣ,
      (∀ g, (ξ_res g : ℂ) * embedΩ (P.c (isoΓ g)) = (projScalar g : ℂ)) ∧
      (∀ g b, basisB (ρB g b) = (ξ_res g : ℂ) • (R_o g).mulVec (basisB b)) := by
  classical
  have hcob := cocycle_kill_gives_hom P.L P.ω P.c P.hL_unit P.hc_unit P.hL_cont P.hc_cont
    P.h1 P.hdefect P.hcobound
  let R_o : Γ_E → Matrix (Fin P.n) (Fin P.n) ℂ :=
    fun g => (P.c (isoΓ g) • P.L (isoΓ g)).map embedΩ
  have hmap_one : (1 : Matrix (Fin P.n) (Fin P.n) P.Ω).map embedΩ = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite embedΩ]
  have hmap_mul : ∀ A B : Matrix (Fin P.n) (Fin P.n) P.Ω,
      (A * B).map embedΩ = A.map embedΩ * B.map embedΩ := by
    intro A B; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hR_one : R_o 1 = 1 := by
    simp only [R_o, map_one, hcob.1, hmap_one]
  have hR_mul : ∀ g₁ g₂, R_o (g₁ * g₂) = R_o g₁ * R_o g₂ := by
    intro g₁ g₂
    simp only [R_o, map_mul, hcob.2.1, hmap_mul]
  have hR_unit : ∀ g, IsUnit (R_o g) := by
    intro g
    rcases hcob.2.2.1 (isoΓ g) with ⟨u, hu⟩
    refine ⟨⟨u.1.map embedΩ, u.2.map embedΩ, ?_, ?_⟩, ?_⟩
    · rw [← hmap_mul, u.3, hmap_one]
    · rw [← hmap_mul, u.4, hmap_one]
    · exact congrArg (fun M => M.map embedΩ) hu
  have hc_pow : ∀ g : Γ_E, (embedΩ (P.c (isoΓ g))) ^ cOrder = 1 := by
    intro g; rw [← map_pow, hc_fin (isoΓ g), map_one]
  have hc_ne : ∀ g : Γ_E, embedΩ (P.c (isoΓ g)) ≠ 0 := by
    intro g h0
    have h1 := hc_pow g
    rw [h0, zero_pow (Nat.ne_of_gt hcOrder_pos)] at h1
    exact zero_ne_one h1
  -- Finite image of `R_o`: `embedΩ (c g)` lies in the finite set of `cOrder`-th roots of unity in `ℂ`,
  -- and `L (isoΓ g)` factors through the finite quotient `Γ_E ⧸ N_E`!
  have hfin_c : Set.Finite (Set.range (fun g : Γ_E => embedΩ (P.c (isoΓ g)))) := by
    let poly : Polynomial ℂ := Polynomial.X ^ cOrder - 1
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff cOrder) h0
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_one, Polynomial.coeff_zero] at hcoeff
      have hne0 : cOrder ≠ 0 := Nat.ne_of_gt hcOrder_pos
      simp [hne0] at hcoeff
    refine (poly.roots.toFinset.finite_toSet).subset ?_
    rintro z ⟨g, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
      Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, hc_pow g, sub_self]
  have hfin_L : Set.Finite (Set.range (fun g : Γ_E => (P.L (isoΓ g)).map embedΩ)) := by
    let fQ : (Γ_E ⧸ N_E) → Matrix (Fin P.n) (Fin P.n) ℂ :=
      Quotient.lift (fun g : Γ_E => (P.L (isoΓ g)).map embedΩ) (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ N_E := QuotientGroup.leftRel_apply.mp hrel
        have hg₂ : g₂ = g₁ * (⟨g₁⁻¹ * g₂, hmem⟩ : N_E).1 := by group
        conv_rhs => rw [hg₂, hL_factors g₁ ⟨g₁⁻¹ * g₂, hmem⟩])
    refine (Set.finite_range fQ).subset ?_
    rintro M ⟨g, rfl⟩
    exact ⟨(g : Γ_E ⧸ N_E), rfl⟩
  have hfin_R : Set.Finite (Set.range R_o) := by
    have hsub : Set.range R_o ⊆
        (fun p : ℂ × Matrix (Fin P.n) (Fin P.n) ℂ => p.1 • p.2) ''
          (Set.range (fun g : Γ_E => embedΩ (P.c (isoΓ g))) ×ˢ
            Set.range (fun g : Γ_E => (P.L (isoΓ g)).map embedΩ)) := by
      rintro M ⟨g, rfl⟩
      refine ⟨(embedΩ (P.c (isoΓ g)), (P.L (isoΓ g)).map embedΩ), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, ?_⟩
      ext i j; simp [R_o]
    exact ((hfin_c.prod hfin_L).image _).subset hsub
  -- Prove `R_o` is continuous and therefore `{ g : Γ_E | R_o g = 1 }` is an OPEN subgroup of `Γ_E`!
  have hL_cont : Continuous (fun g : Γ_E => (P.L (isoΓ g)).map embedΩ) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    let U : Set Γ_E := (fun g : Γ_E => g₀⁻¹ * g) ⁻¹' (N_E : Set Γ_E)
    have hU_open : IsOpen U := hNE_open.preimage (continuous_const.mul continuous_id)
    have hg₀_mem : g₀ ∈ U := by
      change g₀⁻¹ * g₀ ∈ N_E
      rw [inv_mul_cancel]; exact N_E.one_mem
    have hev : (fun g : Γ_E => (P.L (isoΓ g)).map embedΩ) =ᶠ[nhds g₀]
        fun _ => (P.L (isoΓ g₀)).map embedΩ := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨U, hU_open.mem_nhds hg₀_mem, fun g hg => ?_⟩
      dsimp only
      have hg_eq : g = g₀ * (⟨g₀⁻¹ * g, hg⟩ : N_E).1 := by group
      conv_lhs => rw [hg_eq, hL_factors g₀ ⟨g₀⁻¹ * g, hg⟩]
    exact continuousAt_const.congr hev.symm
  have hR_cont : Continuous R_o := by
    have hEq : R_o = fun g : Γ_E => (embedΩ (P.c (isoΓ g))) • ((P.L (isoΓ g)).map embedΩ) := by
      funext g; ext i j; simp [R_o]
    rw [hEq]
    exact hc_cont.smul hL_cont
  have hR_open_ker : IsOpen { g : Γ_E | R_o g = 1 } := by
    have hclosed_diff : IsClosed (Set.range R_o \ {1}) := (hfin_R.sdiff).isClosed
    have hpre_eq : R_o ⁻¹' (Set.range R_o \ {1}) = { g : Γ_E | R_o g = 1 }ᶜ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨⟨g, rfl⟩, h⟩⟩
    have hcompl_closed : IsClosed ({ g : Γ_E | R_o g = 1 }ᶜ) := by
      rw [← hpre_eq]
      exact hclosed_diff.preimage hR_cont
    exact isClosed_compl_iff.mp hcompl_closed
  -- Construct `ξ_res g := projScalar g * (embedΩ (c (isoΓ g)))⁻¹` and prove it is a `MonoidHom`!
  let ξ_fun : Γ_E → ℂˣ := fun g => projScalar g * (Units.mk0 (embedΩ (P.c (isoΓ g))) (hc_ne g))⁻¹
  have hξ_mul_c : ∀ g, (ξ_fun g : ℂ) * embedΩ (P.c (isoΓ g)) = (projScalar g : ℂ) := by
    intro g
    simp only [ξ_fun, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc,
      inv_mul_cancel₀ (hc_ne g), mul_one]
  have hB_eq : ∀ g b, basisB (ρB g b) = (ξ_fun g : ℂ) • (R_o g).mulVec (basisB b) := by
    intro g b
    rw [hB_proj g b]
    have hR_smul : R_o g = (embedΩ (P.c (isoΓ g))) • ((P.L (isoΓ g)).map embedΩ) := by
      ext i j; simp [R_o]
    rw [hR_smul, Matrix.smul_mulVec, smul_smul, hξ_mul_c g]
  rcases hB_nontriv with ⟨b₀, hb₀⟩
  have hv₀_ne : basisB b₀ ≠ 0 := fun h0 => hb₀ (basisB.injective (h0.trans (map_zero basisB).symm))
  have hR_mulVec_ne : ∀ g, (R_o g).mulVec (basisB b₀) ≠ 0 := by
    intro g h0
    rcases hR_unit g with ⟨u, hu⟩
    have h1 : u.2.mulVec ((R_o g).mulVec (basisB b₀)) = basisB b₀ := by
      rw [Matrix.mulVec_mulVec, ← hu, u.4, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact hv₀_ne h1.symm
  have hξ_one : ξ_fun 1 = 1 := by
    have h1 := hB_eq 1 b₀
    rw [map_one, Module.End.one_apply, hR_one, Matrix.one_mulVec] at h1
    have hsub : ((ξ_fun 1 : ℂ) - 1) • basisB b₀ = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne))
  have hξ_mul : ∀ g₁ g₂, ξ_fun (g₁ * g₂) = ξ_fun g₁ * ξ_fun g₂ := by
    intro g₁ g₂
    have hL := hB_eq (g₁ * g₂) b₀
    have hR : basisB (ρB (g₁ * g₂) b₀) =
        ((ξ_fun g₁ * ξ_fun g₂ : ℂˣ) : ℂ) • (R_o (g₁ * g₂)).mulVec (basisB b₀) := by
      rw [map_mul]
      change basisB (ρB g₁ (ρB g₂ b₀)) = _
      rw [hB_eq g₁ (ρB g₂ b₀), hB_eq g₂ b₀, Matrix.mulVec_smul, smul_smul,
        Matrix.mulVec_mulVec, ← hR_mul g₁ g₂]
      simp [Units.val_mul]
    have hsub : ((ξ_fun (g₁ * g₂) : ℂ) - ((ξ_fun g₁ * ξ_fun g₂ : ℂˣ) : ℂ)) •
        (R_o (g₁ * g₂)).mulVec (basisB b₀) = 0 := by
      rw [sub_smul, ← hL, ← hR, sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hR_mulVec_ne (g₁ * g₂))))
  let ξ_res : Γ_E →* ℂˣ :=
    { toFun := ξ_fun, map_one' := hξ_one, map_mul' := hξ_mul }
  exact ⟨⟨hR_one, hR_mul⟩, hfin_R, hR_open_ker, ξ_res, hξ_mul_c, hB_eq⟩

/-! ### 7. Normal subgroups of a product of nonabelian simple groups (Section 4, Prop 4.1) -/

/-- **Section 4 (Proposition 4.1 — unique coordinate kernel for any normal subgroup of `S^m`):**
For any nonabelian simple group `S` and any normal subgroup `K ⊴ (Fin m → S)`, there exists a
**UNIQUE** subset `surv : Finset (Fin m)` of surviving coordinates such that
`∀ x : Fin m → S, x ∈ K ↔ ∀ b ∈ surv, x b = 1`. -/
theorem normal_subgroup_simple_product_coord_kernel {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (m : ℕ) (K : Subgroup (Fin m → S)) [K.Normal] :
    ∃! surv : Finset (Fin m), ∀ x : Fin m → S, x ∈ K ↔ ∀ b ∈ surv, x b = 1 := by
  classical
  have hcenter_triv : ∀ z : S, (∀ g : S, z * g = g * z) → z = 1 := by
    let Z : Subgroup S :=
      { carrier := { z : S | ∀ g : S, z * g = g * z }
        one_mem' := fun g => by simp
        mul_mem' := fun {x y} hx hy g => by rw [mul_assoc, hy g, ← mul_assoc, hx g, mul_assoc]
        inv_mem' := fun {x} hx g => by
          have h := hx g
          calc x⁻¹ * g = x⁻¹ * (g * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * g) * x⁻¹ := by rw [← h]
            _ = g * x⁻¹ := by group }
    have hZ_norm : Z.Normal :=
      ⟨fun z hz g h => by
        have hzg := hz g
        have hzh := hz h
        calc g * z * g⁻¹ * h = z * g * g⁻¹ * h := by rw [← hzg]
          _ = z * h := by group
          _ = h * z := hzh
          _ = h * (z * g * g⁻¹) := by group
          _ = h * (g * z * g⁻¹) := by rw [hzg]⟩
    rcases hsimple Z hZ_norm with hbot | htop
    · intro z hz
      have : z ∈ (⊥ : Subgroup S) := hbot ▸ hz
      exact Subgroup.mem_bot.mp this
    · exfalso
      rcases hnonab with ⟨a, b, hab⟩
      have ha : a ∈ Z := htop ▸ Subgroup.mem_top a
      exact hab (ha b)
  let single : Fin m → S → (Fin m → S) := fun b s => Pi.mulSingle (M := fun _ => S) b s
  let killed : Finset (Fin m) := Finset.univ.filter (fun b : Fin m => ∀ s : S, single b s ∈ K)
  let surv : Finset (Fin m) := killedᶜ
  have hsingle_mem_killed : ∀ {b : Fin m} {x : Fin m → S}, x ∈ K → x b ≠ 1 → b ∈ killed := by
    intro b x hx hxb
    let Nb : Subgroup S :=
      { carrier := { s : S | single b s ∈ K }
        one_mem' := by show single b 1 ∈ K; simp [single, K.one_mem]
        mul_mem' := fun {s t} hs ht => by
          show single b (s * t) ∈ K
          have hm : single b (s * t) = single b s * single b t := by
            funext i
            by_cases h : i = b
            · subst h; simp [single]
            · simp [single, Pi.mulSingle_eq_of_ne h]
          rw [hm]
          exact K.mul_mem hs ht
        inv_mem' := fun {s} hs => by
          show single b s⁻¹ ∈ K
          have hi : single b s⁻¹ = (single b s)⁻¹ := by
            funext i
            by_cases h : i = b
            · subst h; simp [single]
            · simp [single, Pi.mulSingle_eq_of_ne h]
          rw [hi]
          exact K.inv_mem hs }
    have hNb_norm : Nb.Normal :=
      ⟨fun s hs g => by
        show single b (g * s * g⁻¹) ∈ K
        have hc : single b (g * s * g⁻¹) = single b g * single b s * (single b g)⁻¹ := by
          funext i
          by_cases h : i = b
          · subst h; simp [single]
          · simp [single, Pi.mulSingle_eq_of_ne h]
        rw [hc]
        exact Subgroup.Normal.conj_mem ‹K.Normal› (single b s) hs (single b g)⟩
    have hNb_ne_bot : Nb ≠ ⊥ := by
      intro hbot
      have hxb_z : ∀ g : S, x b * g = g * x b := by
        intro g
        have hcomm_K : single b g * x * (single b g)⁻¹ * x⁻¹ ∈ K :=
          K.mul_mem (Subgroup.Normal.conj_mem ‹K.Normal› x hx (single b g)) (K.inv_mem hx)
        have hcomm_eq : single b g * x * (single b g)⁻¹ * x⁻¹ =
            single b (g * x b * g⁻¹ * (x b)⁻¹) := by
          funext i
          by_cases h : i = b
          · subst h; simp [single]
          · simp [single, Pi.mulSingle_eq_of_ne h]
        rw [hcomm_eq] at hcomm_K
        have hmem_bot : g * x b * g⁻¹ * (x b)⁻¹ ∈ (⊥ : Subgroup S) := hbot ▸ hcomm_K
        have h1 : g * x b * g⁻¹ * (x b)⁻¹ = 1 := Subgroup.mem_bot.mp hmem_bot
        calc x b * g = (g * x b * g⁻¹ * (x b)⁻¹)⁻¹ * (g * x b) := by group
          _ = 1⁻¹ * (g * x b) := by rw [h1]
          _ = g * x b := by simp
      exact hxb (hcenter_triv (x b) hxb_z)
    have hNb_top : Nb = ⊤ := (hsimple Nb hNb_norm).resolve_left hNb_ne_bot
    simp only [killed, Finset.mem_filter, Finset.mem_univ, true_and]
    intro s
    have : s ∈ Nb := hNb_top ▸ Subgroup.mem_top s
    exact this
  have hsurv_iff : ∀ x : Fin m → S, x ∈ K ↔ ∀ b ∈ surv, x b = 1 := by
    intro x
    constructor
    · intro hx b hb
      by_contra hne
      have hk : b ∈ killed := hsingle_mem_killed hx hne
      exact (Finset.mem_compl.mp hb) hk
    · intro htriv
      have hlist_prod_apply : ∀ (L : List (Fin m)), L.Nodup → ∀ i : Fin m,
          ((L.map fun b => single b (x b)).prod) i = if i ∈ L then x i else 1 := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons a tl ihL =>
          intro hnd i
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons]
          rw [ihL hnd.2 i]
          by_cases hia : i = a
          · subst hia; simp [single, hnd.1]
          · simp [single, hia]
      have hx_eq : ((killed.toList).map fun b => single b (x b)).prod = x := by
        funext i
        rw [hlist_prod_apply killed.toList (Finset.nodup_toList killed) i]
        by_cases hi : i ∈ killed
        · simp [Finset.mem_toList, hi]
        · have his : i ∈ surv := Finset.mem_compl.mpr hi
          simp [Finset.mem_toList, hi, htriv i his]
      rw [← hx_eq]
      refine K.list_prod_mem fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hbk : b ∈ killed := Finset.mem_toList.mp hb
      exact (Finset.mem_filter.mp hbk).2 (x b)
  refine ⟨surv, hsurv_iff, ?_⟩
  intro surv' hsurv'
  rcases hnonab with ⟨a, b, hab⟩
  have hs_ne : a * b * a⁻¹ * b⁻¹ ≠ 1 := by
    intro h1; apply hab
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h1]
      _ = b * a := one_mul _
  let s₀ : S := a * b * a⁻¹ * b⁻¹
  ext c
  constructor
  · intro hc
    by_contra hnc
    have hmemK : single c s₀ ∈ K := (hsurv_iff (single c s₀)).mpr fun j hj => by
      have hne : j ≠ c := fun h => hnc (h ▸ hj)
      simp [single, Pi.mulSingle_eq_of_ne hne]
    have h1 := (hsurv' (single c s₀)).mp hmemK c hc
    simp [single] at h1
    exact hs_ne h1
  · intro hc
    by_contra hnc
    have hmemK : single c s₀ ∈ K := (hsurv' (single c s₀)).mpr fun j hj => by
      have hne : j ≠ c := fun h => hnc (h ▸ hj)
      simp [single, Pi.mulSingle_eq_of_ne hne]
    have h1 := (hsurv_iff (single c s₀)).mp hmemK c hc
    simp [single] at h1
    exact hs_ne h1

/-! ### 8. Equivariant Schur evaluation + induction equivalence (Section 5, Prop 5.2) -/

/-- **Section 5 (Proposition 5.2 — concrete equivariant Schur evaluation and induction):**
Given bijective Schur evaluation `P ⊗ Hom_N(P, M)_θ ≃ M`, basis `basisB` intertwining the
conjugation action on `Hom_N(P, M)_θ` with `ξ_res • R_hom`, and an induction isomorphism
`T_o ≃ Ind_{Γ_E}^{Γ_D}(M)`, derives the concrete `Γ_D`-equivariant isomorphism
`T_o ≃ Ind_{Γ_E}^{Γ_D}(P ⊗ ξ_res ⊗ R_hom)` directly in pure Mathlib! -/
theorem schur_eval_and_induced_equiv
    {Γ_D Γ_E P M T_o : Type*} [Group Γ_D] [Group Γ_E]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup T_o] [Module ℂ T_o]
    (ι : Γ_E →* Γ_D) (N : Subgroup Γ_E) [N.Normal]
    (ρ_P : Γ_E →* (P →ₗ[ℂ] P)) (ρ_M : Γ_E →* (M →ₗ[ℂ] M)) (ρ_T : Γ_D →* (T_o →ₗ[ℂ] T_o))
    (θ : N →* ℂˣ)
    (hθ_inv : ∀ (g : Γ_E) (n : N),
      θ ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹_› n.1 n.2 g⟩ = θ n)
    (heval_bij : Function.Bijective (isotypicEvalMap N ρ_P ρ_M θ))
    {R_dim : ℕ}
    (basisB : isotypicHomSubmodule N ρ_P ρ_M θ ≃ₗ[ℂ] (Fin R_dim → ℂ))
    (R_hom : Γ_E →* Matrix (Fin R_dim) (Fin R_dim) ℂ)
    (ξ_res : Γ_E →* ℂˣ)
    (hB_action : ∀ (g : Γ_E) (f : isotypicHomSubmodule N ρ_P ρ_M θ)
      (hmem : (ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹) ∈ isotypicHomSubmodule N ρ_P ρ_M θ),
      basisB ⟨ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹, hmem⟩ = (ξ_res g : ℂ) • (R_hom g).mulVec (basisB f))
    (indEquiv : T_o ≃ₗ[ℂ] InducedRepSpace ι ρ_M)
    (hindEquiv_eqv : ∀ (g : Γ_D) (v : T_o),
      indEquiv (ρ_T g v) = indRepAction ι ρ_M g (indEquiv v)) :
    ∃ e : T_o ≃ₗ[ℂ] InducedRepSpace ι (twistedMatrixTensorRep ρ_P R_hom ξ_res),
      ∀ (g : Γ_D) (v : T_o),
        e (ρ_T g v) = indRepAction ι (twistedMatrixTensorRep ρ_P R_hom ξ_res) g (e v) := by
  have hB_eqv := isotypic_hom_equivariant N ρ_P ρ_M θ hθ_inv
  let eEval : TensorProduct ℂ P (isotypicHomSubmodule N ρ_P ρ_M θ) ≃ₗ[ℂ] M :=
    LinearEquiv.ofBijective (isotypicEvalMap N ρ_P ρ_M θ) heval_bij
  let eM : M ≃ₗ[ℂ] TensorProduct ℂ P (Fin R_dim → ℂ) :=
    eEval.symm.trans (TensorProduct.congr (LinearEquiv.refl ℂ P) basisB)
  have heM_eqv : ∀ (g : Γ_E) (x : M),
      eM (ρ_M g x) = twistedMatrixTensorRep ρ_P R_hom ξ_res g (eM x) := by
    intro g x
    obtain ⟨t, rfl⟩ := eEval.surjective x
    induction t using TensorProduct.inductionOn with
    | tmul p f =>
      have hf_mem : (ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹) ∈ isotypicHomSubmodule N ρ_P ρ_M θ :=
        hB_eqv.1 g f.1 f.2
      let fg : isotypicHomSubmodule N ρ_P ρ_M θ := ⟨ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹, hf_mem⟩
      have hact_eval : ρ_M g (eEval (p ⊗ₜ[ℂ] f)) = eEval ((ρ_P g p) ⊗ₜ[ℂ] fg) := by
        change ρ_M g (f.1 p) = (ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹) (ρ_P g p)
        exact (hB_eqv.2 g p f).symm
      rw [hact_eval]
      simp only [eM, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      rw [hB_action g f hf_mem, TensorProduct.tmul_smul]
      rfl
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
  have heM_symm_eqv : ∀ (g : Γ_E) (y : TensorProduct ℂ P (Fin R_dim → ℂ)),
      eM.symm (twistedMatrixTensorRep ρ_P R_hom ξ_res g y) = ρ_M g (eM.symm y) := by
    intro g y
    apply eM.injective
    rw [eM.apply_symm_apply, heM_eqv g (eM.symm y), eM.apply_symm_apply]
  let eInd : InducedRepSpace ι ρ_M ≃ₗ[ℂ]
      InducedRepSpace ι (twistedMatrixTensorRep ρ_P R_hom ξ_res) :=
    { toFun := fun f => ⟨fun x => eM (f.1 x), fun x h => by
        dsimp only; rw [f.2 x h, heM_eqv h⁻¹ (f.1 x)]⟩
      invFun := fun f => ⟨fun x => eM.symm (f.1 x), fun x h => by
        dsimp only; rw [f.2 x h, heM_symm_eqv h⁻¹ (f.1 x)]⟩
      left_inv := fun f => Subtype.ext (funext fun x => eM.symm_apply_apply (f.1 x))
      right_inv := fun f => Subtype.ext (funext fun x => eM.apply_symm_apply (f.1 x))
      map_add' := fun f₁ f₂ => Subtype.ext (funext fun x => eM.map_add (f₁.1 x) (f₂.1 x))
      map_smul' := fun c f => Subtype.ext (funext fun x => eM.map_smul c (f.1 x)) }
  refine ⟨indEquiv.trans eInd, fun g v => ?_⟩
  apply Subtype.ext
  funext x
  change eM ((indEquiv (ρ_T g v)).1 x) = eM ((indEquiv v).1 (g⁻¹ * x))
  rw [hindEquiv_eqv g v]
  rfl

/-! ### 9. Symmetric-power matrix functoriality & general `2 × 2` trace identity (Section 6) -/

private noncomputable def homogEval (m : ℕ) (P u v : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * u ^ (m - k) * v ^ k

private lemma homogEval_zero (P u v : Polynomial ℂ) :
    homogEval 0 P u v = Polynomial.C (P.coeff 0) := by
  simp [homogEval]

private lemma homogEval_one_linear (a c : ℂ) (u v : Polynomial ℂ) :
    homogEval 1 (Polynomial.C a + Polynomial.C c * Polynomial.X) u v =
      Polynomial.C a * u + Polynomial.C c * v := by
  simp [homogEval, Finset.sum_range_succ, Polynomial.coeff_C, Polynomial.coeff_X]

private lemma homogEval_mul {m₁ m₂ : ℕ} {P Q : Polynomial ℂ}
    (hP : ∀ k, m₁ < k → P.coeff k = 0) (hQ : ∀ k, m₂ < k → Q.coeff k = 0)
    (u v : Polynomial ℂ) :
    homogEval (m₁ + m₂) (P * Q) u v = homogEval m₁ P u v * homogEval m₂ Q u v := by
  unfold homogEval
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ k ∈ Finset.range (m₁ + m₂ + 1),
      Polynomial.C ((P * Q).coeff k) * u ^ (m₁ + m₂ - k) * v ^ k =
      ∑ p ∈ Finset.antidiagonal k,
        if p.1 ≤ m₁ ∧ p.2 ≤ m₂ then
          (Polynomial.C (P.coeff p.1) * u ^ (m₁ - p.1) * v ^ p.1) *
          (Polynomial.C (Q.coeff p.2) * u ^ (m₂ - p.2) * v ^ p.2)
        else 0 := by
    intro k _
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    by_cases hle : p.1 ≤ m₁ ∧ p.2 ≤ m₂
    · simp only [hle, and_self, ↓reduceIte, map_mul]
      have hsub : m₁ + m₂ - k = (m₁ - p.1) + (m₂ - p.2) := by omega
      rw [hsub, pow_add, ← hsum, pow_add]
      ring
    · simp only [hle, ↓reduceIte]
      have hor : m₁ < p.1 ∨ m₂ < p.2 := by omega
      rcases hor with h1 | h2
      · rw [hP p.1 h1, zero_mul, map_zero, zero_mul, zero_mul]
      · rw [hQ p.2 h2, mul_zero, map_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun (x : Σ _k : ℕ, ℕ × ℕ) _ _ => x.2)
    (fun x hx hnz => ?_)
    (fun x₁ hx₁ _ x₂ hx₂ _ h => ?_)
    (fun y hy hnz => ?_)
    (fun x _ hnz => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    have hle : x.2.1 ≤ m₁ ∧ x.2.2 ≤ m₂ := by
      by_contra hc; simp [hc] at hnz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    cases x₁ with | mk k₁ p₁ =>
    cases x₂ with | mk k₂ p₂ =>
    dsimp only at h hx₁ hx₂
    subst h
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  · simp only [Finset.mem_product, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y⟩, ?_, ?_, rfl⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
      dsimp only; omega
    · have hle : y.1 ≤ m₁ ∧ y.2 ≤ m₂ := ⟨by omega, by omega⟩
      simpa [hle] using hnz
  · have hle : x.2.1 ≤ m₁ ∧ x.2.2 ≤ m₂ := by
      by_contra hc; simp [hc] at hnz
    simp [hle]

private lemma linear_pow_coeff_zero (a c : ℂ) (n k : ℕ) (hk : n < k) :
    ((Polynomial.C a + Polynomial.C c * Polynomial.X) ^ n).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 : (Polynomial.C a + Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
  exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_pow_le) (by nlinarith)) hk

private lemma homogEval_linear_pow (a c : ℂ) (n : ℕ) (u v : Polynomial ℂ) :
    homogEval n ((Polynomial.C a + Polynomial.C c * Polynomial.X) ^ n) u v =
      (Polynomial.C a * u + Polynomial.C c * v) ^ n := by
  induction n with
  | zero => simp [homogEval]
  | succ n ih =>
    rw [pow_succ, pow_succ, homogEval_mul (linear_pow_coeff_zero a c n)
      (by simpa using linear_pow_coeff_zero a c 1), ih, homogEval_one_linear]

theorem symPow2Mat_one (m : ℕ) : symPow2Mat m 1 = 1 := by
  ext i j
  simp only [symPow2Mat, Matrix.of_apply, Matrix.one_apply,
    show (1 : Fin 2) ≠ (0 : Fin 2) by decide,
    show (0 : Fin 2) ≠ (1 : Fin 2) by decide, ↓reduceIte,
    map_one, map_zero, zero_mul, add_zero, zero_add, one_mul, one_pow,
    Polynomial.coeff_X_pow]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
    simp [hij, hne.symm]

theorem symPow2Mat_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symPow2Mat m (A * B) = symPow2Mat m A * symPow2Mat m B := by
  ext i j
  let uA : Polynomial ℂ := Polynomial.C (A 0 0) + Polynomial.C (A 1 0) * Polynomial.X
  let vA : Polynomial ℂ := Polynomial.C (A 0 1) + Polynomial.C (A 1 1) * Polynomial.X
  let uB : Polynomial ℂ := Polynomial.C (B 0 0) + Polynomial.C (B 1 0) * Polynomial.X
  let vB : Polynomial ℂ := Polynomial.C (B 0 1) + Polynomial.C (B 1 1) * Polynomial.X
  have hm_eq : (m - j.1) + j.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)
  have hhom : homogEval m (uB ^ (m - j.1) * vB ^ j.1) uA vA =
      (Polynomial.C ((A * B) 0 0) + Polynomial.C ((A * B) 1 0) * Polynomial.X) ^ (m - j.1) *
      (Polynomial.C ((A * B) 0 1) + Polynomial.C ((A * B) 1 1) * Polynomial.X) ^ j.1 := by
    have hmul := homogEval_mul (linear_pow_coeff_zero (B 0 0) (B 1 0) (m - j.1))
      (linear_pow_coeff_zero (B 0 1) (B 1 1) j.1) uA vA
    rw [hm_eq] at hmul
    rw [hmul, homogEval_linear_pow, homogEval_linear_pow]
    have hAB0 : Polynomial.C (B 0 0) * uA + Polynomial.C (B 1 0) * vA =
        Polynomial.C ((A * B) 0 0) + Polynomial.C ((A * B) 1 0) * Polynomial.X := by
      simp only [uA, vA, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
      ring
    have hAB1 : Polynomial.C (B 0 1) * uA + Polynomial.C (B 1 1) * vA =
        Polynomial.C ((A * B) 0 1) + Polynomial.C ((A * B) 1 1) * Polynomial.X := by
      simp only [uA, vA, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
      ring
    rw [hAB0, hAB1]
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff i.1) hhom.symm
  change symPow2Mat m (A * B) i j = (homogEval m (uB ^ (m - j.1) * vB ^ j.1) uA vA).coeff i.1 at hcoeff
  rw [hcoeff]
  simp only [homogEval, Polynomial.finsetSum_coeff, mul_assoc, Polynomial.coeff_C_mul,
    Matrix.mul_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    (uB ^ (m - j.1) * vB ^ j.1).coeff k * (uA ^ (m - k) * vA ^ k).coeff i.1) (m + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change symPow2Mat m B k j * symPow2Mat m A i k = symPow2Mat m A i k * symPow2Mat m B k j
  ring

private lemma symPow2TracePoly_sum_geom (m : ℕ) (α β : ℂ) :
    (∑ j : Fin (m + 1), α ^ (m - j.1) * β ^ j.1) = symPow2TracePoly m (α + β) (α * β) := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [symPow2TracePoly]
    | 1 => simp [symPow2TracePoly, Fin.sum_univ_two]
    | m + 2 =>
      rw [symPow2TracePoly, ← ih (m + 1) (by omega), ← ih m (by omega)]
      rw [Fin.sum_univ_eq_sum_range (fun j => α ^ (m + 2 - j) * β ^ j),
          Fin.sum_univ_eq_sum_range (fun j => α ^ (m + 1 - j) * β ^ j),
          Fin.sum_univ_eq_sum_range (fun j => α ^ (m - j) * β ^ j)]
      rw [Finset.sum_range_succ (fun j => α ^ (m + 2 - j) * β ^ j),
          Finset.sum_range_succ' (fun j => α ^ (m + 2 - j) * β ^ j),
          Finset.sum_range_succ (fun j => α ^ (m + 1 - j) * β ^ j),
          mul_add, Finset.mul_sum, Finset.mul_sum]
      have hmid : ∑ k ∈ Finset.range (m + 1),
          ((α + β) * (α ^ (m + 1 - k) * β ^ k) - (α * β) * (α ^ (m - k) * β ^ k)) =
          ∑ k ∈ Finset.range (m + 1), α ^ (m + 2 - k) * β ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : m + 1 - k = (m - k) + 1 := by omega
        have h2 : m + 2 - k = (m - k) + 2 := by omega
        rw [h1, h2]
        ring
      have hsplit : (∑ k ∈ Finset.range (m + 1), (α + β) * (α ^ (m + 1 - k) * β ^ k)) +
          (α + β) * (α ^ 0 * β ^ (m + 1)) -
          ∑ k ∈ Finset.range (m + 1), α * β * (α ^ (m - k) * β ^ k) =
          (∑ k ∈ Finset.range (m + 1),
            ((α + β) * (α ^ (m + 1 - k) * β ^ k) - α * β * (α ^ (m - k) * β ^ k))) +
          (α + β) * (α ^ 0 * β ^ (m + 1)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [show m + 1 - (m + 1) = 0 by omega, show m + 2 - (m + 2) = 0 by omega,
          show m + 2 - 0 = m + 2 by omega]
      have hr : ∑ k ∈ Finset.range (m + 1), α ^ (m + 2 - (k + 1)) * β ^ (k + 1) =
          (∑ k ∈ Finset.range (m + 1), α ^ (m + 2 - k) * β ^ k) -
            α ^ (m + 2) * β ^ 0 + α ^ 1 * β ^ (m + 1) := by
        have hshift := Finset.sum_range_succ' (fun k => α ^ (m + 2 - k) * β ^ k) (m + 1)
        have hlast := Finset.sum_range_succ (fun k => α ^ (m + 2 - k) * β ^ k) (m + 1)
        rw [show m + 2 - (m + 1) = 1 by omega] at hlast
        rw [show m + 2 - 0 = m + 2 by omega] at hshift
        linear_combination hlast - hshift
      rw [hr, hsplit, hmid]
      ring

private lemma symPow2Mat_trace_upper (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U 1 0 = 0) :
    Matrix.trace (symPow2Mat m U) = symPow2TracePoly m (Matrix.trace U) (Matrix.det U) := by
  have htrU : Matrix.trace U = U 0 0 + U 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdetU : Matrix.det U = U 0 0 * U 1 1 := by
    simp [Matrix.det_fin_two, hU]
  rw [htrU, hdetU, ← symPow2TracePoly_sum_geom m (U 0 0) (U 1 1)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [symPow2Mat, Matrix.of_apply, hU, map_zero, zero_mul, add_zero, ← map_pow,
    Polynomial.coeff_C_mul]
  have hlin : ((Polynomial.C (U 0 1) + Polynomial.C (U 1 1) * Polynomial.X) ^ j.1).coeff j.1 =
      U 1 1 ^ j.1 := by
    induction j.1 with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih,
        linear_pow_coeff_zero (U 0 1) (U 1 1) k (k + 1) (by omega)]
      ring
  rw [hlin]

/-- **General `2 × 2` symmetric-power trace identity (including repeated eigenvalues & `m = 0`):**
For EVERY complex `2 × 2` matrix `A`, `Tr(Sym^m(A)) = symPow2TracePoly m (Tr A) (det A)`. -/
theorem symPow2Mat_trace (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symPow2Mat m A) = symPow2TracePoly m (Matrix.trace A) (Matrix.det A) := by
  by_cases h10 : A 1 0 = 0
  · exact symPow2Mat_trace_upper m A h10
  · let Δ : ℂ := (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0
    let sΔ : ℂ := Δ ^ ((1 : ℂ) / 2)
    have hsΔ : sΔ ^ 2 = Δ := by
      by_cases hΔ : Δ = 0
      · simp [sΔ, hΔ]
      · rw [sq, show sΔ * sΔ = Δ ^ ((1 : ℂ) / 2 + (1 : ℂ) / 2) from
          (Complex.cpow_add _ _ hΔ).symm]
        norm_num
    let α : ℂ := (A 0 0 + A 1 1 + sΔ) / 2
    have hchar : (A 0 0 - α) * (A 1 1 - α) = A 0 1 * A 1 0 := by
      have hα : (2 * α - (A 0 0 + A 1 1)) ^ 2 = Δ := by
        have h1 : 2 * α - (A 0 0 + A 1 1) = sΔ := by simp [α]; ring
        rw [h1, hsΔ]
      have hΔdef : Δ = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := rfl
      linear_combination (hα - hΔdef) / 4
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![α - A 1 1, 1; A 1 0, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, (A 1 0)⁻¹; 1, -(α - A 1 1) * (A 1 0)⁻¹]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, h10]; try ring)
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, h10]
    let U : Matrix (Fin 2) (Fin 2) ℂ := Q * A * P
    have hU10 : U 1 0 = 0 := by
      have hQ10 : Q 1 0 = 1 := rfl
      have hQ11 : Q 1 1 = -(α - A 1 1) * (A 1 0)⁻¹ := rfl
      have hP00 : P 0 0 = α - A 1 1 := rfl
      have hP10 : P 1 0 = A 1 0 := rfl
      rw [show U 1 0 = (Q * A) 1 0 * P 0 0 + (Q * A) 1 1 * P 1 0 by
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hQ10, hQ11, hP00, hP10]
      field_simp [h10]
      linear_combination -hchar
    have htr_sym : Matrix.trace (symPow2Mat m A) = Matrix.trace (symPow2Mat m U) := by
      calc Matrix.trace (symPow2Mat m A)
          = Matrix.trace (symPow2Mat m (1 * A)) := by rw [one_mul]
        _ = Matrix.trace (symPow2Mat m (P * Q * A)) := by rw [hPQ]
        _ = Matrix.trace (symPow2Mat m P * symPow2Mat m (Q * A)) := by
            rw [Matrix.mul_assoc, symPow2Mat_mul]
        _ = Matrix.trace (symPow2Mat m (Q * A) * symPow2Mat m P) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (symPow2Mat m U) := by rw [← symPow2Mat_mul]
    have htr_A : Matrix.trace A = Matrix.trace U := by
      calc Matrix.trace A = Matrix.trace (P * Q * A) := by rw [hPQ, one_mul]
        _ = Matrix.trace (P * (Q * A)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Q * A * P) := Matrix.trace_mul_comm P (Q * A)
    have hdet_A : Matrix.det A = Matrix.det U := by
      have hdetPQ : Matrix.det P * Matrix.det Q = 1 := by
        rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      calc Matrix.det A = (Matrix.det P * Matrix.det Q) * Matrix.det A := by rw [hdetPQ, one_mul]
        _ = Matrix.det Q * Matrix.det A * Matrix.det P := by ring
        _ = Matrix.det U := by simp [U, Matrix.det_mul]
    rw [htr_sym, htr_A, hdet_A]
    exact symPow2Mat_trace_upper m U hU10

/-! ### 10. Corner squared-rank uniqueness, commutator fixed-freeness, closed finite-index openness, and residual-line trace splitting -/

/-- **Lemma 2.1 (unique rank-1 split block from `dim e(D ⊗ Ω)e = 1`):**
If `∑ f ∈ S, (rank f)^2 = 1` and `1 ≤ rank f` on `S`, then `S` is a singleton `{f₀}` with `rank f₀ = 1`. -/
theorem unique_block_of_sq_rank_sum_one {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (rank : ι → ℕ) (hpos : ∀ f ∈ S, 1 ≤ rank f) (hsum : ∑ f ∈ S, (rank f) ^ 2 = 1) :
    (∀ f₁ ∈ S, ∀ f₂ ∈ S, f₁ = f₂) ∧ ∀ f ∈ S, rank f = 1 := by
  have hle_card : S.card ≤ 1 := by
    calc S.card = ∑ _f ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ f ∈ S, (rank f) ^ 2 := Finset.sum_le_sum fun f hf => by
          have := hpos f hf; nlinarith
      _ = 1 := hsum
  have huniq : ∀ f₁ ∈ S, ∀ f₂ ∈ S, f₁ = f₂ := Finset.card_le_one.mp hle_card
  refine ⟨huniq, fun f hf => ?_⟩
  have hS_eq : S = {f} := by
    ext g; simp only [Finset.mem_singleton]
    exact ⟨fun hg => huniq g hg f hf, fun hg => hg ▸ hf⟩
  rw [hS_eq, Finset.sum_singleton] at hsum
  have := hpos f hf
  nlinarith

/-- **Closed finite-index subgroup is open** in any topological group (`ℓ`-adic / profinite
without archimedean continuity on `ℂ`!). -/
theorem isOpen_of_isClosed_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hclosed : IsClosed (H : Set G))
    [Fintype (G ⧸ H)] : IsOpen (H : Set G) := by
  classical
  let oneQ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hq_one : ∀ g : G, (g : G ⧸ H) = oneQ ↔ g ∈ H := fun g => by
    simp only [oneQ, QuotientGroup.eq, inv_mem_iff, mul_one]
  have hcompl : (H : Set G)ᶜ =
      ⋃ c ∈ (Finset.univ.filter fun c : G ⧸ H => c ≠ oneQ),
        (fun x => c.out⁻¹ * x) ⁻¹' (H : Set G) := by
    ext g
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_preimage]
    constructor
    · intro hg
      refine ⟨(g : G ⧸ H), fun h1 => hg ((hq_one g).mp h1), ?_⟩
      have hq : ((g : G ⧸ H).out : G ⧸ H) = (g : G ⧸ H) := Quotient.out_eq (g : G ⧸ H)
      exact (QuotientGroup.eq).mp hq
    · rintro ⟨c, hc1, hmem⟩ hg
      have hq : (c.out : G ⧸ H) = (g : G ⧸ H) := (QuotientGroup.eq).mpr hmem
      have hc_eq : (c.out : G ⧸ H) = c := Quotient.out_eq c
      rw [hc_eq, (hq_one g).mpr hg] at hq
      exact hc1 hq
  rw [← isClosed_compl_iff, hcompl]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun c _ => ?_
  exact hclosed.preimage (continuous_const.mul continuous_id)

/-- **Case 1 commutator fixed-freeness from irreducibility (`dim ≥ 2`) and perfect surjection:**
If `ρ : H →* End(V)` (`2 ≤ dim V`) is irreducible on `H` and commutator-fixed implies `H`-fixed,
then no nonzero vector is fixed by all commutators `[a, b]` of `H`. -/
theorem commutator_fixed_zero_of_irred_ge_two {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : H →* (V →ₗ[ℂ] V))
    (hdim : 2 ≤ Module.finrank ℂ V)
    (hirred : ∀ W : Submodule ℂ V, (∀ h : H, ∀ v ∈ W, ρ h v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hperf_or_nonab : ∀ v : V, (∀ a b : H, ρ (a * b * a⁻¹ * b⁻¹) v = v) →
      ∀ h : H, ρ h v = v) :
    ∀ v : V, (∀ a b : H, ρ (a * b * a⁻¹ * b⁻¹) v = v) → v = 0 := by
  intro v hv
  have hfix : ∀ h : H, ρ h v = v := hperf_or_nonab v hv
  let W : Submodule ℂ V := Submodule.span ℂ {v}
  have hW_inv : ∀ h : H, ∀ w ∈ W, ρ h w ∈ W := by
    intro h w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [map_smul, hfix h]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  rcases hirred W hW_inv with hbot | htop
  · have hvW : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot] at hvW
    exact (Submodule.mem_bot ℂ).mp hvW
  · exfalso
    have hle1 : Module.finrank ℂ W ≤ 1 := by
      have hcard := finrank_span_le_card (R := ℂ) ({v} : Set V)
      simpa [W] using hcard
    rw [htop, finrank_top] at hle1
    omega

/-- **Proposition 5.2 (pure-Lean trace splitting of the residual line `ξ ↪ B ⊗ R^∨`):**
For `B ≃ₗ[ℂ] (Fin n → ℂ)` (`0 < n`) with `Γ_E`-action `g ↦ (ξ g : ℂ) • (R g).mulVec` and
`R : Γ_E →* Matrix (Fin n) (Fin n) ℂ`, constructs the explicit `Γ_E`-equivariant split injection
`incl : ℂ →ₗ[ℂ] (B ⊗[ℂ] Module.Dual ℂ (Fin n → ℂ))` and retraction
`retr : (B ⊗[ℂ] Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] ℂ` (`retr ∘ incl = id`) realizing the
character `ξ` as a `Γ_E`-direct summand of `B ⊗ R^∨`! -/
theorem trace_split_line_in_tensor_dual {Γ_E B : Type*} [Group Γ_E]
    [AddCommGroup B] [Module ℂ B] {n : ℕ} (hn : 0 < n)
    (ρB : Γ_E →* (B →ₗ[ℂ] B))
    (basisB : B ≃ₗ[ℂ] (Fin n → ℂ))
    (R : Γ_E →* Matrix (Fin n) (Fin n) ℂ)
    (ξ : Γ_E →* ℂˣ)
    (hB_act : ∀ g b, basisB (ρB g b) = (ξ g : ℂ) • (R g).mulVec (basisB b)) :
    let ρDual : Γ_E →* (Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ)) :=
      { toFun := fun g =>
          { toFun := fun φ => φ.comp (Matrix.toLin' (R g⁻¹))
            map_add' := fun _ _ => by ext v; simp
            map_smul' := fun _ _ => by ext v; simp }
        map_one' := by ext φ v; simp
        map_mul' := fun g₁ g₂ => by
          ext φ v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Module.End.mul_apply,
            mul_inv_rev, map_mul, Matrix.toLin'_mul] }
    ∃ (incl : ℂ →ₗ[ℂ] TensorProduct ℂ B (Module.Dual ℂ (Fin n → ℂ)))
      (retr : TensorProduct ℂ B (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] ℂ),
      (∀ c, retr (incl c) = c) ∧
      (∀ g c, TensorProduct.map (ρB g) (ρDual g) (incl c) = incl ((ξ g : ℂ) * c)) ∧
      (∀ g t, retr (TensorProduct.map (ρB g) (ρDual g) t) = (ξ g : ℂ) * retr t) := by
  intro ρDual
  let eVec : Fin n → B := fun k => basisB.symm (Pi.single k 1)
  let eDual : Fin n → Module.Dual ℂ (Fin n → ℂ) := fun k => LinearMap.proj k
  let idTen : TensorProduct ℂ B (Module.Dual ℂ (Fin n → ℂ)) :=
    ∑ k : Fin n, eVec k ⊗ₜ[ℂ] eDual k
  let incl : ℂ →ₗ[ℂ] TensorProduct ℂ B (Module.Dual ℂ (Fin n → ℂ)) :=
    LinearMap.smulRight LinearMap.id idTen
  let retr : TensorProduct ℂ B (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun φ => (n : ℂ)⁻¹ * φ (basisB b)
            map_add' := fun φ₁ φ₂ => by simp [mul_add]
            map_smul' := fun c φ => by simp [smul_eq_mul]; ring }
        map_add' := fun b₁ b₂ => by ext φ; simp [mul_add]
        map_smul' := fun c b => by ext φ; simp [smul_eq_mul]; ring }
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hretr_incl : ∀ c : ℂ, retr (incl c) = c := by
    intro c
    change retr (c • ∑ k : Fin n, eVec k ⊗ₜ[ℂ] eDual k) = c
    rw [map_smul, map_sum]
    have hterm : ∀ k : Fin n, retr (eVec k ⊗ₜ[ℂ] eDual k) = (n : ℂ)⁻¹ := by
      intro k
      simp only [retr, eVec, eDual, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply, LinearMap.proj_apply, Pi.single_eq_same, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul]
    field_simp [hn_ne]
  have hretr_eqv : ∀ g t, retr (TensorProduct.map (ρB g) (ρDual g) t) = (ξ g : ℂ) * retr t := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul b φ =>
      change (n : ℂ)⁻¹ * φ ((R g⁻¹).mulVec (basisB (ρB g b))) =
        (ξ g : ℂ) * ((n : ℂ)⁻¹ * φ (basisB b))
      rw [hB_act g b, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel,
        map_one, Matrix.one_mulVec, map_smul, smul_eq_mul]
      ring
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, ihx, ihy, mul_add]
  have hincl_eqv : ∀ g c, TensorProduct.map (ρB g) (ρDual g) (incl c) = incl ((ξ g : ℂ) * c) := by
    intro g c
    change TensorProduct.map (ρB g) (ρDual g) (c • idTen) = ((ξ g : ℂ) * c) • idTen
    rw [map_smul, mul_comm, mul_smul]
    congr 1
    have hRg_vec : ∀ k : Fin n, ρB g (eVec k) =
        ∑ i : Fin n, ((ξ g : ℂ) * R g i k) • eVec i := by
      intro k
      apply basisB.injective
      rw [hB_act g (eVec k), map_sum]
      ext i
      simp only [eVec, LinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      simp
    have hDual_vec : ∀ k : Fin n, ρDual g (eDual k) =
        ∑ j : Fin n, (R g⁻¹ k j) • eDual j := by
      intro k
      apply LinearMap.ext
      intro v
      simp only [ρDual, eDual, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [idTen, map_sum, TensorProduct.map_tmul]
    conv_lhs =>
      arg 2; ext k
      rw [hRg_vec k, hDual_vec k, TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ j : Fin n,
        ∑ k : Fin n, (((ξ g : ℂ) * R g i k) * R g⁻¹ k j) • (eVec i ⊗ₜ[ℂ] eDual j) =
        ((ξ g : ℂ) * (if i = j then 1 else 0)) • (eVec i ⊗ₜ[ℂ] eDual j) := by
      intro j
      rw [← Finset.sum_smul]
      congr 1
      have hmul_id : (R g * R g⁻¹) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
        rw [← map_mul, mul_inv_cancel, map_one]
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul_id
      rw [← hmul_id, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine (Finset.sum_congr rfl fun j _ => hinner j).trans ?_
    have hite : ∀ j : Fin n,
        ((ξ g : ℂ) * if i = j then (1 : ℂ) else 0) • (eVec i ⊗ₜ[ℂ] eDual j) =
        if j = i then (ξ g : ℂ) • (eVec i ⊗ₜ[ℂ] eDual i) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl fun j _ => hite j]
    simp
  exact ⟨incl, retr, hretr_incl, hincl_eqv, hretr_eqv⟩

/-- **Finite Euler-factor adjustment `∏_{v ∈ S} ((1 - q_v^{-s}) ^ e)⁻¹` is a holomorphic
nonvanishing unit on `Re s > 1/2` (`halfPlaneHalf`, Section 6 & Theorem 1.2).** -/
theorem finiteEulerAdj_holomorphic_unit (P : PrimeData) (S : Finset P.Prime) (e : ℕ) :
    DifferentiableOn ℂ (finiteEulerAdj P S e) halfPlaneHalf ∧
    ∀ s ∈ halfPlaneHalf, finiteEulerAdj P S e s ≠ 0 := by
  have hfactor_ne : ∀ v ∈ S, ∀ s ∈ halfPlaneHalf, (1 : ℂ) - (P.norm v : ℂ) ^ (-s) ≠ 0 := by
    intro v _ s hs
    have hq2 : (2 : ℝ) ≤ (P.norm v : ℝ) := by exact_mod_cast P.hnorm_ge_two v
    have hq1 : (1 : ℝ) < (P.norm v : ℝ) := by linarith
    have hq0 : (0 : ℝ) < (P.norm v : ℝ) := by linarith
    have hsre : (0 : ℝ) < s.re := by
      have : (1 / 2 : ℝ) < s.re := hs
      linarith
    have hnorm_lt : ‖(P.norm v : ℂ) ^ (-s)‖ < 1 := by
      rw [show (P.norm v : ℂ) = ((P.norm v : ℝ) : ℂ) from by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      simp only [Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hsre)
    intro h0
    have heq : (P.norm v : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  constructor
  · have hfn : finiteEulerAdj P S e = ∏ v ∈ S, (fun s : ℂ => ((1 - (P.norm v : ℂ) ^ (-s)) ^ e)⁻¹) := by
      funext s; simp [finiteEulerAdj, Finset.prod_apply]
    rw [hfn]
    refine DifferentiableOn.finsetProd fun v hv => ?_
    refine DifferentiableOn.inv ?_ (fun s hs => pow_ne_zero e (hfactor_ne v hv s hs))
    refine DifferentiableOn.pow ?_ e
    refine (differentiableOn_const 1).sub ?_
    have hq_ne : ((P.norm v : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (P.hnorm_ge_two v))
    have hcpow : (fun s : ℂ => (P.norm v : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log (P.norm v : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq_ne)]
    rw [hcpow]
    exact ((differentiableOn_const _).mul differentiableOn_id.neg).cexp
  · intro s hs
    unfold finiteEulerAdj
    exact Finset.prod_ne_zero_iff.mpr fun v hv =>
      inv_ne_zero (pow_ne_zero e (hfactor_ne v hv s hs))

end MixedSatoTate.Proofs
