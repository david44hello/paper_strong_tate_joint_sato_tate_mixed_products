-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Pure-Mathlib Proofs for Continuous Unitary Induced Representations, Frobenius Reciprocity, and Orbit-Length Traces

Proves on actual continuous finite-dimensional unitary representations (`FinUnitaryRep`):
1. `complSub_fixed_free` & `trace_complAction`: `V₀ = (V^{H_D})ᗮ` is fixed-free and
   `Tr(V₀ g) = Tr(V g) - dim V^{H_D}`.
2. **`indComplUnitaryRep : FinUnitaryRep H`**: constructs the actual **continuous** finite-dimensional
   unitary representation `Ind_{H_D}^H (V ⊖ V^{H_D})` on `IndHilbertSpace V = PiLp 2 (fun _ : S ⧸ S_D => V.complSub)`,
   proving both unitarity (`≃ₗᵢ[ℂ]`) and continuity (`hρ_cont`) from continuous `proj : H →* S` into
   discrete finite `S`!
3. **`indComplAction_fixed_free`**: pure-Mathlib Frobenius reciprocity `(Ind_{H_D}^H V₀)^H = ⊥`!
4. **`trace_indComplAction` & `orbit_sum_trace_compl`**: exact block-permutation trace and
   orbit-length trace formula (`0` unless `f_v ∣ m`, else `f_v * (Tr(V(h_v^{m/f_v})) - dim V^{H_D})`).
-/

@[expose] public section

namespace MixedSatoTate.InducedRep

open MixedSatoTate

noncomputable section

section UnitaryComplement

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem complAction_one (V : FinUnitaryRep G) :
    V.complAction 1 = LinearMap.id := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  change (V.ρ 1) x.1 = x.1
  simp

theorem complAction_mul (V : FinUnitaryRep G) (g h : G) :
    V.complAction (g * h) = (V.complAction g).comp (V.complAction h) := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  change (V.ρ (g * h)) x.1 = (V.ρ g) ((V.ρ h) x.1)
  simp

theorem complAction_norm (V : FinUnitaryRep G) (g : G) (x : V.complSub) :
    ‖V.complAction g x‖ = ‖x‖ := by
  change ‖(V.ρ g) x.1‖ = ‖x.1‖
  exact (V.ρ g).norm_map x.1

theorem complSub_fixed_free (V : FinUnitaryRep G)
    (x : V.complSub) (hfix : ∀ g : G, V.complAction g x = x) : x = 0 := by
  have hx_fix : x.1 ∈ V.fixedSub := fun g => congrArg Subtype.val (hfix g)
  have hx_orth : x.1 ∈ V.fixedSubᗮ := x.2
  have hinner : @inner ℂ _ _ x.1 x.1 = 0 := (Submodule.mem_orthogonal V.fixedSub x.1).mp hx_orth x.1 hx_fix
  exact Subtype.ext (inner_self_eq_zero.mp hinner)

theorem fixedAction_eq_id (V : FinUnitaryRep G) (g : G) :
    V.fixedAction g = LinearMap.id := by
  apply LinearMap.ext; intro x; exact Subtype.ext (x.2 g)

theorem trace_complAction (V : FinUnitaryRep G) (g : G) :
    LinearMap.trace ℂ V.complSub (V.complAction g) =
      LinearMap.trace ℂ V.Space (V.toLin g) -
        (Module.finrank ℂ V.fixedSub : ℂ) := by
  have hcompl : IsCompl V.fixedSub V.complSub :=
    Submodule.isCompl_orthogonal V.fixedSub
  let e : (V.fixedSub × V.complSub) ≃ₗ[ℂ] V.Space :=
    Submodule.prodEquivOfIsCompl V.fixedSub V.complSub hcompl
  have hconj : e.symm.toLinearMap.comp ((V.toLin g).comp e.toLinearMap) =
      LinearMap.prodMap (V.fixedAction g) (V.complAction g) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change V.toLin g (x.1 + y.1) = (V.fixedAction g x).1 + (V.complAction g y).1
    exact (V.toLin g).map_add x.1 y.1
  have htr_eq : LinearMap.trace ℂ V.Space (V.toLin g) =
      LinearMap.trace ℂ (V.fixedSub × V.complSub)
        (LinearMap.prodMap (V.fixedAction g) (V.complAction g)) := by
    rw [← hconj]
    exact (LinearMap.trace_conj' (V.toLin g) e.symm).symm
  have htr_prod : LinearMap.trace ℂ (V.fixedSub × V.complSub)
      (LinearMap.prodMap (V.fixedAction g) (V.complAction g)) =
      LinearMap.trace ℂ V.fixedSub (V.fixedAction g) +
      LinearMap.trace ℂ V.complSub (V.complAction g) :=
    LinearMap.trace_prodMap' (V.fixedAction g) (V.complAction g)
  rw [fixedAction_eq_id V g, LinearMap.trace_id] at htr_prod
  rw [fixedAction_eq_id V g] at htr_eq
  have htr_dim : (Module.finrank ℂ V.fixedSub : ℂ) +
      LinearMap.trace ℂ V.complSub (V.complAction g) =
      LinearMap.trace ℂ V.Space (V.toLin g) := by
    rw [← htr_prod, ← htr_eq]
  linear_combination htr_dim

end UnitaryComplement

section InducedRepresentation

variable {H S : Type*} [Group H] [Group S]

theorem cocycle_one {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D) (c : S ⧸ S_D) :
    cocycle R 1 c = 1 := by
  ext; simp [cocycle]

theorem cocycle_mul {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (h₁ h₂ : H) (c : S ⧸ S_D) :
    cocycle R (h₁ * h₂) c = cocycle R h₁ (proj h₂ • c) * cocycle R h₂ c := by
  ext
  simp [cocycle, map_mul, mul_smul, mul_assoc]

theorem cocycle_pow_of_fixed {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (h : H) (c : S ⧸ S_D) (hfix : proj h • c = c) :
    ∀ j : ℕ, cocycle R (h ^ j) c = (cocycle R h c) ^ j
  | 0 => by simp [cocycle_one]
  | j + 1 => by
    rw [pow_succ', pow_succ', cocycle_mul]
    have hpow_fix : proj (h ^ j) • c = c := by
      induction j with
      | zero => simp
      | succ k ih => rw [pow_succ', map_mul, mul_smul, ih, hfix]
    rw [hpow_fix, cocycle_pow_of_fixed R h c hfix j]

theorem cocycle_conj_along_orbit {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (h : H) (c : S ⧸ S_D) (m r : ℕ) (hfix : proj (h ^ m) • c = c) :
    cocycle R (h ^ m) (proj (h ^ r) • c) =
      cocycle R (h ^ r) c * cocycle R (h ^ m) c * (cocycle R (h ^ r) c)⁻¹ := by
  have h1 : cocycle R (h ^ m * h ^ r) c = cocycle R (h ^ m) (proj (h ^ r) • c) * cocycle R (h ^ r) c :=
    cocycle_mul R (h ^ m) (h ^ r) c
  have h2 : cocycle R (h ^ r * h ^ m) c = cocycle R (h ^ r) (proj (h ^ m) • c) * cocycle R (h ^ m) c :=
    cocycle_mul R (h ^ r) (h ^ m) c
  have hcomm : h ^ m * h ^ r = h ^ r * h ^ m := by rw [← pow_add, ← pow_add, add_comm]
  rw [hcomm, h2, hfix] at h1
  calc cocycle R (h ^ m) (proj (h ^ r) • c)
      = cocycle R (h ^ m) (proj (h ^ r) • c) * cocycle R (h ^ r) c * (cocycle R (h ^ r) c)⁻¹ := by
        group
    _ = cocycle R (h ^ r) c * cocycle R (h ^ m) c * (cocycle R (h ^ r) c)⁻¹ := by rw [← h1]

end InducedRepresentation

section InducedHilbert

variable {H S : Type*} [Group H] [TopologicalSpace H] [Group S]

theorem indComplAction_one {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D)) :
    indComplAction R V 1 = LinearMap.id := by
  apply LinearMap.ext; intro f; apply PiLp.ext; intro c
  simp [indComplAction, cocycle_one, complAction_one]

theorem indComplAction_mul {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D)) (h₁ h₂ : H) :
    indComplAction R V (h₁ * h₂) =
      (indComplAction R V h₁).comp (indComplAction R V h₂) := by
  apply LinearMap.ext; intro f; apply PiLp.ext; intro c
  change V.complAction (cocycle R (h₁ * h₂) ((proj (h₁ * h₂))⁻¹ • c))
      (f.ofLp ((proj (h₁ * h₂))⁻¹ • c)) =
    V.complAction (cocycle R h₁ ((proj h₁)⁻¹ • c))
      (V.complAction (cocycle R h₂ ((proj h₂)⁻¹ • ((proj h₁)⁻¹ • c)))
        (f.ofLp ((proj h₂)⁻¹ • ((proj h₁)⁻¹ • c))))
  have hsmul : (proj (h₁ * h₂))⁻¹ • c = (proj h₂)⁻¹ • ((proj h₁)⁻¹ • c) := by
    rw [map_mul, mul_inv_rev, mul_smul]
  have hcoc : cocycle R (h₁ * h₂) ((proj (h₁ * h₂))⁻¹ • c) =
      cocycle R h₁ ((proj h₁)⁻¹ • c) * cocycle R h₂ ((proj (h₁ * h₂))⁻¹ • c) := by
    rw [cocycle_mul, hsmul, smul_inv_smul]
  rw [hcoc, complAction_mul, LinearMap.comp_apply, hsmul]

/-- Unitarity of `indComplAction R V h` on `IndHilbertSpace V = PiLp 2 (fun _ : S ⧸ S_D => V.complSub)`. -/
def indComplLinearIsometryEquiv {proj : H →* S} {S_D : Subgroup S} [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) (h : H) :
    IndHilbertSpace V ≃ₗᵢ[ℂ] IndHilbertSpace V where
  toLinearEquiv :=
    { toLinearMap := indComplAction R V h
      invFun := indComplAction R V h⁻¹
      left_inv := fun f => by
        have := congrArg (fun T => T f) (indComplAction_mul R V h⁻¹ h)
        rw [inv_mul_cancel, indComplAction_one] at this
        exact this.symm
      right_inv := fun f => by
        have := congrArg (fun T => T f) (indComplAction_mul R V h h⁻¹)
        rw [mul_inv_cancel, indComplAction_one] at this
        exact this.symm }
  norm_map' := fun f => by
    have hsq : ‖indComplAction R V h f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ c : S ⧸ S_D,
          ‖(indComplAction R V h f).ofLp c‖ ^ 2 = ‖f.ofLp ((proj h)⁻¹ • c)‖ ^ 2 := by
        intro c
        change ‖V.complAction (cocycle R h ((proj h)⁻¹ • c)) (f.ofLp ((proj h)⁻¹ • c))‖ ^ 2 = _
        rw [complAction_norm]
      simp_rw [hterm]
      exact Equiv.sum_comp (MulAction.toPerm (proj h)⁻¹) (fun d => ‖f.ofLp d‖ ^ 2)
    change ‖indComplAction R V h f‖ = ‖f‖
    nlinarith [norm_nonneg (indComplAction R V h f), norm_nonneg f]

/-- Group homomorphism `H →* (IndHilbertSpace V ≃ₗᵢ[ℂ] IndHilbertSpace V)`. -/
def indComplUnitaryHom {proj : H →* S} {S_D : Subgroup S} [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) :
    H →* (IndHilbertSpace V ≃ₗᵢ[ℂ] IndHilbertSpace V) where
  toFun := indComplLinearIsometryEquiv R V
  map_one' := by
    apply LinearIsometryEquiv.ext; intro f
    change indComplAction R V 1 f = f
    rw [indComplAction_one]; rfl
  map_mul' := fun h₁ h₂ => by
    apply LinearIsometryEquiv.ext; intro f
    change indComplAction R V (h₁ * h₂) f = indComplAction R V h₁ (indComplAction R V h₂ f)
    rw [indComplAction_mul]; rfl

theorem indComplUnitaryHom_cont [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S]
    {proj : H →* S} (hproj_cont : Continuous proj)
    {S_D : Subgroup S} [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D))
    (f : IndHilbertSpace V) :
    Continuous (fun h : H => (indComplUnitaryHom R V h) f) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  have hU_open : IsOpen (proj ⁻¹' {proj h₀}) := (isOpen_discrete _).preimage hproj_cont
  have hU_mem : h₀ ∈ proj ⁻¹' {proj h₀} := rfl
  let d : (S ⧸ S_D) → (S ⧸ S_D) := fun c => (proj h₀)⁻¹ • c
  let g_sub : (S ⧸ S_D) → (proj ⁻¹' {proj h₀}) → subHD proj S_D := fun c ⟨h, hh⟩ =>
    ⟨(R.rep c)⁻¹ * h * R.rep (d c), by
      have hp : proj h = proj h₀ := hh
      have hcoc := (cocycle R h (d c)).2
      have hsm : proj h • d c = c := by simp only [d, hp, smul_inv_smul]
      simpa [cocycle, hsm] using hcoc⟩
  have hg_cont : ∀ c, Continuous (g_sub c) := fun c =>
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hcoord_cont : ∀ c, Continuous fun x : proj ⁻¹' {proj h₀} =>
      (V.complAction (g_sub c x) (f.ofLp (d c))) := fun c =>
    Continuous.subtype_mk ((V.hρ_cont (f.ofLp (d c)).1).comp (hg_cont c)) _
  have hpi_cont : Continuous (fun x : proj ⁻¹' {proj h₀} =>
      WithLp.toLp 2 fun c => V.complAction (g_sub c x) (f.ofLp (d c))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord_cont)
  have hrest_eq : (proj ⁻¹' {proj h₀}).domRestrict (fun h => (indComplUnitaryHom R V h) f) =
      fun x : proj ⁻¹' {proj h₀} =>
        WithLp.toLp 2 fun c => V.complAction (g_sub c x) (f.ofLp (d c)) := by
    funext ⟨h, hh⟩
    have hp : proj h = proj h₀ := hh
    rw [Set.domRestrict_apply]
    apply PiLp.ext; intro c
    change V.complAction (cocycle R h ((proj h)⁻¹ • c)) (f.ofLp ((proj h)⁻¹ • c)) =
      V.complAction (g_sub c ⟨h, hh⟩) (f.ofLp (d c))
    have hd_eq : (proj h)⁻¹ • c = d c := by simp only [d, hp]
    have hsm : proj h • d c = c := by simp only [d, hp, smul_inv_smul]
    have hcoc_eq : cocycle R h (d c) = g_sub c ⟨h, hh⟩ := by
      apply Subtype.ext
      simp only [cocycle, g_sub, hsm]
    rw [hd_eq, hcoc_eq]
  have hcontOn : ContinuousOn (fun h => (indComplUnitaryHom R V h) f) (proj ⁻¹' {proj h₀}) := by
    rw [continuousOn_iff_continuous_domRestrict, hrest_eq]
    exact hpi_cont
  exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)

/-- **Continuous finite-dimensional unitary induced representation `Ind_{H_D}^H (V ⊖ V^{H_D})`:**
Proves that `indComplAction` is BOTH unitary (`≃ₗᵢ[ℂ]`) AND continuous (`hρ_cont`) when `H` is
a topological group and `proj : H →* S` is continuous into a discrete finite quotient `S`! -/
def indComplUnitaryRep {H S : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group S] [TopologicalSpace S] [DiscreteTopology S]
    {proj : H →* S} (hproj_cont : Continuous proj)
    {S_D : Subgroup S} [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) :
    FinUnitaryRep H where
  Space := IndHilbertSpace V
  ρ := indComplUnitaryHom R V
  hρ_cont := indComplUnitaryHom_cont hproj_cont R V

/-- **Pure-Mathlib Frobenius reciprocity (fixed-freeness):**
`Ind_{H_D}^H (V ⊖ V^{H_D})` has NO nonzero `H`-invariant vectors! -/
theorem indComplAction_fixed_free {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D))
    (f : IndHilbertSpace V) (hfix : ∀ h : H, indComplAction R V h f = f) : f = 0 := by
  apply PiLp.ext; intro c
  apply complSub_fixed_free V (f.ofLp c)
  intro u
  let h : H := R.rep c * u.1 * (R.rep c)⁻¹
  have hproj_c : proj h • c = c := by
    have hrc : (proj (R.rep c) : S ⧸ S_D) = c := R.hrep c
    rw [← hrc]
    change ((proj (R.rep c * u.1 * (R.rep c)⁻¹) * proj (R.rep c) : S) : S ⧸ S_D) =
      (proj (R.rep c) : S ⧸ S_D)
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [QuotientGroup.eq]
    have hmul_inv : (proj (R.rep c) * proj u.1)⁻¹ * proj (R.rep c) = (proj u.1)⁻¹ := by group
    rw [hmul_inv]
    exact S_D.inv_mem u.2
  have hinv_c : (proj h)⁻¹ • c = c := by
    rw [inv_smul_eq_iff]
    exact hproj_c.symm
  have hcoc : cocycle R h c = u := by
    ext
    simp only [cocycle, hproj_c, h]
    group
  have heval := congrArg (fun g : IndHilbertSpace V => g.ofLp c) (hfix h)
  change V.complAction (cocycle R h ((proj h)⁻¹ • c)) (f.ofLp ((proj h)⁻¹ • c)) = f.ofLp c at heval
  rwa [hinv_c, hcoc] at heval

/-- **Pure-Mathlib block-permutation trace formula on `IndHilbertSpace V`.** -/
theorem trace_indComplAction {proj : H →* S} {S_D : Subgroup S}
    [DecidableEq (S ⧸ S_D)] [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D)) (h : H) :
    LinearMap.trace ℂ (IndHilbertSpace V) (indComplAction R V h) =
      ∑ c ∈ Finset.univ.filter (fun c : S ⧸ S_D => proj h • c = c),
        LinearMap.trace ℂ V.complSub (V.complAction (cocycle R h c)) := by
  classical
  let e : IndHilbertSpace V ≃ₗ[ℂ] ((S ⧸ S_D) → V.complSub) :=
    WithLp.linearEquiv 2 ℂ ((S ⧸ S_D) → V.complSub)
  let T : ((S ⧸ S_D) → V.complSub) →ₗ[ℂ] ((S ⧸ S_D) → V.complSub) :=
    { toFun := fun f c => V.complAction (cocycle R h ((proj h)⁻¹ • c)) (f ((proj h)⁻¹ • c))
      map_add' := fun _ _ => funext fun _ => (V.complAction _).map_add _ _
      map_smul' := fun _ _ => funext fun _ => (V.complAction _).map_smul _ _ }
  have hconj : e.toLinearMap.comp ((indComplAction R V h).comp e.symm.toLinearMap) = T := by
    apply LinearMap.ext; intro f; funext c; rfl
  have htr_eq : LinearMap.trace ℂ (IndHilbertSpace V) (indComplAction R V h) =
      LinearMap.trace ℂ ((S ⧸ S_D) → V.complSub) T := by
    rw [← hconj]
    exact (LinearMap.trace_conj' (indComplAction R V h) e).symm
  rw [htr_eq]
  let b := Module.Basis.ofVectorSpace ℂ V.complSub
  let B := Pi.basis (fun _ : S ⧸ S_D => b)
  rw [LinearMap.trace_eq_matrix_trace ℂ B T]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : S ⧸ S_D => proj h • c = c)]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c : S ⧸ S_D => ¬ proj h • c = c),
      ∑ i, LinearMap.toMatrix B B T ⟨c, i⟩ ⟨c, i⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_filter] at hc
    have hne : (proj h)⁻¹ • c ≠ c := by
      intro heq
      apply hc.2
      calc proj h • c = proj h • ((proj h)⁻¹ • c) := by rw [heq]
        _ = c := smul_inv_smul _ _
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.toMatrix_apply]
    simp only [B, Pi.basis_apply, Pi.basis_repr, T, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_of_ne hne, map_zero, Finsupp.zero_apply]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_filter] at hc
  have hinv : (proj h)⁻¹ • c = c := by rw [inv_smul_eq_iff]; exact hc.2.symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b (V.complAction (cocycle R h c))]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp only [B, Pi.basis_apply, Pi.basis_repr, T, LinearMap.coe_mk, AddHom.coe_mk,
    hinv, Pi.single_eq_same]

/-- **Pure-Mathlib single-orbit trace evaluation (zero unless orbit length `f` divides `m`!).** -/
theorem orbit_sum_trace_compl {proj : H →* S} {S_D : Subgroup S}
    [DecidableEq (S ⧸ S_D)]
    (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D)) (h : H) (m : ℕ)
    (O : Finset (S ⧸ S_D)) (c₀ : S ⧸ S_D) (hc₀ : c₀ ∈ O)
    (hO_orb : ∀ c ∈ O, ∃ r : ℕ, c = proj (h ^ r) • c₀)
    (hO_fix : ∀ c ∈ O, proj (h ^ m) • c = c ↔ O.card ∣ m)
    (hO_period : proj (h ^ O.card) • c₀ = c₀) :
    (∑ c ∈ O.filter (fun c => proj (h ^ m) • c = c),
      LinearMap.trace ℂ V.complSub (V.complAction (cocycle R (h ^ m) c))) =
      if O.card ∣ m then
        (O.card : ℂ) *
          (LinearMap.trace ℂ V.Space
              (V.toLin ((cocycle R (h ^ O.card) c₀) ^ (m / O.card))) -
            (Module.finrank ℂ V.fixedSub : ℂ))
      else 0 := by
  by_cases hdvd : O.card ∣ m
  · simp only [hdvd, ↓reduceIte]
    have hfilt : O.filter (fun c => proj (h ^ m) • c = c) = O := by
      rw [Finset.filter_eq_self]
      intro c hc
      exact (hO_fix c hc).mpr hdvd
    rw [hfilt]
    have hconst : ∀ c ∈ O,
        LinearMap.trace ℂ V.complSub (V.complAction (cocycle R (h ^ m) c)) =
          LinearMap.trace ℂ V.complSub (V.complAction ((cocycle R (h ^ O.card) c₀) ^ (m / O.card))) := by
      intro c hc
      rcases hO_orb c hc with ⟨r, rfl⟩
      have hfix0 : proj (h ^ m) • c₀ = c₀ := (hO_fix c₀ hc₀).mpr hdvd
      rw [cocycle_conj_along_orbit R h c₀ m r hfix0]
      have hmul : V.complAction (cocycle R (h ^ r) c₀ * cocycle R (h ^ m) c₀ * (cocycle R (h ^ r) c₀)⁻¹) =
          (V.complAction (cocycle R (h ^ r) c₀)) *
            ((V.complAction (cocycle R (h ^ m) c₀)) *
              (V.complAction (cocycle R (h ^ r) c₀)⁻¹)) := by
        rw [complAction_mul, complAction_mul, LinearMap.comp_assoc]
        rfl
      rw [hmul, LinearMap.trace_mul_comm]
      have hinv : (V.complAction (cocycle R (h ^ r) c₀)⁻¹) * (V.complAction (cocycle R (h ^ r) c₀)) =
          1 := by
        change (V.complAction (cocycle R (h ^ r) c₀)⁻¹).comp (V.complAction (cocycle R (h ^ r) c₀)) = LinearMap.id
        rw [← complAction_mul, inv_mul_cancel, complAction_one]
      have hsimp : ((V.complAction (cocycle R (h ^ m) c₀)) * (V.complAction (cocycle R (h ^ r) c₀)⁻¹)) *
          (V.complAction (cocycle R (h ^ r) c₀)) = V.complAction (cocycle R (h ^ m) c₀) := by
        rw [mul_assoc, hinv, mul_one]
      rw [hsimp]
      have hm_eq : m = O.card * (m / O.card) := (Nat.mul_div_cancel' hdvd).symm
      conv_lhs => rw [hm_eq, pow_mul, cocycle_pow_of_fixed R (h ^ O.card) c₀ hO_period (m / O.card)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, trace_complAction]
  · simp only [hdvd, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_filter] at hc
    exact absurd ((hO_fix c hc.1).mp hc.2) hdvd

end InducedHilbert

end

end MixedSatoTate.InducedRep
