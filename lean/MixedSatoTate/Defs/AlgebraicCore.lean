-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Algebraic core definitions for mixed-product Sato--Tate and strong Tate

This module defines the purely algebraic structures appearing in Sections 1--7 of the paper:
- real quaternion involutions and Rosati positivity (Section 2, Lemma 2.1),
- arrow-correction data for moving markings on varying fields, central-scalar invariance,
  exact sign cancellation at crossings for each fixed Frobenius label `a`, swap-tensor traces,
  and general `(b + 1)`-cycle tensor-induction trace contraction (Sections 1, 3, 6),
- rational quadratic spaces of all ranks `r ≤ 4` and injective `ℚ`-linear isometric embeddings
  into `U_ℚ^{⊕ 3} ⊥ ⟨-m⟩` (Section 4, Proposition 4.2),
- finite-group averaging descent of equivariant linear equivalences over an arbitrary
  characteristic-zero coefficient field `K` (e.g. `ℚ_ℓ`; Section 4, Proposition 4.2),
- odd-weight central-cocharacter fixed-vector vanishing (Section 7, Theorem 1.3).
-/

@[expose] public section

namespace MixedSatoTate

/-- Sign of a nonzero real number as a unit in `ℂ` (`+1` if `x ≥ 0`, `-1` if `x < 0`). -/
noncomputable def realSignC (x : ℝ) : ℂ :=
  if 0 ≤ x then (1 : ℂ) else (-1 : ℂ)

/-- An orthogonal involution on the real Hamilton quaternions `ℍ[ℝ]` is conjugation twisted by
a nonzero pure quaternion `u` (`q ↦ u * star q * u⁻¹`). -/
noncomputable def quatOrthInv (u : Quaternion ℝ) (q : Quaternion ℝ) : Quaternion ℝ :=
  u * star q * u⁻¹

/-- A real quaternion `q` is pure if its real part vanishes. -/
def IsPureQuat (q : Quaternion ℝ) : Prop :=
  q.re = 0

/-- Positivity of an involution `σ` on `ℍ[ℝ]`: the reduced trace `(σ q * q).re` is strictly
positive for every nonzero `q`. -/
def IsPositiveQuatInv (σ : Quaternion ℝ → Quaternion ℝ) : Prop :=
  ∀ q : Quaternion ℝ, q ≠ 0 → 0 < (σ q * q).re

/-- Data for the Section 3 "one correction per arrow" construction on a finite coset space `I`
acted on by a finite group `G`.
- `z a b i` is the real central scalar `σ(z)` in base coordinates
  `Q(a, bi) φ(a, bi)(Q(b, i)) = Q(b, i) Q(a, bi) = z Q(ab, i)`.
- `t g i > 0` is the real norm `√σ(Q(g,i)† Q(g,i))`.
- `κ g i ∈ ℂ` is the unit scalar of `O(g,i) = t(g,i) R(Q(g,i))⁻¹` on the image line of `R(e)`.
- `s g i, h a j, γ g i, γ' a b i, r a b i` are `2 × 2` complex matrices implementing the
  quaternion and phase coordinates; `γ' a b i` is indexed by the fixed Frobenius label `a` of the
  evaluation. -/
structure ArrowCorrectionData (G : Type*) [Group G] (I : Type*) [MulAction G I] where
  z : G → G → I → ℝ
  hz_ne : ∀ a b i, z a b i ≠ 0
  t : G → I → ℝ
  ht_pos : ∀ g i, 0 < t g i
  ht_mul : ∀ a b i, t a (b • i) * t b i = |z a b i| * t (a * b) i
  κ : G → I → ℂ
  hκ_ne : ∀ g i, κ g i ≠ 0
  hκ_mul : ∀ a b i, κ a (b • i) * κ b i = (realSignC (z a b i))⁻¹ * κ (a * b) i
  s : G → I → Matrix (Fin 2) (Fin 2) ℂ
  sInv : G → I → Matrix (Fin 2) (Fin 2) ℂ
  hs_inv : ∀ g i, sInv g i * s g i = 1
  hs_inv_right : ∀ g i, s g i * sInv g i = 1
  h : G → I → Matrix (Fin 2) (Fin 2) ℂ
  γ : G → I → Matrix (Fin 2) (Fin 2) ℂ
  γ' : G → G → I → Matrix (Fin 2) (Fin 2) ℂ
  r : G → G → I → Matrix (Fin 2) (Fin 2) ℂ
  hγ_cross : ∀ a b i, γ' a b i = γ (a * b) i * r a b i
  h_comp : ∀ a b i, h a (b • i) * s b i = realSignC (z a b i) • (s (a * b) i * r a b i)

/-- The corrected transition block `(U_p)_{aj, j} = κ(a, j) • h(a, j)`. -/
def ArrowCorrectionData.Ublock {G : Type*} [Group G] {I : Type*} [MulAction G I]
    (D : ArrowCorrectionData G I) (a : G) (j : I) : Matrix (Fin 2) (Fin 2) ℂ :=
  D.κ a j • D.h a j

/-- The corrected phase block `(k_g)_{i, gi} = γ_{g, i} * s(g, i)⁻¹ * κ(g, i)⁻¹`. -/
noncomputable def ArrowCorrectionData.kblock {G : Type*} [Group G] {I : Type*} [MulAction G I]
    (D : ArrowCorrectionData G I) (g : G) (i : I) : Matrix (Fin 2) (Fin 2) ℂ :=
  (D.κ g i)⁻¹ • (D.γ g i * D.sInv g i)

/-- The crossed phase block for fixed Frobenius label `a`:
`(k'_{a, b})_{i, bi} = γ'_{a, b, i} * s(b, i)⁻¹ * κ(b, i)⁻¹`. -/
noncomputable def ArrowCorrectionData.kblock' {G : Type*} [Group G] {I : Type*} [MulAction G I]
    (D : ArrowCorrectionData G I) (a b : G) (i : I) : Matrix (Fin 2) (Fin 2) ℂ :=
  (D.κ b i)⁻¹ • (D.γ' a b i * D.sInv b i)

/-- Iterative `m`-step product of corrected transition blocks `(U_p)_{a^k j, a^{k-1} j}` along
the orbit of `j` under `a` (Section 3, Theorem 3.1(i)). -/
def arrowPathBlock {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I) (a : G) (j : I) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | m + 1 => A.Ublock a ((a ^ m) • j) * arrowPathBlock A a j m

/-- Power-indexed `m`-step product of corrected transition blocks `κ(a, a^k • j) • hPow 1 (a^k • j)`,
separating the Frobenius power `m : ℕ` from the finite Galois label `a : G` so split primes
(`a = 1`) and returns at `m = ord(a)` retain genuine non-identity `p^m`-Frobenius matrices
(Section 3, Theorem 3.1(i)). -/
def arrowPathBlockPow {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (hPow : ℕ → I → Matrix (Fin 2) (Fin 2) ℂ) (a : G) (j : I) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | m + 1 => (A.κ a ((a ^ m) • j) • hPow 1 ((a ^ m) • j)) * arrowPathBlockPow A hPow a j m

/-- The `m`-step crossed phase block `(k'_{m, b})_{i, bi} = γPow'(m, b, i) * s(b, i)⁻¹ * κ(b, i)⁻¹`
for a fixed Frobenius label `a` and power `m : ℕ`. -/
noncomputable def ArrowCorrectionData.kblockPow' {G : Type*} [Group G] {I : Type*} [MulAction G I]
    (D : ArrowCorrectionData G I)
    (γPow' : ℕ → G → I → Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) (b : G) (i : I) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (D.κ b i)⁻¹ • (γPow' m b i * D.sInv b i)

/-- The `θ`-isotypic Hom submodule `B = Hom_N(P, M)_θ` for a normal subgroup `N ⊴ Γ_E`
(Section 5, Proposition 5.2). -/
def isotypicHomSubmodule {Γ_E P M : Type*} [Group Γ_E]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
    (N : Subgroup Γ_E)
    (ρ_P : Γ_E →* (P →ₗ[ℂ] P)) (ρ_M : Γ_E →* (M →ₗ[ℂ] M)) (θ : N →* ℂˣ) :
    Submodule ℂ (P →ₗ[ℂ] M) where
  carrier := { f | ∀ (n : N) (p : P), ρ_M n.1 (f p) = (θ n : ℂ) • f (ρ_P n.1 p) }
  add_mem' := fun {f₁ f₂} h₁ h₂ n p => by simp [h₁ n p, h₂ n p, smul_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun c {f} hf n p => by
    change ρ_M n.1 (c • f p) = (θ n : ℂ) • (c • f (ρ_P n.1 p))
    rw [map_smul, hf n p, smul_comm]

/-- The swap-tensor operator `(A ⊗ B) ∘ τ` on `ℂ^d ⊗ ℂ^d`, indexed by `Fin d × Fin d`:
entry `((i₁, i₂), (j₁, j₂))` is `A i₁ j₂ * B i₂ j₁`. -/
def swapTensorMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => A p.1 q.2 * B p.2 q.1

/-- General `(b + 1)`-cycle tensor-induction operator on `(ℂ^d)^{⊗ (b + 1)}`:
maps slot `t` to slot `t + 1 (mod b + 1)` via matrix `A t`. -/
def cycleTensorMatrix {d b : ℕ} (A : Fin (b + 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (b + 1) → Fin d) (Fin (b + 1) → Fin d) ℂ :=
  Matrix.of fun p q =>
    ∏ t : Fin (b + 1), A t (p ⟨(t.val + 1) % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩) (q t)

/-- Product of the matrices `A b * A (b - 1) * ... * A 0` around a `(b + 1)`-cycle. -/
def cycleMatrixProd {d : ℕ} : ∀ {b : ℕ}, (Fin (b + 1) → Matrix (Fin d) (Fin d) ℂ) →
    Matrix (Fin d) (Fin d) ℂ
  | 0, A => A 0
  | _ + 1, A => A (Fin.last _) * cycleMatrixProd (fun t => A t.castSucc)

/-- Quadratic value of a diagonal rational quadratic space `diag(a)` on vector `v`. -/
def diagQuadVal {r : ℕ} (a v : Fin r → ℚ) : ℚ :=
  ∑ i : Fin r, a i * (v i) ^ 2

/-- Quadratic form on the 7-dimensional ambient lattice `U_ℚ^{⊕ 3} ⊥ ⟨-m⟩`,
where coordinates `(0,1), (2,3), (4,5)` are three hyperbolic planes `2 x y` and
coordinate `6` carries `-m z²`. -/
def ambientHyperbolicQuad (m : ℕ) (w : Fin 7 → ℚ) : ℚ :=
  2 * w 0 * w 1 + 2 * w 2 * w 3 + 2 * w 4 * w 5 - (m : ℚ) * (w 6) ^ 2

/-- Finite-group averaging operator `(1 / |G|) ∑_{g ∈ G} ρ g v` on a vector space over a
characteristic-zero field `K`. -/
noncomputable def groupAverage {G K V : Type*} [Fintype G] [Group G] [Field K]
    [AddCommGroup V] [Module K V] (ρ : G → V →ₗ[K] V) (v : V) : V :=
  ((Fintype.card G : K)⁻¹) • ∑ g : G, ρ g v

/-- A vector `v` is invariant under the linear representation `ρ` of `G`. -/
def IsGroupFixed {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G → V →ₗ[K] V) (v : V) : Prop :=
  ∀ g : G, ρ g v = v

/-- Subspace of `G`-invariants for a linear representation `ρ`. -/
def fixedSubmodule {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G → V →ₗ[K] V) : Submodule K V where
  carrier := {v | IsGroupFixed ρ v}
  add_mem' := fun {x y} hx hy g => by simp [hx g, hy g]
  zero_mem' := fun g => by simp
  smul_mem' := fun c {x} hx g => by simp [hx g]

/-- The actual restriction of a `G`-equivariant linear map `e : V →ₗ[K] W` to the `G`-invariant
submodules `fixedSubmodule ρV →ₗ[K] fixedSubmodule ρW`. -/
def restrictEquivariantToFixed {G K V W : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρV : G → V →ₗ[K] V) (ρW : G → W →ₗ[K] W) (e : V →ₗ[K] W)
    (hequiv : ∀ g v, e (ρV g v) = ρW g (e v)) :
    fixedSubmodule ρV →ₗ[K] fixedSubmodule ρW where
  toFun := fun x => ⟨e x.1, fun g => by rw [← hequiv g x.1, x.2 g]⟩
  map_add' := fun x y => by ext; exact e.map_add x.1 y.1
  map_smul' := fun c x => by ext; exact e.map_smul c x.1

/-- Abstract data of an arithmetic/geometric endomorphism algebra `D` with `Γ_K`-action
whose fixed subalgebra `R` is a division ring, together with an idempotent `e` supported on
a unique simple block (used in Lemma 2.1). -/
structure EndomorphismBlockData where
  Factor : Type
  [fintypeFactor : Fintype Factor]
  [decEqFactor : DecidableEq Factor]
  G : Type
  [groupG : Group G]
  action : G → Factor → Factor
  action_one : ∀ f, action 1 f = f
  action_mul : ∀ g₁ g₂ f, action (g₁ * g₂) f = action g₁ (action g₂ f)
  fixed_subset_trivial : ∀ S : Finset Factor,
    (∀ g f, f ∈ S ↔ action g f ∈ S) → S = ∅ ∨ S = Finset.univ
  f₀ : Factor
  hf₀_fixed : ∀ g, action g f₀ = f₀
  d : ℕ
  hd_pos : 0 < d
  degZ : ℕ
  hdegZ_pos : 0 < degZ
  dimB : ℕ
  hdim_eq : 2 * dimB = 2 * d * degZ

attribute [instance] EndomorphismBlockData.fintypeFactor EndomorphismBlockData.decEqFactor
  EndomorphismBlockData.groupG

/-- A subdirect product of `k` simple ideals (all isomorphic to `sl_2`), recording which
coordinates share each diagonal `sl_2` ideal. -/
structure SubdirectIdealData (k : ℕ) where
  numIdeals : ℕ
  idealOf : Fin k → Fin numIdeals
  surj : Function.Surjective idealOf

/-- Connected Hodge group splitting data on the abelian retraction `A_all` (Section 4, Prop 4.2):
`H` acts on the derived-fixed CM factor via `π_CM` and on the polarization complement via `π_nc`,
with subgroups `Z = Z(H)^∘` and `D = H^{der}` satisfying `D ⊆ ker π_CM`, `Z ⊆ ker π_nc`,
`π_CM(Z) = π_CM(H)`, and `π_nc(D) = π_nc(H)`. -/
structure HodgeGroupSystem where
  H : Type
  G_CM : Type
  G_nc : Type
  [groupH : Group H]
  [groupCM : Group G_CM]
  [groupNC : Group G_nc]
  π_CM : H →* G_CM
  π_nc : H →* G_nc
  Z : Subgroup H
  D : Subgroup H
  hD_triv : ∀ d ∈ D, π_CM d = 1
  hZ_triv : ∀ z ∈ Z, π_nc z = 1
  hZ_surj : ∀ h : H, ∃ z ∈ Z, π_CM z = π_CM h
  hD_surj : ∀ h : H, ∃ d ∈ D, π_nc d = π_nc h

attribute [instance] HodgeGroupSystem.groupH HodgeGroupSystem.groupCM HodgeGroupSystem.groupNC

/-- Local continuous invertible projective lift data over an absolute Galois group `Γ` with
Tate cobounding cochain `c` (Section 5, Lemma 5.1 & Proposition 5.2). -/
structure ProjectiveLiftData where
  Γ : Type
  Ω : Type
  n : ℕ
  [groupΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  [commRingΩ : CommRing Ω]
  [topΩ : TopologicalSpace Ω]
  [topMat : TopologicalSpace (Matrix (Fin n) (Fin n) Ω)]
  [contSmul : ContinuousSMul Ω (Matrix (Fin n) (Fin n) Ω)]
  L : Γ → Matrix (Fin n) (Fin n) Ω
  ω : Γ → Γ → Ω
  c : Γ → Ω
  hL_unit : ∀ g, IsUnit (L g)
  hc_unit : ∀ g, IsUnit (c g)
  hL_cont : Continuous L
  hc_cont : Continuous c
  h1 : c 1 • L 1 = 1
  hdefect : ∀ g h, L (g * h) = ω g h • (L g * L h)
  hcobound : ∀ g h, c g * c h = c (g * h) * ω g h

attribute [instance] ProjectiveLiftData.groupΓ ProjectiveLiftData.topΓ
  ProjectiveLiftData.commRingΩ ProjectiveLiftData.topΩ ProjectiveLiftData.topMat
  ProjectiveLiftData.contSmul

/-! ### Continuous Finite-Dimensional Unitary Representations & Coset Induction (Section 3, Theorem 3.1) -/

/-- A **continuous** finite-dimensional complex unitary representation of a topological group `G`
on a finite-dimensional complex Hilbert space `Space`. -/
structure FinUnitaryRep (G : Type*) [Group G] [TopologicalSpace G] where
  Space : Type
  [normedAddCommGroup : NormedAddCommGroup Space]
  [innerProductSpace : InnerProductSpace ℂ Space]
  [finiteDimensional : FiniteDimensional ℂ Space]
  [completeSpace : CompleteSpace Space]
  ρ : G →* (Space ≃ₗᵢ[ℂ] Space)
  hρ_cont : ∀ v : Space, Continuous (fun g : G => (ρ g) v)

attribute [instance] FinUnitaryRep.normedAddCommGroup FinUnitaryRep.innerProductSpace
  FinUnitaryRep.finiteDimensional FinUnitaryRep.completeSpace

/-- Underlying linear action `G → Space →ₗ[ℂ] Space` of a `FinUnitaryRep`. -/
def FinUnitaryRep.toLin {G : Type*} [Group G] [TopologicalSpace G] (V : FinUnitaryRep G) (g : G) :
    V.Space →ₗ[ℂ] V.Space :=
  (V.ρ g).toLinearMap

/-- Subspace of `G`-invariants `V^G`. -/
noncomputable def FinUnitaryRep.fixedSub {G : Type*} [Group G] [TopologicalSpace G] (V : FinUnitaryRep G) :
    Submodule ℂ V.Space :=
  fixedSubmodule V.toLin

/-- Orthogonal complement `V₀ = (V^G)ᗮ` of the invariant subspace. -/
noncomputable def FinUnitaryRep.complSub {G : Type*} [Group G] [TopologicalSpace G]
    (V : FinUnitaryRep G) : Submodule ℂ V.Space :=
  V.fixedSubᗮ

/-- `V₀ = (V^G)ᗮ` is `G`-invariant because `V.ρ g` preserves the Hermitian inner product. -/
theorem FinUnitaryRep.complSub_invariant {G : Type*} [Group G] [TopologicalSpace G]
    (V : FinUnitaryRep G) (g : G) {x : V.Space} (hx : x ∈ V.complSub) :
    V.toLin g x ∈ V.complSub := by
  rw [FinUnitaryRep.complSub, Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hgy : V.ρ g y = y := hy g
  calc @inner ℂ _ _ y (V.toLin g x)
      = @inner ℂ _ _ (V.ρ g y) (V.ρ g x) := by rw [hgy]; rfl
    _ = @inner ℂ _ _ y x := (V.ρ g).inner_map_map y x
    _ = 0 := hx y hy

/-- Restricted linear action of `G` on the invariant complement `V₀ = (V^G)ᗮ`. -/
noncomputable def FinUnitaryRep.complAction {G : Type*} [Group G] [TopologicalSpace G]
    (V : FinUnitaryRep G) (g : G) : V.complSub →ₗ[ℂ] V.complSub where
  toFun x := ⟨V.toLin g x.1, V.complSub_invariant g x.2⟩
  map_add' x y := Subtype.ext ((V.toLin g).map_add x.1 y.1)
  map_smul' c x := Subtype.ext ((V.toLin g).map_smul c x.1)

/-- Restricted identity action on `V^G`. -/
noncomputable def FinUnitaryRep.fixedAction {G : Type*} [Group G] [TopologicalSpace G]
    (V : FinUnitaryRep G) (g : G) : V.fixedSub →ₗ[ℂ] V.fixedSub where
  toFun x := ⟨V.toLin g x.1, fun h => by
    have hx : V.toLin g x.1 = x.1 := x.2 g
    rw [hx]; exact x.2 h⟩
  map_add' x y := Subtype.ext ((V.toLin g).map_add x.1 y.1)
  map_smul' c x := Subtype.ext ((V.toLin g).map_smul c x.1)

/-- Subgroup `H_D = proj⁻¹(S_D) ≤ H`. -/
abbrev subHD {H S : Type*} [Group H] [Group S] (proj : H →* S) (S_D : Subgroup S) : Subgroup H :=
  S_D.comap proj

/-- Coset representatives `rep : (S ⧸ S_D) → H` lifting each coset along surjective `proj : H →* S`. -/
structure CosetReps {H S : Type*} [Group H] [Group S] (proj : H →* S) (S_D : Subgroup S) where
  rep : (S ⧸ S_D) → H
  hrep : ∀ c : S ⧸ S_D, (proj (rep c) : S ⧸ S_D) = c

/-- Coset cocycle `cocycle h c = (rep (proj h • c))⁻¹ * h * rep c ∈ H_D`. -/
def cocycle {H S : Type*} [Group H] [Group S] {proj : H →* S} {S_D : Subgroup S}
    (R : CosetReps proj S_D) (h : H) (c : S ⧸ S_D) : subHD proj S_D :=
  ⟨(R.rep (proj h • c))⁻¹ * h * R.rep c, by
    change proj ((R.rep (proj h • c))⁻¹ * h * R.rep c) ∈ S_D
    have hq : ((proj (R.rep (proj h • c)) : S) : S ⧸ S_D) =
        ((proj h * proj (R.rep c) : S) : S ⧸ S_D) := by
      rw [R.hrep (proj h • c)]
      conv_lhs => rw [← R.hrep c]
      rfl
    have hmem : (proj (R.rep (proj h • c)))⁻¹ * (proj h * proj (R.rep c)) ∈ S_D :=
      (QuotientGroup.eq).mp hq
    simpa [map_mul, map_inv, mul_assoc] using hmem⟩

/-- Hilbert-space carrier of the induced representation `Ind_{H_D}^H V₀` realized as
`PiLp 2 (fun _ : S ⧸ S_D => V.complSub)` (finite-dimensional complex inner product space!). -/
abbrev IndHilbertSpace {H S : Type*} [Group H] [TopologicalSpace H] [Group S]
    {proj : H →* S} {S_D : Subgroup S} (V : FinUnitaryRep (subHD proj S_D)) :=
  PiLp 2 (fun _ : S ⧸ S_D => V.complSub)

/-- Actual induced linear action of `H` on `Ind_{H_D}^H (V ⊖ V^{H_D})`. -/
noncomputable def indComplAction {H S : Type*} [Group H] [TopologicalSpace H] [Group S]
    {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D)) (h : H) :
    IndHilbertSpace V →ₗ[ℂ] IndHilbertSpace V where
  toFun f := WithLp.toLp 2 fun c =>
    V.complAction (cocycle R h ((proj h)⁻¹ • c)) (f.ofLp ((proj h)⁻¹ • c))
  map_add' _f₁ _f₂ := by
    apply PiLp.ext; intro c
    exact (V.complAction _).map_add _ _
  map_smul' a _f := by
    apply PiLp.ext; intro c
    exact (V.complAction _).map_smul a _

/-! ### Finite-Index Induced Representations & Canonical Schur Evaluation (Section 5, Prop 5.2) -/

/-- Carrier of the induced complex representation `Ind_{Γ_E}^{Γ_D}(M)` along a subgroup
homomorphism `ι : Γ_E →* Γ_D` with `Γ_E`-action `ρ_M`:
`{ f : Γ_D → M // ∀ (x : Γ_D) (h : Γ_E), f (x * ι h) = ρ_M h⁻¹ (f x) }`. -/
def InducedRepSpace {Γ_D Γ_E M : Type*} [Group Γ_D] [Group Γ_E]
    [AddCommGroup M] [Module ℂ M]
    (ι : Γ_E →* Γ_D) (ρ_M : Γ_E →* (M →ₗ[ℂ] M)) : Submodule ℂ (Γ_D → M) where
  carrier := { f : Γ_D → M | ∀ (x : Γ_D) (h : Γ_E), f (x * ι h) = ρ_M h⁻¹ (f x) }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {f₁ f₂} hf₁ hf₂ x h => by simp [hf₁ x h, hf₂ x h]
  smul_mem' := fun c {f} hf x h => by simp [hf x h]

/-- Left-translation action of `Γ_D` on `InducedRepSpace ι ρ_M`: `(g · f)(x) = f(g⁻¹ * x)`. -/
def indRepAction {Γ_D Γ_E M : Type*} [Group Γ_D] [Group Γ_E]
    [AddCommGroup M] [Module ℂ M]
    (ι : Γ_E →* Γ_D) (ρ_M : Γ_E →* (M →ₗ[ℂ] M)) :
    Γ_D →* (InducedRepSpace ι ρ_M →ₗ[ℂ] InducedRepSpace ι ρ_M) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (g⁻¹ * x), fun x h => by
        dsimp only; rw [← mul_assoc]; exact f.2 (g⁻¹ * x) h⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x; simp
  map_mul' := fun g₁ g₂ => by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    change f.1 ((g₁ * g₂)⁻¹ * x) = f.1 (g₂⁻¹ * (g₁⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- Canonical Schur evaluation map `P ⊗[ℂ] Hom_N(P, M)_θ →ₗ[ℂ] M`, sending `p ⊗ f ↦ f p`. -/
noncomputable def isotypicEvalMap {Γ_E P M : Type*} [Group Γ_E]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
    (N : Subgroup Γ_E) (ρ_P : Γ_E →* (P →ₗ[ℂ] P)) (ρ_M : Γ_E →* (M →ₗ[ℂ] M))
    (θ : N →* ℂˣ) :
    TensorProduct ℂ P (isotypicHomSubmodule N ρ_P ρ_M θ) →ₗ[ℂ] M :=
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun f => f.1 p
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun p₁ p₂ => by ext f; exact f.1.map_add p₁ p₂
      map_smul' := fun c p => by ext f; exact f.1.map_smul c p }

/-- Factor `Γ_E`-action on `P ⊗[ℂ] (Fin R_dim → ℂ)` twisted by `ξ : Γ_E →* ℂˣ` and
`R_hom : Γ_E →* Matrix (Fin R_dim) (Fin R_dim) ℂ`. -/
noncomputable def twistedMatrixTensorRep {Γ_E P : Type*} [Group Γ_E]
    [AddCommGroup P] [Module ℂ P] {R_dim : ℕ}
    (ρ_P : Γ_E →* (P →ₗ[ℂ] P))
    (R_hom : Γ_E →* Matrix (Fin R_dim) (Fin R_dim) ℂ)
    (ξ : Γ_E →* ℂˣ) :
    Γ_E →* (TensorProduct ℂ P (Fin R_dim → ℂ) →ₗ[ℂ] TensorProduct ℂ P (Fin R_dim → ℂ)) where
  toFun g := (ξ g : ℂ) • TensorProduct.map (ρ_P g) (Matrix.toLin' (R_hom g))
  map_one' := by
    apply TensorProduct.ext'
    intro p v
    simp
  map_mul' g₁ g₂ := by
    apply TensorProduct.ext'
    intro p v
    simp only [LinearMap.smul_apply, Module.End.mul_apply, TensorProduct.map_tmul,
      map_mul, Units.val_mul, Matrix.toLin'_apply, Matrix.mulVec_mulVec, map_smul,
      TensorProduct.smul_tmul', smul_smul]

/-! ### Symmetric-Power Representation `Sym^m(A)` and Universal Trace Recurrence on `M₂(ℂ)` -/

/-- Universal `2 × 2` symmetric-power trace polynomial:
`symPow2TracePoly m (Tr A) (det A) = Tr (Sym^m A)` for every `A : Matrix (Fin 2) (Fin 2) ℂ`
(including repeated eigenvalues and `m = 0`). -/
def symPow2TracePoly : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, t, _ => t
  | m + 2, t, d => t * symPow2TracePoly (m + 1) t d - d * symPow2TracePoly m t d

/-- Concrete `(m + 1) × (m + 1)` matrix of `Sym^m(A)` in the monomial basis `X^{m - j} Y^j`
(`j : Fin (m + 1)`) for any `2 × 2` complex matrix `A`. -/
noncomputable def symPow2Mat (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j =>
    (((Polynomial.C (A 0 0) + Polynomial.C (A 1 0) * Polynomial.X) ^ (m - j.1) *
      (Polynomial.C (A 0 1) + Polynomial.C (A 1 1) * Polynomial.X) ^ j.1)).coeff i.1

end MixedSatoTate
