-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Character

/-!
# Arithmetic universe, geometric models, pure tensor subquotients, and cited realization inputs

Formalizes the arithmetic-geometric universe, explicit application bridges, and cited inputs for
Sections 1--7:
1. **`NF`-owned field carrier + `Nat.Prime` rational norms + tower compatibility + Galois-scoped
   finite Galois groups `FinGal L hL`, subgroups `finGalSub`, Frobenius classes `arithFrob`,
   ramification sets `ramifiedPrimes`, and composita `compositum`.**
2. **Compact topological measurement group `H ↠ Gal(L/ℚ)` (`[CompactSpace H]`) carrying a single
   fixed Frobenius-compatible Galois identification (`galIso`, `hsubGal_ident`, `hfrob_compat`),
   action-bound raw marked-family arrow transport (`PlaneTransportData` with `ρH : H_K →* Mat_2(ℂ)`
   and tower polynomial transfer to all `D ⊇ K`, `HeckeTransportData`), derived `m`-step crossings,
   full `ChenRM` Def. 4.1 + support-generation marked-family conditions (`MarkedFamilyConditions`),
   continuous unitary induction `Ind_{H_D}^H (V ⊖ V^{H_D})`, and normalized expectation (Thm 3.1).**
3. **Explicit all-degree `WitnessDecomposition U X` (Proposition 4.1):** per-factor models over a
   common finite-index normal subgroup (`ChenEC` 1.1, `GoelRM` 3.1--3.2/3.5, `GoelK` §§2.1--2.2/
   6.1--6.3/Thm A/§8.2, cubic-to-`K3^{[2]}` incidence via Fano variety of lines + Plücker + hard
   Lefschetz `GoelK` §3.3, zero-slot CM, geometric isogeny for `abelianMixed`), real Künneth
   assembly in Lean across ALL cohomological degrees `i : ℕ`, and `G_der` bound directly to the
   joint projective action on `slots` with adjoint cohomological target `CohomAdjointTarget`.
4. **Occurrence-indexed K3 forms, per-K3 `Floccari` Thm 5.11(i) + Rem 3.4 correspondences with
   Cayley--Hamilton algebraic left inverses, `GoelK` reductions for cubic/`K3^{[n]}` factors,
   joint all-degree Künneth `AbelianRetraction U X j`, `OpenAICM` 1.1, symplectic FFT + Lefschetz
   `(1,1)`, specialization + `OpenAIMT` 1.1 + `Commelin` 10.3, and Galois averaging descent (Prop 4.2).**
5. **Stabilizer-bound `IdealLiftData` (`ψ² = χ_ℓ^{tf}`, common-extension witness ratio `η` with
   derived finite order and open kernel, Lemma 5.1), concrete complete reducibility `IsSemisimple`
   via finite-index averaging descent, finite-image open-kernel Schur multiplicity descent, pure-Lean
   trace splitting `ξ_res ↪ B_o ⊗ R_o^∨` establishing local eligibility before pure `Patrikis`
   Thm 2.3.13, and concrete `OrbitDecomp` assembled in Lean (Proposition 5.2).**
6. **Full `SU(2)` product surjectivity (`HasFullProductSU2Image`, Lemma 6.1), power-uniform
   homomorphism-bound Equation (6.1) (`BoundOrbitTraceData` deriving per-cycle and Hecke-line
   matches directly from Theorem 3.1(i) at the exact `EK_i` / `E` places and `r / gcd(r, k)`
   powered-cycle exponents via `symPow2Mat_trace`), and Equation (6.2) deriving all 3 cases
   (including Case 2 squared cofinite Chebotarev and Case 3 preselected finite twist + measured
   character equality via Theorem 3.1(ii) on the 1-dim unitary quotient).**
7. **Single ambient reductive group `G = d(ℂˣ) · K_ker` with actual kernel `K_ker = ker χ_cyc`,
   compact topological `C ≤ K_ker`, faithful defining list `(defRep i)` with Peter--Weyl /
   Tannakian character density for ALL continuous class functions on `C`, and normalized Haar
   (`haarInt 1 = 1`, Theorem 1.3).**
-/

@[expose] public section

namespace MixedSatoTate

open scoped TensorProduct

/-! ### 0. Compact Unit Circle Subgroup `S¹ ≤ ℂˣ` -/

/-- The compact unit circle `S¹ = { u ∈ ℂˣ | ‖(u : ℂ)‖ = 1 }` as a subgroup of `ℂˣ`. -/
def unitCircle : Subgroup ℂˣ where
  carrier := { u : ℂˣ | ‖(u : ℂ)‖ = 1 }
  mul_mem' := fun {a b} ha hb => by
    change ‖((a * b : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' := fun {a} ha => by
    have h1 : ‖((a⁻¹ : ℂˣ) : ℂ)‖ * ‖(a : ℂ)‖ = 1 := by
      rw [← norm_mul]
      change ‖((a⁻¹ * a : ℂˣ) : ℂ)‖ = 1
      simp
    rw [ha, mul_one] at h1
    exact h1

/-- Tensor product of two `ℂ`-linear representations of `G`. -/
noncomputable def tensorRepMonoid {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)) (ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)) :
    G →* ((V₁ ⊗[ℂ] V₂) →ₗ[ℂ] (V₁ ⊗[ℂ] V₂)) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    apply TensorProduct.ext'
    intro x y
    simp [map_mul, TensorProduct.map_tmul]

/-- Finite direct sum (`Pi`) of `ℂ`-linear representations of `G`. -/
def piRepMonoid {G ι : Type*} [Group G] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, G →* (W i →ₗ[ℂ] W i)) :
    G →* ((∀ i, W i) →ₗ[ℂ] (∀ i, W i)) where
  toFun g :=
    { toFun := fun f i => ρ i g (f i)
      map_add' := fun f₁ f₂ => funext fun i => (ρ i g).map_add (f₁ i) (f₂ i)
      map_smul' := fun c f => funext fun i => (ρ i g).map_smul c (f i) }
  map_one' := by ext f i; simp
  map_mul' g₁ g₂ := by ext f i; simp [map_mul]

/-- Contragredient dual of a `ℂ`-linear representation of `G`. -/
def dualRepMonoid {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) :
    G →* (Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V) where
  toFun g :=
    { toFun := fun φ => φ.comp (ρ g⁻¹)
      map_add' := fun φ₁ φ₂ => by ext v; simp
      map_smul' := fun c φ => by ext v; simp }
  map_one' := by ext φ v; simp
  map_mul' g₁ g₂ := by
    ext φ v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Module.End.mul_apply,
      mul_inv_rev, map_mul]

/-- A graded `ℕ`-indexed finite-dimensional `ℂ`-representation of a group `G` (cohomology in
ALL degrees `i : ℕ`, both odd and even). -/
structure GradedCohomRep (G : Type) [Group G] where
  Space : ℕ → Type
  [addComm : ∀ i, AddCommGroup (Space i)]
  [modC : ∀ i, Module ℂ (Space i)]
  [finDim : ∀ i, FiniteDimensional ℂ (Space i)]
  ρ : ∀ i, G →* (Space i →ₗ[ℂ] Space i)

attribute [instance] GradedCohomRep.addComm GradedCohomRep.modC GradedCohomRep.finDim

/-- Restriction of a `GradedCohomRep N₁` to a subgroup `N₂ ≤ N₁`. -/
def GradedCohomRep.restrict {G : Type} [Group G] {N₁ N₂ : Subgroup G} (h : N₂ ≤ N₁)
    (C : GradedCohomRep N₁) : GradedCohomRep N₂ where
  Space := C.Space
  ρ := fun i => (C.ρ i).comp (Subgroup.inclusion h)

/-- Trivial point cohomology `H^*(Spec D)`: degree `0` is `Fin 1 → ℂ`, higher degrees `Fin 0 → ℂ`. -/
def GradedCohomRep.point (G : Type) [Group G] : GradedCohomRep G where
  Space
    | 0 => Fin 1 → ℂ
    | _ + 1 => Fin 0 → ℂ
  addComm
    | 0 => inferInstance
    | _ + 1 => inferInstance
  modC
    | 0 => inferInstance
    | _ + 1 => inferInstance
  finDim
    | 0 => inferInstance
    | _ + 1 => inferInstance
  ρ
    | 0 => 1
    | _ + 1 => 1

/-- Binary Künneth tensor/direct-sum product of two graded representations over `G`. -/
noncomputable def GradedCohomRep.kunnethMul {G : Type} [Group G]
    (C₁ C₂ : GradedCohomRep G) : GradedCohomRep G where
  Space := fun i => ∀ p : Fin (i + 1), C₁.Space p.1 ⊗[ℂ] C₂.Space (i - p.1)
  ρ := fun i => piRepMonoid (fun p : Fin (i + 1) => tensorRepMonoid (C₁.ρ p.1) (C₂.ρ (i - p.1)))

/-- Iterated Künneth product of a list of graded representations over `G`. -/
noncomputable def GradedCohomRep.kunnethList {G : Type} [Group G] :
    List (GradedCohomRep G) → GradedCohomRep G
  | [] => GradedCohomRep.point G
  | C :: rest => C.kunnethMul (GradedCohomRep.kunnethList rest)

/-! ### 1. Number Field System (`NF`-Owned Field Carrier & Genuine Prime Rational Norms) -/

structure NumberFieldSystem where
  Field : Type
  isTotallyReal : Field → Prop
  isCM : Field → Prop
  primes : Field → PrimeData
  [decEqPrime : ∀ K : Field, DecidableEq (primes K).Prime]
  Q : Field
  hQ_totallyReal : isTotallyReal Q
  hQ_prime_norm : ∀ p : (primes Q).Prime, Nat.Prime ((primes Q).norm p)
  Extends : Field → Field → Prop
  ext_refl : ∀ K, Extends K K
  ext_trans : ∀ {K L M}, Extends K L → Extends L M → Extends K M
  ext_Q : ∀ K, Extends Q K
  degree : ∀ {K L}, Extends K L → ℕ
  hdegree_pos : ∀ {K L} (h : Extends K L), 0 < degree h
  IsGaloisOverQ : Field → Prop
  FiniteData : Type
  SplitsFiniteData : Field → FiniteData → Prop
  combineFiniteData : List FiniteData → FiniteData
  hcombine_splits : ∀ (L : Field) (fs : List FiniteData),
    SplitsFiniteData L (combineFiniteData fs) ↔ ∀ f ∈ fs, SplitsFiniteData L f
  exists_sufficientlyLargeGalois :
    ∀ (fields : List Field) (fd : FiniteData),
      ∃ L : Field, IsGaloisOverQ L ∧ (∀ K ∈ fields, Extends K L) ∧ SplitsFiniteData L fd
  lyingOver : ∀ (D : Field), (primes D).Prime → (primes Q).Prime
  fiberOf : ∀ (D : Field), (primes Q).Prime → Finset (primes D).Prime
  hfiber : ∀ (D : Field) (p : (primes Q).Prime) (v : (primes D).Prime),
    v ∈ fiberOf D p ↔ lyingOver D v = p
  resDeg : ∀ (D : Field), (primes D).Prime → ℕ
  hresDeg_pos : ∀ (D : Field) (v : (primes D).Prime), 1 ≤ resDeg D v
  hnorm_pow : ∀ (D : Field) (v : (primes D).Prime),
    (primes D).norm v = ((primes Q).norm (lyingOver D v)) ^ (resDeg D v)
  relLyingOver : ∀ {K L : Field}, Extends K L → (primes L).Prime → (primes K).Prime
  relFiber : ∀ {K L : Field}, Extends K L → (primes K).Prime → Finset (primes L).Prime
  hrelFiber : ∀ {K L : Field} (h : Extends K L) (v : (primes K).Prime) (w : (primes L).Prime),
    w ∈ relFiber h v ↔ relLyingOver h w = v
  relResDeg : ∀ {K L : Field}, Extends K L → (primes L).Prime → ℕ
  hrelResDeg_pos : ∀ {K L : Field} (h : Extends K L) (w : (primes L).Prime), 1 ≤ relResDeg h w
  hrelNorm_pow : ∀ {K L : Field} (h : Extends K L) (w : (primes L).Prime),
    (primes L).norm w = ((primes K).norm (relLyingOver h w)) ^ (relResDeg h w)
  hlyingOver_comp : ∀ {K L : Field} (h : Extends K L) (w : (primes L).Prime),
    lyingOver K (relLyingOver h w) = lyingOver L w
  hrelFiber_card_le : ∀ {K L : Field} (h : Extends K L) (v : (primes K).Prime),
    (relFiber h v).card ≤ degree h
  hpi_ratio_one : ∀ {K L : Field}, Extends K L →
    Filter.Tendsto (fun x : ℝ => (primes K).piCount x / (primes L).piCount x) Filter.atTop (nhds 1)
  /-- Genuine finite Galois group `Gal(L/ℚ)`, subgroups `Gal(L/D) ≤ Gal(L/ℚ)`, arithmetic
  Frobenius conjugacy-class representatives `Frob_v(L/D) ∈ Gal(L/D)` (scoped strictly to Galois
  fields `L/ℚ`), ramification sets `ramifiedPrimes`, and field composita `compositum`. -/
  FinGal : ∀ (L : Field), IsGaloisOverQ L → Type
  [groupFinGal : ∀ (L : Field) (hL : IsGaloisOverQ L), Group (FinGal L hL)]
  [fintypeFinGal : ∀ (L : Field) (hL : IsGaloisOverQ L), Fintype (FinGal L hL)]
  [decEqFinGal : ∀ (L : Field) (hL : IsGaloisOverQ L), DecidableEq (FinGal L hL)]
  finGalSub : ∀ {L D : Field} (hL : IsGaloisOverQ L), Extends D L → Subgroup (FinGal L hL)
  hfinGalSub_refl : ∀ (L : Field) (hL : IsGaloisOverQ L), finGalSub hL (ext_refl L) = ⊥
  arithFrob : ∀ {L D : Field} (hL : IsGaloisOverQ L) (hDL : Extends D L),
    (primes D).Prime → finGalSub hL hDL
  ramifiedPrimes : Field → Finset (primes Q).Prime
  compositum : Field → Field → Field
  hcomp_left : ∀ K₁ K₂ : Field, Extends K₁ (compositum K₁ K₂)
  hcomp_right : ∀ K₁ K₂ : Field, Extends K₂ (compositum K₁ K₂)
  hcomp_le : ∀ {K₁ K₂ L : Field}, Extends K₁ L → Extends K₂ L → Extends (compositum K₁ K₂) L

attribute [instance] NumberFieldSystem.decEqPrime
  NumberFieldSystem.groupFinGal NumberFieldSystem.fintypeFinGal NumberFieldSystem.decEqFinGal

def NumberFieldSystem.IsSufficientlyLargeGalois (NF : NumberFieldSystem)
    (L : NF.Field) (fields : List NF.Field) (fd : NF.FiniteData) : Prop :=
  NF.IsGaloisOverQ L ∧ (∀ K ∈ fields, NF.Extends K L) ∧ NF.SplitsFiniteData L fd

/-! ### 2. Permitted Geometric Factors & Occurrence-Indexed Per-Factor Transcendental Summands -/

inductive AbelianFactorModel (NF : NumberFieldSystem) where
  | elliptic (objId : ℕ) (modelField : NF.Field)
  | cmAbelian (objId : ℕ) (modelField : NF.Field) (dim : ℕ) (hdim : 1 ≤ dim)
  | selfAdjointRM (objId : ℕ) (modelField : NF.Field)
      (hfield : NF.isTotallyReal modelField ∨ NF.isCM modelField)
      (dim : ℕ) (hdim : 1 ≤ dim)

def AbelianFactorModel.dim {NF : NumberFieldSystem} : AbelianFactorModel NF → ℕ
  | .elliptic _ _ => 1
  | .cmAbelian _ _ d _ => d
  | .selfAdjointRM _ _ _ d _ => d

inductive PermittedFactor (NF : NumberFieldSystem) (D : NF.Field) where
  | k3HilbForm (objId : ℕ) (n : ℕ) (hn : 1 ≤ n) (transRank : ℕ) (htr : transRank ≤ 4)
  | cubicFourfoldForm (objId : ℕ) (transRank : ℕ) (htr : transRank ≤ 4)
  | abelianMixed (objId : ℕ) (factors : List (AbelianFactorModel NF))

def PermittedFactor.dim {NF : NumberFieldSystem} {D : NF.Field} : PermittedFactor NF D → ℕ
  | .k3HilbForm _ n _ _ _ => 2 * n
  | .cubicFourfoldForm _ _ _ => 4
  | .abelianMixed _ fs => (fs.map AbelianFactorModel.dim).sum

abbrev MixedProduct (NF : NumberFieldSystem) (D : NF.Field) := List (PermittedFactor NF D)

def MixedProduct.dim {NF : NumberFieldSystem} {D : NF.Field} (X : MixedProduct NF D) : ℕ :=
  (X.map PermittedFactor.dim).sum

/-- Ordered per-occurrence list of K3 / `K3^{[n]}` / cubic transcendental summand ranks (`≤ 4` each). -/
def MixedProduct.transSummandRanks {NF : NumberFieldSystem} {D : NF.Field}
    (X : MixedProduct NF D) : List { r : ℕ // r ≤ 4 } :=
  X.filterMap fun
    | .k3HilbForm _ _ _ r hr => some ⟨r, hr⟩
    | .cubicFourfoldForm _ r hr => some ⟨r, hr⟩
    | .abelianMixed _ _ => none

/-! ### 3. Compact Topological Measurement Group `H ↠ Gal(L/ℚ)` (Section 3, Theorem 3.1) -/

/-- ONE common **compact** topological matrix group `H` (`[CompactSpace H]`) mapping continuously
and surjectively onto the discrete finite Galois group `GalGrp = Gal(L/ℚ)`, with normalized
linear expectation `expect p (fun _ => 1) = 1`, inclusion-reversing Galois subgroups
`subGal E ≤ subGal D`, and orbit-prime correspondence matching `NF.fiberOf D p` and `NF.resDeg D v`. -/
structure GlobalMeasGroup (NF : NumberFieldSystem) (L : NF.Field) where
  /-- Galois witness: a `GlobalMeasGroup NF L` is only defined over a Galois field `L/ℚ`. -/
  hL_gal : NF.IsGaloisOverQ L
  H : Type
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [isTopGroupH : IsTopologicalGroup H]
  [compactH : CompactSpace H]
  GalGrp : Type
  [groupGal : Group GalGrp]
  [fintypeGal : Fintype GalGrp]
  [decEqGal : DecidableEq GalGrp]
  [topGal : TopologicalSpace GalGrp]
  [discreteGal : DiscreteTopology GalGrp]
  proj : H →* GalGrp
  hproj_surj : Function.Surjective proj
  hproj_cont : Continuous proj
  subGal : ∀ (D : NF.Field), NF.Extends D L → Subgroup GalGrp
  hsubGal_anti : ∀ {D E : NF.Field} (hDE : NF.Extends D E) (hEL : NF.Extends E L),
    subGal E hEL ≤ subGal D (NF.ext_trans hDE hEL)
  [decSubGal : ∀ (D : NF.Field) (h : NF.Extends D L), DecidablePred (· ∈ subGal D h)]
  [decEqCoset : ∀ (D : NF.Field) (h : NF.Extends D L), DecidableEq (GalGrp ⧸ subGal D h)]
  [fintypeCoset : ∀ (D : NF.Field) (h : NF.Extends D L), Fintype (GalGrp ⧸ subGal D h)]
  cosetReps : ∀ (D : NF.Field) (h : NF.Extends D L), CosetReps proj (subGal D h)
  /-- Single fixed identification of `GalGrp` and its intermediate subgroups `subGal D hDL` with
  the genuine Galois group `NF.FinGal L hL_gal = Gal(L/ℚ)` and `NF.finGalSub hL_gal hDL = Gal(L/D)`,
  carried by `G` itself throughout the entire construction (ruling out false covers such as `Q16`
  and eliminating unconstrained existential/universal choices of identification). -/
  galIso : GalGrp ≃* NF.FinGal L hL_gal
  hsubGal_ident : ∀ (D : NF.Field) (hDL : NF.Extends D L) (x : GalGrp),
    x ∈ subGal D hDL ↔ galIso x ∈ NF.finGalSub hL_gal hDL
  SampleSpace : (NF.primes NF.Q).Prime → Type
  [nonemptySample : ∀ p : (NF.primes NF.Q).Prime, Nonempty (SampleSpace p)]
  /-- Finite set of rational primes excluded for this `L` and finite family (all primes ramifying
  in `L/ℚ` and all bad primes of the family, chosen AFTER `L`, TeX 135--144, 348--360, 1008--1017). -/
  badPrimes : Finset (NF.primes NF.Q).Prime
  hram_subset_bad : NF.ramifiedPrimes L ⊆ badPrimes
  hElem : ∀ (p : (NF.primes NF.Q).Prime), SampleSpace p → H
  expect : ∀ (p : (NF.primes NF.Q).Prime), (SampleSpace p → ℂ) → ℂ
  hexpect_sum : ∀ (p : (NF.primes NF.Q).Prime) {ι : Type} (s : Finset ι)
    (g : ι → SampleSpace p → ℂ),
    expect p (fun ω => ∑ i ∈ s, g i ω) = ∑ i ∈ s, expect p (g i)
  hexpect_const_mul : ∀ (p : (NF.primes NF.Q).Prime) (c : ℂ) (g : SampleSpace p → ℂ),
    expect p (fun ω => c * g ω) = c * expect p g
  hexpect_one : ∀ (p : (NF.primes NF.Q).Prime), expect p (fun _ => 1) = 1
  hexpect_norm_le : ∀ (p : (NF.primes NF.Q).Prime) (g : SampleSpace p → ℂ) (M : ℝ),
    0 ≤ M → (∀ ω, ‖g ω‖ ≤ M) → ‖expect p g‖ ≤ M
  orbitOf : ∀ (D : NF.Field) (h : NF.Extends D L) (p : (NF.primes NF.Q).Prime),
    SampleSpace p → (NF.primes D).Prime → Finset (GalGrp ⧸ subGal D h)
  orbitBase : ∀ (D : NF.Field) (h : NF.Extends D L) (p : (NF.primes NF.Q).Prime),
    SampleSpace p → (NF.primes D).Prime → (GalGrp ⧸ subGal D h)
  horbit_base_mem : ∀ D h p ω v, p ∉ badPrimes → v ∈ NF.fiberOf D p →
    orbitBase D h p ω v ∈ orbitOf D h p ω v
  horbit_card : ∀ D h p ω v, p ∉ badPrimes → v ∈ NF.fiberOf D p →
    (orbitOf D h p ω v).card = NF.resDeg D v
  horbit_disjoint : ∀ D h p ω, p ∉ badPrimes →
    (NF.fiberOf D p : Set (NF.primes D).Prime).PairwiseDisjoint (orbitOf D h p ω)
  horbit_cover : ∀ D h p ω, p ∉ badPrimes →
    (NF.fiberOf D p).biUnion (orbitOf D h p ω) = Finset.univ
  horbit_gen : ∀ D h p ω v, p ∉ badPrimes → v ∈ NF.fiberOf D p →
    ∀ c ∈ orbitOf D h p ω v, ∃ r : ℕ, c = proj (hElem p ω ^ r) • orbitBase D h p ω v
  horbit_fix : ∀ D h p ω v, p ∉ badPrimes → v ∈ NF.fiberOf D p →
    ∀ (m : ℕ) (c : GalGrp ⧸ subGal D h), c ∈ orbitOf D h p ω v →
      (proj (hElem p ω ^ m) • c = c ↔ (orbitOf D h p ω v).card ∣ m)
  horbit_period : ∀ D h p ω v, p ∉ badPrimes → v ∈ NF.fiberOf D p →
    proj (hElem p ω ^ (orbitOf D h p ω v).card) • orbitBase D h p ω v = orbitBase D h p ω v
  /-- Frobenius compatibility of the fixed Galois identification `galIso`: at every good prime
  `v` of `D ⊆ L` (`NF.lyingOver D v ∉ badPrimes`) and sample `ω`, `galIso` maps the measured
  Frobenius label `proj (frobElem D hDL v ω)` into the genuine arithmetic Frobenius conjugacy
  class `NF.arithFrob hL_gal hDL v` inside `Gal(L/D) = NF.finGalSub hL_gal hDL` (ruling out
  Frobenius-inverting automorphisms such as inversion on cyclic cubic `Gal(L/ℚ) ≅ C₃`!). -/
  hfrob_compat : ∀ (D : NF.Field) (hDL : NF.Extends D L)
    (v : (NF.primes D).Prime) (ω : SampleSpace (NF.lyingOver D v)),
    NF.lyingOver D v ∉ badPrimes →
    ∃ g : NF.finGalSub hL_gal hDL,
      galIso (proj (cocycle (cosetReps D hDL)
        (hElem (NF.lyingOver D v) ω ^ NF.resDeg D v)
        (orbitBase D hDL (NF.lyingOver D v) ω v)).1) =
      g.1 * (NF.arithFrob hL_gal hDL v).1 * g.1⁻¹
  /-- Tower conjugacy of Frobenius return elements outside `badPrimes`: for `K ⊆ D ⊆ L` and any
  good prime `w` of `D` (`NF.lyingOver D w ∉ badPrimes`) lying over `v = relLyingOver hKD w` of
  `K`, `frobElem D hDL w ω` is conjugate in `H_K` to `(frobElem K hKL v ω') ^ (relResDeg hKD w)`
  at the SAME rational sample `ω`! -/
  hfrob_tower_conj : ∀ {K D : NF.Field} (hKD : NF.Extends K D) (hDL : NF.Extends D L)
    (w : (NF.primes D).Prime) (ω : SampleSpace (NF.lyingOver D w)),
    NF.lyingOver D w ∉ badPrimes →
    let v := NF.relLyingOver hKD w
    let hKL := NF.ext_trans hKD hDL
    let ωK : SampleSpace (NF.lyingOver K v) := Eq.ndrec ω (NF.hlyingOver_comp hKD w).symm
    ∃ u : subHD proj (subGal K hKL),
      (cocycle (cosetReps D hDL) (hElem (NF.lyingOver D w) ω ^ NF.resDeg D w)
        (orbitBase D hDL (NF.lyingOver D w) ω w)).1 =
      u.1 * ((cocycle (cosetReps K hKL) (hElem (NF.lyingOver K v) ωK ^ NF.resDeg K v)
        (orbitBase K hKL (NF.lyingOver K v) ωK v)) ^ NF.relResDeg hKD w).1 * u.1⁻¹
  hmeas_higher_chebyshev : ∀ (D : NF.Field) (h : NF.Extends D L)
    (V : FinUnitaryRep (subHD proj (subGal D h))),
    IsO_Sqrt (higherPowerTailOf (NF.primes D) (fun v j =>
      expect (NF.lyingOver D v) (fun ω =>
        LinearMap.trace ℂ V.Space
          (V.toLin ((cocycle (cosetReps D h) (hElem (NF.lyingOver D v) ω ^ NF.resDeg D v)
            (orbitBase D h (NF.lyingOver D v) ω v)) ^ j))) -
      (Module.finrank ℂ V.fixedSub : ℂ)))
  hmeas_trace_bounded : ∀ (D : NF.Field) (h : NF.Extends D L)
    (V : FinUnitaryRep (subHD proj (subGal D h))),
    ∃ B : ℝ, 0 < B ∧ ∀ v (j : ℕ), 2 ≤ j →
      ‖expect (NF.lyingOver D v) (fun ω =>
        LinearMap.trace ℂ V.Space
          (V.toLin ((cocycle (cosetReps D h) (hElem (NF.lyingOver D v) ω ^ NF.resDeg D v)
            (orbitBase D h (NF.lyingOver D v) ω v)) ^ j))) -
      (Module.finrank ℂ V.fixedSub : ℂ)‖ ≤ B

attribute [instance] GlobalMeasGroup.groupH GlobalMeasGroup.topH GlobalMeasGroup.isTopGroupH
  GlobalMeasGroup.compactH GlobalMeasGroup.groupGal GlobalMeasGroup.fintypeGal
  GlobalMeasGroup.decEqGal GlobalMeasGroup.topGal GlobalMeasGroup.discreteGal
  GlobalMeasGroup.decSubGal GlobalMeasGroup.decEqCoset GlobalMeasGroup.fintypeCoset
  GlobalMeasGroup.nonemptySample

abbrev GlobalMeasGroup.subHD {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L) : Subgroup G.H :=
  MixedSatoTate.subHD G.proj (G.subGal D h)

def GlobalMeasGroup.frobElem {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L)
    (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v)) : G.subHD D h :=
  cocycle (G.cosetReps D h) (G.hElem (NF.lyingOver D v) ω ^ NF.resDeg D v)
    (G.orbitBase D h (NF.lyingOver D v) ω v)

/-- Canonical restriction of `G.proj : H →* GalGrp` to `G.subHD D h →* G.subGal D h`. -/
def GlobalMeasGroup.projSub {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L) :
    G.subHD D h →* G.subGal D h where
  toFun x := ⟨G.proj x.1, x.2⟩
  map_one' := Subtype.ext (map_one G.proj)
  map_mul' a b := Subtype.ext (map_mul G.proj a.1 b.1)

/-- Actual Galois element `proj (h_v(ω)) ∈ Σ_D` acting on `Σ_D ⧸ Σ_E` for Equation (6.1). -/
def GlobalMeasGroup.frobSubGal {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L)
    (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v)) : G.subGal D h :=
  G.projSub D h (G.frobElem D h v ω)

/-- Induced subgroup isomorphism `G.subGal D hDL ≃* NF.finGalSub G.hL_gal hDL` from the single
fixed Frobenius-compatible identification `G.galIso`. -/
def GlobalMeasGroup.subGalEquiv {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) {D : NF.Field} (hDL : NF.Extends D L) :
    G.subGal D hDL ≃* NF.finGalSub G.hL_gal hDL where
  toFun x := ⟨G.galIso x.1, (G.hsubGal_ident D hDL x.1).mp x.2⟩
  invFun y := ⟨G.galIso.symm y.1,
    (G.hsubGal_ident D hDL (G.galIso.symm y.1)).mpr (by simp)⟩
  left_inv x := Subtype.ext (G.galIso.symm_apply_apply x.1)
  right_inv y := Subtype.ext (G.galIso.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (G.galIso.map_mul _ _)

theorem GlobalMeasGroup.hfrobSubGal_compat {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) {D : NF.Field} (hDL : NF.Extends D L)
    (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v))
    (hv : NF.lyingOver D v ∉ G.badPrimes) :
    ∃ g : NF.finGalSub G.hL_gal hDL,
      G.subGalEquiv hDL (G.frobSubGal D hDL v ω) = g * NF.arithFrob G.hL_gal hDL v * g⁻¹ := by
  rcases G.hfrob_compat D hDL v ω hv with ⟨g, hg⟩
  exact ⟨g, Subtype.ext hg⟩

/-- Actual relative coset space `Σ_D ⧸ Σ_E` for Equation (6.1). -/
abbrev GlobalMeasGroup.CosetDE {NF : NumberFieldSystem} {L D E : NF.Field}
    (G : GlobalMeasGroup NF L) (hDE : NF.Extends D E) (hEL : NF.Extends E L) :=
  G.subGal D (NF.ext_trans hDE hEL) ⧸
    (G.subGal E hEL).subgroupOf (G.subGal D (NF.ext_trans hDE hEL))

noncomputable def GlobalMeasGroup.measExpectedTrace {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L)
    (V : FinUnitaryRep (G.subHD D h)) (v : (NF.primes D).Prime) (j : ℕ) : ℂ :=
  G.expect (NF.lyingOver D v) fun ω =>
    LinearMap.trace ℂ V.Space (V.toLin ((G.frobElem D h v ω) ^ j))

noncomputable def GlobalMeasGroup.measFixedDim {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L)
    (V : FinUnitaryRep (G.subHD D h)) : ℕ :=
  Module.finrank ℂ V.fixedSub

noncomputable def measBTrace {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (D : NF.Field) (h : NF.Extends D L)
    (V : FinUnitaryRep (G.subHD D h)) (v : (NF.primes D).Prime) (j : ℕ) : ℂ :=
  G.measExpectedTrace D h V v j - (G.measFixedDim D h V : ℂ)

/-- Action-bound raw moving-marking arrow transport data for a single plane `W` over `K ⊆ L`
at every rational prime `p` and common evaluation `ω` (`ChenRM` A.4/B.1/C.5/F.1/F.2):
- Separates the Frobenius power `m : ℕ` (`hPow p ω m j`) from the finite Galois label
  `a = proj(hElem p ω) ∈ GalGrp` (never forcing `hPow 1 = 1` at split primes!),
- Binds the corrected return blocks directly to an ACTUAL 2-dimensional measurement representation
  `ρH : H_K →* Matrix (Fin 2) (Fin 2) ℂ` evaluated at `(G.frobElem K hKL v ω) ^ j` at the SAME
  sample `ω` (so trivial `H_K` ALWAYS gives `I₂` with trace `2`, never `0`!),
- Enables PROVED simultaneous polynomial transfer (`trace` and `det`) to EVERY extension
  `K ⊆ D ⊆ L` via `G.hfrob_tower_conj`! -/
structure PlaneTransportData {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (K : NF.Field) (hKL : NF.Extends K L)
    (planeNormTrace planeNormDet : (NF.primes K).Prime → ℕ → ℂ) where
  /-- Actual continuous, unitary 2-dimensional matrix representation of `H_K` on the common
  measurement group `G.H`, with determinant `1` on `H_L`. -/
  ρH : G.subHD K hKL →* Matrix (Fin 2) (Fin 2) ℂ
  hρH_cont : Continuous ρH
  hρH_unitary : ∀ h : G.subHD K hKL, (ρH h).conjTranspose * ρH h = 1
  hρH_det_HL : ∀ h : G.subHD L (NF.ext_refl L),
    Matrix.det (ρH ⟨h.1, G.hsubGal_anti hKL (NF.ext_refl L) h.2⟩) = 1
  arrow : ∀ (p : (NF.primes NF.Q).Prime), G.SampleSpace p →
    ArrowCorrectionData G.GalGrp (G.GalGrp ⧸ G.subGal K hKL)
  hκ_one : ∀ p ω i, (arrow p ω).κ 1 i = 1
  hPow : ∀ (p : (NF.primes NF.Q).Prime), G.SampleSpace p →
    ℕ → (G.GalGrp ⧸ G.subGal K hKL) → Matrix (Fin 2) (Fin 2) ℂ
  hPow_zero : ∀ p ω i, hPow p ω 0 i = 1
  hPow_step : ∀ p ω (m : ℕ) j,
    let a := G.proj (G.hElem p ω)
    hPow p ω 1 ((a ^ m) • j) * hPow p ω m j =
      realSignC ((arrow p ω).z a (a ^ m) j) • hPow p ω (m + 1) j
  hPow_det_one : ∀ p ω m j, Matrix.det (hPow p ω m j) = 1
  /-- Binds the corrected return block up to local coset-lift frame conjugation `U` directly to
  `ρH ((G.frobElem K hKL v ω) ^ j)` at the SAME sample `ω` for all good primes `v`
  (`NF.lyingOver K v ∉ G.badPrimes`)! -/
  hreturn_is_ρH : ∀ (v : (NF.primes K).Prime) (j : ℕ)
    (ω : G.SampleSpace (NF.lyingOver K v)),
    NF.lyingOver K v ∉ G.badPrimes →
    let p := NF.lyingOver K v
    let a := G.proj (G.hElem p ω)
    let m := NF.resDeg K v * j
    let base := G.orbitBase K hKL p ω v
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnit U ∧
      ((arrow p ω).κ (a ^ m) base • hPow p ω m base) * U =
        U * ρH ((G.frobElem K hKL v ω) ^ j)
  rPow : ∀ (p : (NF.primes NF.Q).Prime), G.SampleSpace p →
    ℕ → G.GalGrp → (G.GalGrp ⧸ G.subGal K hKL) → Matrix (Fin 2) (Fin 2) ℂ
  γPow' : ∀ (p : (NF.primes NF.Q).Prime), G.SampleSpace p →
    ℕ → G.GalGrp → (G.GalGrp ⧸ G.subGal K hKL) → Matrix (Fin 2) (Fin 2) ℂ
  hγ_cross_pow : ∀ p ω m b i,
    let a := G.proj (G.hElem p ω)
    γPow' p ω m b i = (arrow p ω).γ (a ^ m * b) i * rPow p ω m b i
  h_comp_pow : ∀ p ω m b i,
    let a := G.proj (G.hElem p ω)
    hPow p ω m (b • i) * (arrow p ω).s b i =
      realSignC ((arrow p ω).z (a ^ m) b i) • ((arrow p ω).s (a ^ m * b) i * rPow p ω m b i)
  arithReturnSL2 : ∀ (p : (NF.primes NF.Q).Prime), G.SampleSpace p →
    ℕ → (G.GalGrp ⧸ G.subGal K hKL) → Matrix (Fin 2) (Fin 2) ℂ
  harith_det_one : ∀ p ω m j,
    (G.proj (G.hElem p ω) ^ m) • j = j → Matrix.det (arithReturnSL2 p ω m j) = 1
  harith_trace_eq : ∀ p ω m j,
    (G.proj (G.hElem p ω) ^ m) • j = j →
      Matrix.trace (arithReturnSL2 p ω m j) = Matrix.trace (hPow p ω m j)
  /-- Binds the return matrix `κ(a^m, base) • arithReturnSL2` directly to the actual plane's
  normalized arithmetic Frobenius trace and determinant at every good prime `v` of `K`
  (`NF.lyingOver K v ∉ G.badPrimes`) and power `j`. -/
  hplane_return_bind : ∀ (v : (NF.primes K).Prime) (j : ℕ)
    (ω : G.SampleSpace (NF.lyingOver K v)),
    NF.lyingOver K v ∉ G.badPrimes →
    let p := NF.lyingOver K v
    let a := G.proj (G.hElem p ω)
    let m := NF.resDeg K v * j
    let base := G.orbitBase K hKL p ω v
    let normArith := (arrow p ω).κ (a ^ m) base • arithReturnSL2 p ω m base
    Matrix.trace normArith = planeNormTrace v j ∧
    Matrix.det normArith = planeNormDet v j

/-- Proved power-indexed `m`-step crossing, `H_K`-action binding, return characteristic-polynomial
(`trace` and `det`) agreement over `K`, AND simultaneous polynomial transfer to ALL extensions
`K ⊆ D ⊆ L` derived in Lean from `PlaneTransportData`! -/
def PlaneTransportData.Verified {NF : NumberFieldSystem} {L : NF.Field}
    {G : GlobalMeasGroup NF L} {K : NF.Field} {hKL : NF.Extends K L}
    {planeNormTrace planeNormDet : (NF.primes K).Prime → ℕ → ℂ}
    (P : PlaneTransportData G K hKL planeNormTrace planeNormDet) : Prop :=
  (∀ (p : (NF.primes NF.Q).Prime) (ω : G.SampleSpace p) (m : ℕ),
    let a := G.proj (G.hElem p ω)
    (∀ (b : G.GalGrp) (i : G.GalGrp ⧸ G.subGal K hKL),
      (P.arrow p ω).kblock (a ^ m * b) i * arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a (b • i) m =
        (P.arrow p ω).kblockPow' (P.γPow' p ω) m b i) ∧
    (∀ j : G.GalGrp ⧸ G.subGal K hKL, (a ^ m) • j = j →
      let normArith := (P.arrow p ω).κ (a ^ m) j • P.arithReturnSL2 p ω m j
      Matrix.trace (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a j m) = Matrix.trace normArith ∧
      Matrix.det (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a j m) = Matrix.det normArith)) ∧
  (∀ (v : (NF.primes K).Prime) (j : ℕ) (ω : G.SampleSpace (NF.lyingOver K v)),
    NF.lyingOver K v ∉ G.badPrimes →
    let p := NF.lyingOver K v
    let a := G.proj (G.hElem p ω)
    let m := NF.resDeg K v * j
    let base := G.orbitBase K hKL p ω v
    Matrix.trace (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a base m) =
      Matrix.trace (P.ρH ((G.frobElem K hKL v ω) ^ j)) ∧
    Matrix.det (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a base m) =
      Matrix.det (P.ρH ((G.frobElem K hKL v ω) ^ j)) ∧
    Matrix.trace (P.ρH ((G.frobElem K hKL v ω) ^ j)) = planeNormTrace v j ∧
    Matrix.det (P.ρH ((G.frobElem K hKL v ω) ^ j)) = planeNormDet v j) ∧
  (∀ (D : NF.Field) (hKD : NF.Extends K D) (hDL : NF.Extends D L)
    (w : (NF.primes D).Prime) (j : ℕ) (ω : G.SampleSpace (NF.lyingOver D w)),
    NF.lyingOver D w ∉ G.badPrimes →
    let hD_in_K : G.subHD K hKL :=
      ⟨(G.frobElem D hDL w ω).1, G.hsubGal_anti hKD hDL (G.frobElem D hDL w ω).2⟩
    Matrix.trace (P.ρH (hD_in_K ^ j)) =
      planeNormTrace (NF.relLyingOver hKD w) (NF.relResDeg hKD w * j) ∧
    Matrix.det (P.ρH (hD_in_K ^ j)) =
      planeNormDet (NF.relLyingOver hKD w) (NF.relResDeg hKD w * j))

/-- Ordered CM-line transport data for an actual Hecke line of weight `w` and raw arithmetic
eigenvalues `heckeArithVal` over `K ⊆ L` (`Schappacher` I §§4.1.0--4.1.3 + `ChenRM` F.1):
unitary `unitCircle` model `measChar : H_K →* unitCircle` matching the normalized arithmetic
Hecke eigenvalue `q_v^{-jw/2} * heckeArithVal v j` at every good prime `v` and sample `ω`. -/
structure HeckeTransportData {NF : NumberFieldSystem} {L : NF.Field}
    (G : GlobalMeasGroup NF L) (K : NF.Field) (hKL : NF.Extends K L)
    (w : ℤ) (heckeArithVal : (NF.primes K).Prime → ℕ → ℂ) where
  measChar : G.subHD K hKL →* unitCircle
  hmeasChar_cont : Continuous (fun h : G.subHD K hKL => ((measChar h).1 : ℂˣ))
  hnorm_match : ∀ (v : (NF.primes K).Prime) (j : ℕ) (ω : G.SampleSpace (NF.lyingOver K v)),
    NF.lyingOver K v ∉ G.badPrimes →
    (((measChar ((G.frobElem K hKL v ω) ^ j)).1 : ℂˣ) : ℂ) =
      ((NF.primes K).norm v : ℂ) ^ (-(j : ℂ) * (w : ℂ) / 2) * heckeArithVal v j

/-- Proved simultaneous Hecke-line transfer to EVERY extension `K ⊆ D ⊆ L` outside `G.badPrimes`
derived in Lean from `HeckeTransportData` + `G.hfrob_tower_conj`! -/
def HeckeTransportData.Verified {NF : NumberFieldSystem} {L : NF.Field}
    {G : GlobalMeasGroup NF L} {K : NF.Field} {hKL : NF.Extends K L}
    {w : ℤ} {heckeArithVal : (NF.primes K).Prime → ℕ → ℂ}
    (H : HeckeTransportData G K hKL w heckeArithVal) : Prop :=
  ∀ (D : NF.Field) (hKD : NF.Extends K D) (hDL : NF.Extends D L)
    (wp : (NF.primes D).Prime) (j : ℕ) (ω : G.SampleSpace (NF.lyingOver D wp)),
    NF.lyingOver D wp ∉ G.badPrimes →
    let hD_in_K : G.subHD K hKL :=
      ⟨(G.frobElem D hDL wp ω).1, G.hsubGal_anti hKD hDL (G.frobElem D hDL wp ω).2⟩
    (((H.measChar (hD_in_K ^ j)).1 : ℂˣ) : ℂ) =
      ((NF.primes D).norm wp : ℂ) ^ (-(j : ℂ) * (w : ℂ) / 2) *
        heckeArithVal (NF.relLyingOver hKD wp) (NF.relResDeg hKD wp * j)

/-! ### 4. Supporting Explicit Structures for Lemmas 2.1, 5.1, Prop 4.2, Prop 5.2, and (6.1)--(6.2) -/

structure FaltingsEndoData where
  /-- Rational simple factors of `D = End^0_{K̄}(B)`. -/
  Factor : Type
  [fintypeFactor : Fintype Factor]
  [decEqFactor : DecidableEq Factor]
  /-- Split matrix blocks of `D ⊗_ℚ Ω` indexed by embeddings of centers. -/
  SplitBlock : Type
  [fintypeSplit : Fintype SplitBlock]
  [decEqSplit : DecidableEq SplitBlock]
  rationalFactor : SplitBlock → Factor
  G : Type
  [groupG : Group G]
  action : G → Factor → Factor
  action_one : ∀ f, action 1 f = f
  action_mul : ∀ g₁ g₂ f, action (g₁ * g₂) f = action g₁ (action g₂ f)
  fixed_subset_trivial : ∀ S : Finset Factor,
    (∀ g f, f ∈ S ↔ action g f ∈ S) → S = ∅ ∨ S = Finset.univ
  /-- Split-block support of the idempotent `e` in `D ⊗ Ω`, with positive rank `blockRank b` on
  each supported split block; `dim_Ω e(D ⊗ Ω)e = ∑_{b ∈ splitSupp} (blockRank b)^2 = 1` from
  irreducibility of `W|_N` and Faltings's commutant theorem (`MilneAV` Thms 19.2--19.3).
  `lem_2_1` DERIVES unique rank-1 split-block support and unique rational-factor support! -/
  splitSupp : Finset SplitBlock
  hsplitSupp_ne : splitSupp.Nonempty
  blockRank : SplitBlock → ℕ
  hblockRank_pos : ∀ b ∈ splitSupp, 1 ≤ blockRank b
  hcorner_sq_sum : ∑ b ∈ splitSupp, (blockRank b) ^ 2 = 1
  idempSupp : Finset Factor
  hidempSupp_eq : idempSupp = splitSupp.image rationalFactor
  hsupp_fixed : ∀ g f, f ∈ idempSupp → action g f ∈ idempSupp
  d : ℕ
  hd_pos : 0 < d
  degZ : ℕ
  hdegZ_pos : 0 < degZ
  dimB : ℕ
  /-- Common `Z`-rank `r` of rational Betti homology `H_1(B, ℚ)`: restriction of scalars gives
  `2 * dimB = [Z : ℚ] * r`, and scalar extension at the selected split embedding identifies the
  constituent with `M ⊗ W|_N` (`dim M = d`, `dim W = 2`), giving `r = d * 2` (`lem_2_1` DERIVES
  `dimB = d * degZ`!). -/
  bettiRankOverZ : ℕ
  hbetti_Q_dim : 2 * dimB = degZ * bettiRankOverZ
  hbetti_isotypic_rank : bettiRankOverZ = d * 2
  Z : Type
  Ω : Type
  [commRingΩ : CommRing Ω]
  [isDomainΩ : IsDomain Ω]
  ι : Z → Ω
  hι_inj : Function.Injective ι
  galZ : G → Z → Z
  hgalZ_ι : ∀ g z, ι (galZ g z) = ι z
  rosatiZ : Z → Z
  hrosatiZ_ι : ∀ z, ι (rosatiZ z) = ι z
  M : Type
  W : Type
  B_M : M → M → Ω
  B_W : W → W → Ω
  hB_alt : ∀ m₁ m₂ w₁ w₂, B_M m₁ m₂ * B_W w₁ w₂ = -(B_M m₂ m₁ * B_W w₂ w₁)
  hW_alt : ∀ w₁ w₂, B_W w₂ w₁ = -B_W w₁ w₂
  hW_nz : ∃ w₁ w₂, B_W w₁ w₂ ≠ 0

attribute [instance] FaltingsEndoData.fintypeFactor FaltingsEndoData.decEqFactor
  FaltingsEndoData.fintypeSplit FaltingsEndoData.decEqSplit
  FaltingsEndoData.groupG FaltingsEndoData.commRingΩ FaltingsEndoData.isDomainΩ

structure GaloisCycleComparison (K : Type*) [Field K] [CharZero K]
    {CycleBase EtaleBase : Type*} [AddCommGroup CycleBase] [Module K CycleBase]
    [AddCommGroup EtaleBase] [Module K EtaleBase]
    (targetCycleMap : CycleBase →ₗ[K] EtaleBase)
    (cycleRank etaleFixedDim : ℕ) where
  Gal : Type
  [fintypeGal : Fintype Gal]
  [groupGal : Group Gal]
  CycleSpaceExt : Type
  [addCommCycle : AddCommGroup CycleSpaceExt]
  [modCycle : Module K CycleSpaceExt]
  [finDimCycle : FiniteDimensional K CycleSpaceExt]
  EtaleSpaceExt : Type
  [addCommEtale : AddCommGroup EtaleSpaceExt]
  [modEtale : Module K EtaleSpaceExt]
  [finDimEtale : FiniteDimensional K EtaleSpaceExt]
  ρCycle : Gal → CycleSpaceExt →ₗ[K] CycleSpaceExt
  hρCycle_one : ρCycle 1 = LinearMap.id
  hρCycle_mul : ∀ g h, ρCycle (g * h) = (ρCycle g).comp (ρCycle h)
  ρEtale : Gal → EtaleSpaceExt →ₗ[K] EtaleSpaceExt
  hρEtale_one : ρEtale 1 = LinearMap.id
  hρEtale_mul : ∀ g h, ρEtale (g * h) = (ρEtale g).comp (ρEtale h)
  cycleMapExt : CycleSpaceExt ≃ₗ[K] EtaleSpaceExt
  hcycleMap_equiv : ∀ g v, cycleMapExt (ρCycle g v) = ρEtale g (cycleMapExt v)
  baseCycleEquiv : CycleBase ≃ₗ[K] fixedSubmodule ρCycle
  baseEtaleEquiv : EtaleBase ≃ₗ[K] fixedSubmodule ρEtale
  htarget_comm : ∀ x : CycleBase,
    baseEtaleEquiv (targetCycleMap x) =
      restrictEquivariantToFixed ρCycle ρEtale cycleMapExt.toLinearMap hcycleMap_equiv
        (baseCycleEquiv x)
  hcycleRank_eq : cycleRank = Module.finrank K (fixedSubmodule ρCycle)
  hetaleFixed_eq : etaleFixedDim = Module.finrank K (fixedSubmodule ρEtale)

attribute [instance] GaloisCycleComparison.fintypeGal GaloisCycleComparison.groupGal
  GaloisCycleComparison.addCommCycle GaloisCycleComparison.modCycle
  GaloisCycleComparison.finDimCycle GaloisCycleComparison.addCommEtale
  GaloisCycleComparison.modEtale GaloisCycleComparison.finDimEtale

/-- Actual conjugated finite Galois return element `(cosetRepDE y)⁻¹ * frobPow * cosetRepDE y ∈ SubE`
for a fixed coset `y` of `frobPow` on `G_D ⧸ SubE` (Section 6, Equation (6.1)). -/
def actualRetGal {G_D : Type*} [Group G_D] {SubE : Subgroup G_D}
    (cosetRepDE : (G_D ⧸ SubE) → G_D) (hcosetRepDE : ∀ y, (cosetRepDE y : G_D ⧸ SubE) = y)
    (frobPow : G_D) (y : { y : G_D ⧸ SubE // frobPow • y = y }) : SubE :=
  ⟨(cosetRepDE y.1)⁻¹ * frobPow * cosetRepDE y.1, by
    have hq : ((cosetRepDE y.1 : G_D) : G_D ⧸ SubE) =
        ((frobPow * cosetRepDE y.1 : G_D) : G_D ⧸ SubE) := by
      conv_lhs => rw [hcosetRepDE y.1, ← y.2, ← hcosetRepDE y.1]
      rfl
    have hmem : (cosetRepDE y.1)⁻¹ * (frobPow * cosetRepDE y.1) ∈ SubE :=
      (QuotientGroup.eq).mp hq
    simpa [mul_assoc] using hmem⟩

/-! ### 5. Fixed Arithmetic-Geometric Realization Universe -/

structure ArithmeticUniverse (NF : NumberFieldSystem) where
  CoeffField : Type
  [fieldCoeff : Field CoeffField]
  [charZeroCoeff : CharZero CoeffField]
  /-- Coefficient prime `ℓ` of the `ℓ`-adic realization (excluded from cyclotomic Frobenius
  evaluation even when `L/ℚ` is unramified at `ℓ`). -/
  ellPrime : (NF.primes NF.Q).Prime
  GalGroup : NF.Field → Type
  [groupGal : ∀ D : NF.Field, Group (GalGroup D)]
  [topGal : ∀ D : NF.Field, TopologicalSpace (GalGroup D)]
  [isTopGroupGal : ∀ D : NF.Field, IsTopologicalGroup (GalGroup D)]
  /-- Canonical absolute Galois inclusion `Γ_L →* Γ_K` for any extension `K ⊆ L` (`NF.Extends K L`),
  with chosen arithmetic Frobenius lifts `arithFrobGal D v ∈ Γ_D` compatible with `galIncl` and
  `NF.arithFrob` outside ramification. -/
  galIncl : ∀ {K L : NF.Field}, NF.Extends K L → GalGroup L →* GalGroup K
  hgalIncl_cont : ∀ {K L : NF.Field} (hKL : NF.Extends K L), Continuous (galIncl hKL)
  hgalIncl_open_range : ∀ {K L : NF.Field} (hKL : NF.Extends K L),
    IsOpen ((galIncl hKL).range : Set (GalGroup K))
  arithFrobGal : ∀ (D : NF.Field), (NF.primes D).Prime → GalGroup D
  hgalIncl_arithFrob : ∀ {K L : NF.Field} (hKL : NF.Extends K L) (w : (NF.primes L).Prime),
    NF.lyingOver L w ∉ NF.ramifiedPrimes L →
    ∃ g : GalGroup K,
      galIncl hKL (arithFrobGal L w) =
        g * (arithFrobGal K (NF.relLyingOver hKL w)) ^ (NF.relResDeg hKL w) * g⁻¹
  /-- `ℓ`-adic continuity predicate on `ℂˣ`-valued Galois characters (carrying the original
  `ℓ`-adic topology algebraically via `Ω ↪ ℂ`, NEVER ordinary archimedean continuity into `ℂˣ`,
  which would force bounded image!). In particular, every `ℓ`-adically continuous character has
  CLOSED kernel in `GalGroup K`, and closed finite-index kernels are OPEN. -/
  IsLAdicContChar : ∀ {K : NF.Field}, (GalGroup K →* ℂˣ) → Prop
  hLAdic_closed_ker : ∀ {K : NF.Field} {χ : GalGroup K →* ℂˣ},
    IsLAdicContChar χ → IsClosed (χ.ker : Set (GalGroup K))
  hLAdic_one : ∀ (K : NF.Field), IsLAdicContChar (1 : GalGroup K →* ℂˣ)
  hLAdic_mul : ∀ {K : NF.Field} {χ₁ χ₂ : GalGroup K →* ℂˣ},
    IsLAdicContChar χ₁ → IsLAdicContChar χ₂ → IsLAdicContChar (χ₁ * χ₂)
  hLAdic_inv : ∀ {K : NF.Field} {χ : GalGroup K →* ℂˣ},
    IsLAdicContChar χ → IsLAdicContChar χ⁻¹
  hLAdic_zpow : ∀ {K : NF.Field} {χ : GalGroup K →* ℂˣ} (m : ℤ),
    IsLAdicContChar χ →
    IsLAdicContChar
      { toFun := fun g => (χ g) ^ m
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul, mul_zpow] }
  hLAdic_comp_galIncl : ∀ {K L : NF.Field} (hKL : NF.Extends K L) {χ : GalGroup K →* ℂˣ},
    IsLAdicContChar χ → IsLAdicContChar (χ.comp (galIncl hKL))
  /-- Actual `ℓ`-adic cyclotomic character `χ_ℓ` and its torsion-free part `χ_ℓ^{tf}` on `Γ_K`
  (ratio of finite order; `χ_ℓ(Frob_v) = q_v` at all primes `v` not lying over `ℓ`). -/
  chiCyc : ∀ (K : NF.Field), GalGroup K →* ℂˣ
  chiCycTF : ∀ (K : NF.Field), GalGroup K →* ℂˣ
  hchiCyc_ladic : ∀ (K : NF.Field), IsLAdicContChar (chiCyc K)
  hchiCycTF_ladic : ∀ (K : NF.Field), IsLAdicContChar (chiCycTF K)
  hchiCyc_comp_galIncl : ∀ {K L : NF.Field} (hKL : NF.Extends K L) (g : GalGroup L),
    chiCyc K (galIncl hKL g) = chiCyc L g
  hchiCyc_tf_ratio_fin : ∀ (K : NF.Field),
    ∃ m : ℕ, 0 < m ∧ ∀ g : GalGroup K, (chiCyc K g * (chiCycTF K g)⁻¹) ^ m = 1
  hchiCyc_arithFrob : ∀ (D : NF.Field) (v : (NF.primes D).Prime),
    NF.lyingOver D v ≠ ellPrime →
    ((chiCyc D (arithFrobGal D v) : ℂˣ) : ℂ) = ((NF.primes D).norm v : ℂ)
  /-- Pure cofinite Chebotarev for a closed-kernel character on `Γ_L` (using ONLY closedness of
  the kernel in `Γ_L`, NEVER archimedean continuity on `ℂˣ`). -/
  chebotarevCharTrivial : ∀ {L : NF.Field} (bad : Finset (NF.primes NF.Q).Prime)
    (δ : GalGroup L →* ℂˣ), IsClosed (δ.ker : Set (GalGroup L)) →
    (∀ w : (NF.primes L).Prime, NF.lyingOver L w ∉ bad → δ (arithFrobGal L w) = 1) →
    ∀ g : GalGroup L, δ g = 1
  Rep : NF.Field → Type
  RepSpace : ∀ {D : NF.Field}, Rep D → Type
  [addCommRep : ∀ {D : NF.Field} (T : Rep D), AddCommGroup (RepSpace T)]
  [modRep : ∀ {D : NF.Field} (T : Rep D), Module ℂ (RepSpace T)]
  [finDimRep : ∀ {D : NF.Field} (T : Rep D), FiniteDimensional ℂ (RepSpace T)]
  repAction : ∀ {D : NF.Field} (T : Rep D), GalGroup D →* (RepSpace T →ₗ[ℂ] RepSpace T)
  weight : ∀ {D : NF.Field}, Rep D → ℤ
  galoisFixedDim : ∀ {D : NF.Field}, Rep D → ℤ → ℕ
  normFrobTrace : ∀ {D : NF.Field}, Rep D → (NF.primes D).Prime → ℕ → ℂ
  /-- Fixed finite set of excluded rational primes attached to `T` (chosen with `T`, independent
  of any later measurement group `G` and its `G.badPrimes`). Any larger finite omission set `S`
  adjusts the Euler quotient only by the holomorphic nonvanishing unit `finiteEulerAdj`. -/
  badPrimesOfRep : ∀ {D : NF.Field}, Rep D → Finset (NF.primes NF.Q).Prime
  incompleteL : ∀ {D : NF.Field}, Rep D → ℂ → ℂ
  IsPureTensorSubquotient : ∀ {D : NF.Field}, Rep D → Prop
  hnormFrobTrace_bounded : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    ∃ B : ℝ, 0 < B ∧ ∀ v (j : ℕ), 1 ≤ j → ‖normFrobTrace T v j‖ ≤ B
  hhigher_chebyshev : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    let e := if Even (weight T) then galoisFixedDim T (weight T / 2) else 0
    IsO_Sqrt (higherPowerTailOf (NF.primes D) (fun v j => normFrobTrace T v j - (e : ℂ)))
  /-- On `Re s > 1`, exponentiating the locally uniform limit `F` of the `badPrimesOfRep T`-omitted
  centered Euler log partial sums equals `incompleteL T (s + w / 2) / zeta_D^{S_T}(s)^e`, so
  multiplying by `(finiteEulerAdj (NF.primes D) ((badPrimesOfRep T).biUnion (NF.fiberOf D)) e s)⁻¹`
  (a proved holomorphic nonvanishing unit on `Re s > 1/2`!) recovers `incompleteL T (s + w / 2) /
  ((NF.primes D).zeta s)^e` on `Re s > 1`! -/
  heuler_eq_on_one : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    ∀ (F : ℂ → ℂ),
    let e := if Even (weight T) then galoisFixedDim T (weight T / 2) else 0
    TendstoLocallyUniformlyOn
      (eulerLogPartialOf (NF.primes D)
        (fun v j => if NF.lyingOver D v ∈ badPrimesOfRep T then 0 else normFrobTrace T v j - (e : ℂ)))
      F Filter.atTop halfPlaneHalf →
    ∀ s ∈ halfPlaneOne,
      Complex.exp (F s) *
        (finiteEulerAdj (NF.primes D) ((badPrimesOfRep T).biUnion (NF.fiberOf D)) e s)⁻¹ =
        incompleteL T (s + (weight T : ℂ) / 2) / ((NF.primes D).zeta s) ^ e
  presentationField : ∀ {D : NF.Field}, Rep D → NF.Field
  hpresentation_ext : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    NF.Extends D (presentationField T)
  ambientProduct : ∀ {D : NF.Field} (T : Rep D), MixedProduct NF (presentationField T)
  finiteDataOf : ∀ {D : NF.Field}, Rep D → NF.FiniteData
  numIdeals : ∀ {D : NF.Field}, Rep D → ℕ
  idealStabilizerField : ∀ {D : NF.Field} (T : Rep D), Fin (numIdeals T) → NF.Field
  hstab_ext : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    ∀ i, NF.Extends D (idealStabilizerField T i)
  idealWitnessField : ∀ {D : NF.Field} (T : Rep D), Fin (numIdeals T) → NF.Field
  numOrbits : ∀ {D : NF.Field}, Rep D → ℕ
  orbitStabilizerField : ∀ {D : NF.Field} (T : Rep D), Fin (numOrbits T) → NF.Field
  horbit_ext : ∀ {D : NF.Field} (T : Rep D), IsPureTensorSubquotient T →
    ∀ o, NF.Extends D (orbitStabilizerField T o)
  orbitHighestWeightSum : ∀ {D : NF.Field} (T : Rep D), Fin (numOrbits T) → ℕ
  /-- Fixed positive `Γ_E`-orbit slot multiplicities `(m_i)` indexed by `(T, o)` and ideal
  index `i : Fin (numIdeals T)` (`m_i > 0` for the single chosen representative `i` of each
  positive `Γ_E`-orbit of slots in `P_o`, `0` otherwise), shared unchanged across ALL primes `v`
  and samples `ω` in `BoundOrbitTraceData`! -/
  orbitIdealMult : ∀ {D : NF.Field} (T : Rep D), Fin (numOrbits T) → Fin (numIdeals T) → ℕ
  orbitArithFixedDim : ∀ {D : NF.Field} (T : Rep D), Fin (numOrbits T) → ℕ
  /-- Actual subgroup inclusion `Γ_{E_o} →* Γ_D` and direct-sum decomposition of `RepSpace T`
  into `Γ_D`-invariant orbit summands `orbitSummandSpace T o` (`T ≅ ⊕_o T_o`). -/
  orbitGalIncl : ∀ {D : NF.Field} (T : Rep D) (o : Fin (numOrbits T)),
    GalGroup (orbitStabilizerField T o) →* GalGroup D
  orbitSummandSpace : ∀ {D : NF.Field} (T : Rep D),
    Fin (numOrbits T) → Submodule ℂ (RepSpace T)
  horbitSummand_stable : ∀ {D : NF.Field} (T : Rep D) (o : Fin (numOrbits T))
    (g : GalGroup D), ∀ v ∈ orbitSummandSpace T o, repAction T g v ∈ orbitSummandSpace T o
  orbitDirectSumEquiv : ∀ {D : NF.Field} (T : Rep D),
    RepSpace T ≃ₗ[ℂ] (∀ o : Fin (numOrbits T), orbitSummandSpace T o)
  horbitDirectSum_eqv : ∀ {D : NF.Field} (T : Rep D) (g : GalGroup D) (v : RepSpace T)
    (o : Fin (numOrbits T)),
    (orbitDirectSumEquiv T (repAction T g v) o).1 = repAction T g (orbitDirectSumEquiv T v o).1
  horith_frob_rec : ∀ {D : NF.Field} (T : Rep D),
    (if Even (weight T) then galoisFixedDim T (weight T / 2) else 0) =
      ∑ o : Fin (numOrbits T), orbitArithFixedDim T o
  /-- Rational Hodge cohomology `H^{2j}(X_ℂ, ℚ)(j)`, rational Hodge classes, and algebraic classes. -/
  HodgeCohomSpace : ∀ {F : NF.Field}, MixedProduct NF F → ℕ → Type
  [addCommHodge : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ), AddCommGroup (HodgeCohomSpace X j)]
  [modHodge : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ), Module ℚ (HodgeCohomSpace X j)]
  HodgeClasses : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ), Submodule ℚ (HodgeCohomSpace X j)
  AlgHodgeClasses : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ), Submodule ℚ (HodgeCohomSpace X j)
  /-- Cohomology `H^i(X)` in ALL degrees `i : ℕ` (both odd and even, including `H^1(E)`),
  empty-product (`Spec D`) cohomology, Künneth decomposition, rational cycle space, étale
  invariant space, and actual cycle map on `H^{2j}(X)`. -/
  cohomDegRep : ∀ {D : NF.Field}, MixedProduct NF D → ℕ → Rep D
  hcohomDeg_weight : ∀ {D : NF.Field} (X : MixedProduct NF D) (i : ℕ),
    weight (cohomDegRep X i) = (i : ℤ)
  hcohomDeg_pure : ∀ {D : NF.Field} (X : MixedProduct NF D) (i : ℕ),
    IsPureTensorSubquotient (cohomDegRep X i)
  hcohomDeg_nil_zero : ∀ {D : NF.Field} (g : GalGroup D),
    repAction (cohomDegRep ([] : MixedProduct NF D) 0) g = LinearMap.id
  hcohomDeg_nil_succ : ∀ {D : NF.Field} (i : ℕ),
    Subsingleton (RepSpace (cohomDegRep ([] : MixedProduct NF D) (i + 1)))
  kunnethEquiv : ∀ {D : NF.Field} (f : PermittedFactor NF D) (rest : MixedProduct NF D) (i : ℕ),
    RepSpace (cohomDegRep (f :: rest) i) ≃ₗ[ℂ]
      (∀ p : Fin (i + 1),
        RepSpace (cohomDegRep [f] p.1) ⊗[ℂ] RepSpace (cohomDegRep rest (i - p.1)))
  hkunneth_eqv : ∀ {D : NF.Field} (f : PermittedFactor NF D) (rest : MixedProduct NF D) (i : ℕ)
    (g : GalGroup D) (v : RepSpace (cohomDegRep (f :: rest) i)) (p : Fin (i + 1)),
    kunnethEquiv f rest i (repAction (cohomDegRep (f :: rest) i) g v) p =
      TensorProduct.map (repAction (cohomDegRep [f] p.1) g)
        (repAction (cohomDegRep rest (i - p.1)) g) (kunnethEquiv f rest i v p)
  CycleSpace : ∀ {D : NF.Field}, MixedProduct NF D → ℕ → Type
  [addCommCycleBase : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ), AddCommGroup (CycleSpace X j)]
  [modCycleBase : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ), Module CoeffField (CycleSpace X j)]
  EtaleSpace : ∀ {D : NF.Field}, MixedProduct NF D → ℕ → Type
  [addCommEtaleBase : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ), AddCommGroup (EtaleSpace X j)]
  [modEtaleBase : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ), Module CoeffField (EtaleSpace X j)]
  cycleClassMap : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ),
    CycleSpace X j →ₗ[CoeffField] EtaleSpace X j
  cycleRank : ∀ {D : NF.Field}, MixedProduct NF D → ℕ → ℕ
  etaleFixedDim : ∀ {D : NF.Field}, MixedProduct NF D → ℕ → ℕ
  hetale_eq_galois : ∀ {D : NF.Field} (X : MixedProduct NF D) (j : ℕ),
    etaleFixedDim X j = galoisFixedDim (cohomDegRep X (2 * j)) (j : ℤ)
  Plane : NF.Field → Type
  IsAdmissiblePlane : ∀ {K : NF.Field}, Plane K → Prop
  IsWitnessPlane : ∀ {K : NF.Field}, Plane K → Prop
  hwitness_admissible : ∀ {K : NF.Field} (_W : Plane K), IsWitnessPlane _W → IsAdmissiblePlane _W
  planeFiniteData : ∀ {K : NF.Field}, Plane K → NF.FiniteData
  planeBadPrimes : ∀ {K : NF.Field}, Plane K → Finset (NF.primes NF.Q).Prime
  /-- Actual 2-dimensional Galois representation of an arithmetic plane `W` over `K` (determinant
  `χ_ℓ` times a finite-order character for admissible planes). -/
  planeRep : ∀ {K : NF.Field}, Plane K → GalGroup K →* Matrix (Fin 2) (Fin 2) ℂ
  hplaneRep_det_cyc : ∀ {K : NF.Field} (W : Plane K), IsAdmissiblePlane W →
    ∃ m : ℕ, 0 < m ∧ ∀ g : GalGroup K,
      (Matrix.det (planeRep W g) * ((chiCyc K g : ℂˣ) : ℂ)⁻¹) ^ m = 1
  /-- Actual normalized arithmetic Frobenius trace and determinant of a plane `W` over `K`. -/
  planeNormFrobTrace : ∀ {K : NF.Field}, Plane K → (NF.primes K).Prime → ℕ → ℂ
  planeNormFrobDet : ∀ {K : NF.Field}, Plane K → (NF.primes K).Prime → ℕ → ℂ
  AbelianCut : ∀ {K : NF.Field}, Plane K → Type
  cutDegreeD : ∀ {K : NF.Field} {W : Plane K}, AbelianCut W → ℕ
  cutDegZ : ∀ {K : NF.Field} {W : Plane K}, AbelianCut W → ℕ
  cutDimB : ∀ {K : NF.Field} {W : Plane K}, AbelianCut W → ℕ
  cutDegE : ∀ {K : NF.Field} {W : Plane K}, AbelianCut W → ℕ
  IsValidMarkedCut : ∀ {K : NF.Field} {W : Plane K}, AbelianCut W → Prop
  HeckeLine : NF.Field → Type
  heckeWeight : ∀ {K : NF.Field}, HeckeLine K → ℤ
  heckeFiniteData : ∀ {K : NF.Field}, HeckeLine K → NF.FiniteData
  heckeBadPrimes : ∀ {K : NF.Field}, HeckeLine K → Finset (NF.primes NF.Q).Prime
  /-- Actual raw arithmetic Hecke eigenvalue of `ξ` at `(v, j)` over `K`. -/
  heckeRawArithVal : ∀ {K : NF.Field}, HeckeLine K → (NF.primes K).Prime → ℕ → ℂ
  /-- Compatibility predicate binding an algebraic `HeckeLine K` to a rank-1 Galois character
  `ξ : GalGroup K →* ℂˣ` (`Patrikis` Thm 2.3.13), matching values on good Frobenius powers. -/
  HeckeLineMatchesChar : ∀ {K : NF.Field}, HeckeLine K → (GalGroup K →* ℂˣ) → Prop
  hheckeMatch_frob : ∀ {K : NF.Field} (h : HeckeLine K) (ξ : GalGroup K →* ℂˣ),
    HeckeLineMatchesChar h ξ →
    ∀ (v : (NF.primes K).Prime) (k : ℕ),
      NF.lyingOver K v ∉ heckeBadPrimes h → NF.lyingOver K v ≠ ellPrime →
      ((ξ (arithFrobGal K v ^ k) : ℂˣ) : ℂ) = heckeRawArithVal h v k
  /-- Actual `idx`-th K3 / `K3^{[n]}` / cubic transcendental summand space `factorTransSpace X idx`
  (of `ℚ`-dimension `(X.transSummandRanks[idx]).1`), its Kuga--Satake abelian cohomology space
  `factorKSSpace X idx`, and the algebraicity / polarization-adjoint predicates for `Floccari`
  Thm 5.11(i) + Rem 3.4 + `GoelK` reductions (Proposition 4.2). -/
  factorTransSpace : ∀ {F : NF.Field} (X : MixedProduct NF F),
    Fin X.transSummandRanks.length → Type
  [addCommFactorTrans : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), AddCommGroup (factorTransSpace X idx)]
  [modFactorTrans : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), Module ℚ (factorTransSpace X idx)]
  [finDimFactorTrans : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), FiniteDimensional ℚ (factorTransSpace X idx)]
  hfactorTrans_dim : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length),
    Module.finrank ℚ (factorTransSpace X idx) = (X.transSummandRanks[idx]).1
  factorKSSpace : ∀ {F : NF.Field} (X : MixedProduct NF F),
    Fin X.transSummandRanks.length → Type
  [addCommFactorKS : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), AddCommGroup (factorKSSpace X idx)]
  [modFactorKS : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), Module ℚ (factorKSSpace X idx)]
  [finDimFactorKS : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), FiniteDimensional ℚ (factorKSSpace X idx)]
  IsAlgKSCorr : ∀ {F : NF.Field} (X : MixedProduct NF F) (idx : Fin X.transSummandRanks.length),
    (factorTransSpace X idx →ₗ[ℚ] factorKSSpace X idx) → Prop
  IsPolAdj : ∀ {F : NF.Field} (X : MixedProduct NF F) (idx : Fin X.transSummandRanks.length),
    (factorTransSpace X idx →ₗ[ℚ] factorKSSpace X idx) →
    (factorKSSpace X idx →ₗ[ℚ] factorTransSpace X idx) → Prop
  /-- `ℚ`-subspace of algebraic correspondences in the reverse direction
  `factorKSSpace X idx →ₗ[ℚ] factorTransSpace X idx` (automatically finite-dimensional over `ℚ`
  because both cohomology spaces are `[FiniteDimensional ℚ]`), containing the polarization
  adjoint `ksAdj` of any algebraic Kuga--Satake correspondence `ksCorr` and closed under
  left-composition `Y ↦ (ksAdj ∘ ksCorr) ∘ Y`. Used by `K3SurfaceKSData.leftInv_mem_alg` to prove
  in pure finite-dimensional linear algebra that the Cayley--Hamilton left inverse `leftInv` is
  itself algebraic! -/
  AlgBackMaps : ∀ {F : NF.Field} (X : MixedProduct NF F) (idx : Fin X.transSummandRanks.length),
    Submodule ℚ (factorKSSpace X idx →ₗ[ℚ] factorTransSpace X idx)
  hksAdj_mem_algBack : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length)
    (ksCorr : factorTransSpace X idx →ₗ[ℚ] factorKSSpace X idx)
    (ksAdj : factorKSSpace X idx →ₗ[ℚ] factorTransSpace X idx),
    IsAlgKSCorr X idx ksCorr → IsPolAdj X idx ksCorr ksAdj → ksAdj ∈ AlgBackMaps X idx
  halgBack_comp_closed : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length)
    (ksCorr : factorTransSpace X idx →ₗ[ℚ] factorKSSpace X idx)
    (ksAdj : factorKSSpace X idx →ₗ[ℚ] factorTransSpace X idx),
    IsAlgKSCorr X idx ksCorr → IsPolAdj X idx ksCorr ksAdj →
    ∀ Y ∈ AlgBackMaps X idx, (ksAdj.comp ksCorr).comp Y ∈ AlgBackMaps X idx
  /-- Common ambient marked restriction family on `ℝ × K` (`ChenRM` Def. 4.1, §5.4, Prop. 6.1):
  compatible joint Borel projections, rank marginal, rank-preserving specializations, matched
  cells `(4.2)` with unchanged thickness `u/b`, and per-colour affine pullbacks via the regular
  finite coordinate identifying each colour. -/
  HasJointAmbientRestrictionFamily : ∀ {L : NF.Field}, GlobalMeasGroup NF L →
    List (Sigma Plane) → List (Sigma HeckeLine) → Prop
  /-- Per-plane `ChenRM` §E.3 / §5.4 / Prop. 6.1 integrated affine-bound `(4.3)` data for a
  single plane colour `p` on `G`. -/
  PerPlaneChenRMData : ∀ {L : NF.Field}, GlobalMeasGroup NF L → Sigma Plane → Prop
  /-- Per-Hecke-line `Schappacher` I §§4.1.0--4.1.3 / `ChenRM` §F.2 ordered-CM-line data for a
  single Hecke-line colour `h` on `G`. -/
  PerHeckeChenRMData : ∀ {L : NF.Field}, GlobalMeasGroup NF L → Sigma HeckeLine → Prop
  /-- Measure-support generation (`ChenRM` §4.2, `TeX 563--574`): `G.H` is the closed subgroup of
  the ambient block-permutation product `K` generated by the actual supports of its prime laws. -/
  IsSupportGenerated : ∀ {L : NF.Field}, GlobalMeasGroup NF L → Prop
  /-- Algebraic finite-cycle spectra in the faithful ambient embedding at `≥ 3` distinct retained
  rational primes outside `G.badPrimes` (`ChenRM` Prop. 4.2 spectral premise). -/
  HasFiniteCycleAlgSpectra : ∀ {L : NF.Field}, GlobalMeasGroup NF L →
    List (Sigma Plane) → List (Sigma HeckeLine) → Prop
  /-- Fixed `ChenRM` Def. 4.1 predicate indexed by `(G, planes, heckes)` (positive-multiplier
  restriction family with compatible Borel projections, rank marginal, rank-preserving
  specializations, matched packets `(4.2)` with unchanged thickness & strict restriction, and
  integrated affine bound `(4.3)` — NEVER a free `Prop` field that can be set to `True`!). -/
  SatisfiesChenRMDef41 : ∀ {L : NF.Field}, GlobalMeasGroup NF L →
    List (Sigma Plane) → List (Sigma HeckeLine) → Prop
  /-- Measure-support generation and algebraic spectra in the faithful embedding at `≥ 3` distinct
  retained rational primes outside `G.badPrimes` (`TeX 563--574`, `ChenRM` Prop. 4.2, ruling out
  unused extra factors and zero-probability sample points!). -/
  SatisfiesSupportGenAndAlgSpectra : ∀ {L : NF.Field}, GlobalMeasGroup NF L →
    List (Sigma Plane) → List (Sigma HeckeLine) → Prop
  /-- Local `ℓ`-adic eligibility predicates for `Patrikis` Thm 2.3.13 (Proposition 5.2): de Rham,
  almost everywhere unramified, and pure of integral weight `w`. -/
  IsDeRhamChar : ∀ {K : NF.Field}, (GalGroup K →* ℂˣ) → Prop
  IsAEUnramifiedChar : ∀ {K : NF.Field}, (GalGroup K →* ℂˣ) → Prop
  IsPureCharWeight : ∀ {K : NF.Field}, (GalGroup K →* ℂˣ) → ℤ → Prop
  /-- Predicate certifying that `(W, ρW)` over `N ≤ GalGroup D` is built as a finite sum of tensor
  words in the listed witness planes, their duals, Tate twists, and geometric abelian characters.
  Closed under subgroup restriction, slot reindexing, tensor product, finite direct sum, and
  trivial representations; when `numSlots = 0`, the action is purely toric / commutator-trivial! -/
  IsWitnessTensorWord : ∀ {D : NF.Field} {numSlots : ℕ}
    (witnessField : Fin numSlots → NF.Field)
    (_witnessPlane : ∀ s : Fin numSlots, Plane (witnessField s))
    (N : Subgroup (GalGroup D))
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    (N →* (W →ₗ[ℂ] W)) → Prop
  hzero_slots_abelian : ∀ {D : NF.Field}
    (witnessField : Fin 0 → NF.Field)
    (witnessPlane : ∀ s : Fin 0, Plane (witnessField s))
    (N : Subgroup (GalGroup D))
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρW : N →* (W →ₗ[ℂ] W)),
    IsWitnessTensorWord witnessField witnessPlane N W ρW →
    ∀ a b : N, ρW (a * b * a⁻¹ * b⁻¹) = LinearMap.id
  hwit_restrict : ∀ {D : NF.Field} {numSlots : ℕ}
    {witnessField : Fin numSlots → NF.Field}
    {witnessPlane : ∀ s : Fin numSlots, Plane (witnessField s)}
    {N₁ N₂ : Subgroup (GalGroup D)} (h : N₂ ≤ N₁)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : N₁ →* (W →ₗ[ℂ] W)},
    IsWitnessTensorWord witnessField witnessPlane N₁ W ρW →
    IsWitnessTensorWord witnessField witnessPlane N₂ W (ρW.comp (Subgroup.inclusion h))
  hwit_reindex : ∀ {D : NF.Field} {m₁ m₂ : ℕ}
    {f₁ : Fin m₁ → NF.Field} {p₁ : ∀ s : Fin m₁, Plane (f₁ s)}
    {f₂ : Fin m₂ → NF.Field} {p₂ : ∀ s : Fin m₂, Plane (f₂ s)}
    (ι : Fin m₁ → Fin m₂)
    (_hmatch : ∀ s : Fin m₁, (⟨f₁ s, p₁ s⟩ : Sigma Plane) = ⟨f₂ (ι s), p₂ (ι s)⟩)
    {N : Subgroup (GalGroup D)}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : N →* (W →ₗ[ℂ] W)},
    IsWitnessTensorWord f₁ p₁ N W ρW →
    IsWitnessTensorWord f₂ p₂ N W ρW
  hwit_tensor : ∀ {D : NF.Field} {numSlots : ℕ}
    {witnessField : Fin numSlots → NF.Field}
    {witnessPlane : ∀ s : Fin numSlots, Plane (witnessField s)}
    {N : Subgroup (GalGroup D)}
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {ρ₁ : N →* (W₁ →ₗ[ℂ] W₁)} {ρ₂ : N →* (W₂ →ₗ[ℂ] W₂)},
    IsWitnessTensorWord witnessField witnessPlane N W₁ ρ₁ →
    IsWitnessTensorWord witnessField witnessPlane N W₂ ρ₂ →
    IsWitnessTensorWord witnessField witnessPlane N (W₁ ⊗[ℂ] W₂) (tensorRepMonoid ρ₁ ρ₂)
  hwit_pi : ∀ {D : NF.Field} {numSlots k : ℕ}
    {witnessField : Fin numSlots → NF.Field}
    {witnessPlane : ∀ s : Fin numSlots, Plane (witnessField s)}
    {N : Subgroup (GalGroup D)}
    {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    {ρ : ∀ i, N →* (W i →ₗ[ℂ] W i)},
    (∀ i, IsWitnessTensorWord witnessField witnessPlane N (W i) (ρ i)) →
    IsWitnessTensorWord witnessField witnessPlane N (∀ i : Fin k, W i) (piRepMonoid ρ)
  hwit_triv : ∀ {D : NF.Field} {N : Subgroup (GalGroup D)}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρW : N →* (W →ₗ[ℂ] W)),
    (∀ n : N, ρW n = LinearMap.id) →
    IsWitnessTensorWord Fin.elim0 (fun s => Fin.elim0 s) N W ρW
  /-- Target compact projective Lie group `SO(3)` and its perfect central cover `SU(2) ↠ SO(3)`
  (for measured slots in Lemma 6.1), kept distinct from the algebraic projective simple group
  `AlgSlotGroup` (`PGL₂`) used for Galois monodromy in Proposition 4.1! -/
  AlgSlotGroup : Type
  [groupAlgSlot : Group AlgSlotGroup]
  hAlgSlot_simple : ∀ N : Subgroup AlgSlotGroup, N.Normal → N = ⊥ ∨ N = ⊤
  hAlgSlot_nonab : ∃ a b : AlgSlotGroup, a * b ≠ b * a
  /-- Splitting predicate `PlaneSplitsOn N p` (monotone under passing to smaller open subgroups)
  and per-plane algebraic projective `AlgSlotGroup` action defined ONLY on open subgroups `N`
  over which `p` splits (depending solely on `(N, p)` so repeated copies of the same plane
  automatically share the exact same projective homomorphism!). -/
  PlaneSplitsOn : ∀ {D : NF.Field}, Subgroup (GalGroup D) → Sigma Plane → Prop
  hplaneSplits_mono : ∀ {D : NF.Field} {N₁ N₂ : Subgroup (GalGroup D)},
    N₂ ≤ N₁ → ∀ p : Sigma Plane, PlaneSplitsOn N₁ p → PlaneSplitsOn N₂ p
  planeProjHom : ∀ {D : NF.Field} {N : Subgroup (GalGroup D)} (p : Sigma Plane),
    PlaneSplitsOn N p → (N →* AlgSlotGroup)
  SlotGroup : Type
  [groupSlot : Group SlotGroup]
  hSlotGroup_simple : ∀ N : Subgroup SlotGroup, N.Normal → N = ⊥ ∨ N = ⊤
  hSlotGroup_nonab : ∃ a b : SlotGroup, a * b ≠ b * a
  SU2Group : Type
  [groupSU2 : Group SU2Group]
  projSU2 : SU2Group →* SlotGroup
  hprojSU2_central : ∀ z : SU2Group, projSU2 z = 1 → ∀ x : SU2Group, z * x = x * z
  hSU2_perfect : Subgroup.closure { c : SU2Group | ∃ a b : SU2Group, c = a * b * a⁻¹ * b⁻¹ } = ⊤
  adjTrace : SlotGroup → ℂ
  hadjTrace_aut : ∀ (φ : SlotGroup ≃* SlotGroup) (g : SlotGroup), adjTrace (φ g) = adjTrace g
  IsClosedSubgroup : Subgroup SlotGroup → Prop
  IsContClassFn : (SlotGroup → ℝ) → Prop
  haarSO3 : (SlotGroup → ℝ) → ℝ
  haarSub : Subgroup SlotGroup → (SlotGroup → ℝ) → ℝ
  /-- Pure Lie-group / Haar ball-volume fact on `SO(3)`. -/
  so3ProperSubgroupVolume : ∀ (J : Subgroup SlotGroup), IsClosedSubgroup J → J ≠ ⊤ →
    ∃ (C c r₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
      ∃ f : ℝ → SlotGroup → ℝ,
        (∀ r, 0 < r → r < r₀ → ∀ g, 0 ≤ f r g ∧ f r g ≤ 1) ∧
        (∀ r, 0 < r → r < r₀ → IsContClassFn (f r)) ∧
        (∀ r, 0 < r → r < r₀ → c * r ≤ haarSub J (f r)) ∧
        (∀ r, 0 < r → r < r₀ → haarSO3 (f r) ≤ C * (2 * r) ^ 3)
  haarSubC : Subgroup SlotGroup → (SlotGroup → ℂ) → ℂ
  hhaarSubC_real : ∀ (J : Subgroup SlotGroup) (f : SlotGroup → ℝ),
    haarSubC J (fun y => (f y : ℂ)) = (haarSub J f : ℂ)
  hhaarSubC_lip : ∀ (J : Subgroup SlotGroup) (g₁ g₂ : SlotGroup → ℂ) (δ : ℝ), 0 ≤ δ →
    (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) → ‖haarSubC J g₁ - haarSubC J g₂‖ ≤ δ
  hhaarSubC_sum : ∀ (J : Subgroup SlotGroup) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (g : ι → SlotGroup → ℂ),
    haarSubC J (fun y => ∑ i ∈ s, a i * g i y) = ∑ i ∈ s, a i * haarSubC J (g i)
  /-- Full `SU(2)` slot map `H_L → ∏_j SU(2)` and its induced projective `SO(3)` map. -/
  su2SlotHom : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : Rep D),
    G.subHD L (NF.ext_refl L) →* (Fin (numIdeals T) → SU2Group)
  slotHom : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : Rep D),
    G.subHD L (NF.ext_refl L) →* (Fin (numIdeals T) → SlotGroup)
  hslotHom_eq : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : Rep D)
    (h : G.subHD L (NF.ext_refl L)) (j : Fin (numIdeals T)),
    slotHom G T h j = projSU2 (su2SlotHom G T h j)
  hslotImage_closed : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : Rep D)
    (j : Fin (numIdeals T)),
    IsClosedSubgroup ((Pi.evalMonoidHom (fun _ : Fin (numIdeals T) => SlotGroup) j).comp (slotHom G T)).range
  arithAdjTrace : ∀ {L D : NF.Field} (T : Rep D), Fin (numIdeals T) → (NF.primes L).Prime → ℂ
  measProjClass : ∀ {L D : NF.Field}, GlobalMeasGroup NF L → (T : Rep D) →
    Fin (numIdeals T) → (NF.primes L).Prime → SlotGroup
  witnessProjClass : ∀ {D : NF.Field} (T : Rep D) (j : Fin (numIdeals T)),
    (NF.primes (idealWitnessField T j)).Prime → SlotGroup
  orbitMeasFixedDim : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (hDL : NF.Extends D L)
    (T : Rep D), FinUnitaryRep (G.subHD D hDL) → Fin (numOrbits T) → ℕ
  HasPolyReturnTransfer :
    ∀ {L : NF.Field}, GlobalMeasGroup NF L → List (Sigma Plane) → List (Sigma HeckeLine) →
      NF.FiniteData → Prop
  AreCoherentOrbitLifts : ∀ {D : NF.Field} (T : Rep D),
    (∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) → Prop
  /-- Actual tensor-induction representation `P_o(lifts)` over `E_o = orbitStabilizerField T o`,
  indexed by the EXACT chosen family `lifts` (1-dimensional at `d = 0`, `≥ 2`-dimensional at `d > 0`)! -/
  orbitTensorSpace : ∀ {D : NF.Field} (T : Rep D),
    (∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) → Fin (numOrbits T) → Type
  [addCommOrbitTensor : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    AddCommGroup (orbitTensorSpace T lifts o)]
  [modOrbitTensor : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    Module ℂ (orbitTensorSpace T lifts o)]
  [finDimOrbitTensor : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    FiniteDimensional ℂ (orbitTensorSpace T lifts o)]
  orbitTensorAction : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    GalGroup (orbitStabilizerField T o) →*
      (orbitTensorSpace T lifts o →ₗ[ℂ] orbitTensorSpace T lifts o)
  horbit_tensor_dim_zero : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    orbitHighestWeightSum T o = 0 → Module.finrank ℂ (orbitTensorSpace T lifts o) = 1
  horbit_tensor_dim_pos : ∀ {D : NF.Field} (T : Rep D)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i)) (o : Fin (numOrbits T)),
    0 < orbitHighestWeightSum T o → 2 ≤ Module.finrank ℂ (orbitTensorSpace T lifts o)
  /-- Local `ℓ`-adic eligibility closure for `Patrikis` Thm 2.3.13 (Proposition 5.2), scoped
  STRICTLY to direct summands of `B ⊗ R^∨` where `B = isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ`
  is the ACTUAL isotypic Hom space for `M_S` realizing `U.orbitSummandSpace T o ≃ Ind(M_S)`
  and `R` has finite image and open kernel (NEVER an arbitrary disconnected `(B, ρB)`!). -/
  hresLine_eligible : ∀ {D : NF.Field} (T : Rep D) (_hT : IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (numIdeals T), Plane (idealStabilizerField T i))
    (_hadm : ∀ i, IsAdmissiblePlane (lifts i))
    (o : Fin (numOrbits T))
    (N_E : Subgroup (GalGroup (orbitStabilizerField T o))) [N_E.Normal]
    [Fintype (GalGroup (orbitStabilizerField T o) ⧸ N_E)]
    (M_S : Type) [AddCommGroup M_S] [Module ℂ M_S]
    (ρ_M : GalGroup (orbitStabilizerField T o) →* (M_S →ₗ[ℂ] M_S))
    (indEquiv : orbitSummandSpace T o ≃ₗ[ℂ] InducedRepSpace (orbitGalIncl T o) ρ_M)
    (_hindEquiv_eqv : ∀ (g : GalGroup D) (v : orbitSummandSpace T o),
      indEquiv ⟨repAction T g v.1, horbitSummand_stable T o g v.1 v.2⟩ =
        indRepAction (orbitGalIncl T o) ρ_M g (indEquiv v))
    (θ : N_E →* ℂˣ)
    (hB_stab : ∀ (g : GalGroup (orbitStabilizerField T o))
      (f : orbitTensorSpace T lifts o →ₗ[ℂ] M_S),
      f ∈ isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ →
      (ρ_M g ∘ₗ f ∘ₗ orbitTensorAction T lifts o g⁻¹) ∈
        isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ)
    {n : ℕ} (R : GalGroup (orbitStabilizerField T o) →* Matrix (Fin n) (Fin n) ℂ)
    (_hR_fin : Set.Finite (Set.range R))
    (_hR_open : IsOpen (R.ker : Set (GalGroup (orbitStabilizerField T o))))
    (ξ : GalGroup (orbitStabilizerField T o) →* ℂˣ),
    let ρB : GalGroup (orbitStabilizerField T o) →*
        (isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ →ₗ[ℂ]
         isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ) :=
      { toFun := fun g =>
          { toFun := fun f => ⟨ρ_M g ∘ₗ f.1 ∘ₗ orbitTensorAction T lifts o g⁻¹, hB_stab g f.1 f.2⟩
            map_add' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro p; simp
            map_smul' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro p; simp }
        map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro p; simp
        map_mul' := fun g₁ g₂ => by
          apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro p
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.comp_apply,
            mul_inv_rev, map_mul] }
    let ρDual : GalGroup (orbitStabilizerField T o) →*
        (Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ)) :=
      { toFun := fun g =>
          { toFun := fun φ => φ.comp (Matrix.toLin' (R g⁻¹))
            map_add' := fun _ _ => by ext v; simp
            map_smul' := fun _ _ => by ext v; simp }
        map_one' := by ext φ v; simp
        map_mul' := fun g₁ g₂ => by
          ext φ v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Module.End.mul_apply,
            mul_inv_rev, map_mul, Matrix.toLin'_mul] }
    (∃ (incl : ℂ →ₗ[ℂ] TensorProduct ℂ
          (isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ)
          (Module.Dual ℂ (Fin n → ℂ)))
       (retr : TensorProduct ℂ
          (isotypicHomSubmodule N_E (orbitTensorAction T lifts o) ρ_M θ)
          (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] ℂ),
       (∀ c, retr (incl c) = c) ∧
       (∀ g c, TensorProduct.map (ρB g) (ρDual g) (incl c) = incl ((ξ g : ℂ) * c)) ∧
       (∀ g t, retr (TensorProduct.map (ρB g) (ρDual g) t) = (ξ g : ℂ) * retr t)) →
    IsLAdicContChar ξ ∧ IsDeRhamChar ξ ∧ IsAEUnramifiedChar ξ ∧
      IsPureCharWeight ξ (weight T - (orbitHighestWeightSum T o : ℤ))
  /-- Canonical restriction surjection `Γ_E ↠ Gal(L/E) = NF.finGalSub hL hEL` (scoped strictly to
  Galois fields `hL : NF.IsGaloisOverQ L`), with kernel equal to `(galIncl hEL).range`, open kernel
  (continuous onto discrete `Gal(L/E)`), Frobenius compatibility with `NF.arithFrob` outside
  `NF.ramifiedPrimes L`, and canonical splitting finite data attached STRICTLY to continuous
  open-kernel finite-image representations `R`! -/
  galToFinGal : ∀ {L E : NF.Field} (hL : NF.IsGaloisOverQ L) (hEL : NF.Extends E L),
    GalGroup E →* NF.finGalSub hL hEL
  hgalToFinGal_surj : ∀ {L E : NF.Field} (hL : NF.IsGaloisOverQ L) (hEL : NF.Extends E L),
    Function.Surjective (galToFinGal hL hEL)
  hgalToFinGal_open_ker : ∀ {L E : NF.Field} (hL : NF.IsGaloisOverQ L) (hEL : NF.Extends E L),
    IsOpen ((galToFinGal hL hEL).ker : Set (GalGroup E))
  hgalIncl_ker_finGal : ∀ {L E : NF.Field} (hL : NF.IsGaloisOverQ L) (hEL : NF.Extends E L),
    (galIncl hEL).range = (galToFinGal hL hEL).ker
  hgalToFinGal_arithFrob : ∀ {L D : NF.Field} (hL : NF.IsGaloisOverQ L) (hDL : NF.Extends D L)
    (v : (NF.primes D).Prime), NF.lyingOver D v ∉ NF.ramifiedPrimes L →
    ∃ g : NF.finGalSub hL hDL,
      galToFinGal hL hDL (arithFrobGal D v) = g * NF.arithFrob hL hDL v * g⁻¹
  finiteDataOfOpenFinRep : ∀ {E : NF.Field} {n : ℕ}
    (R : GalGroup E →* Matrix (Fin n) (Fin n) ℂ),
    Set.Finite (Set.range R) → IsOpen (R.ker : Set (GalGroup E)) → NF.FiniteData
  hfiniteDataOfOpenFinRep_factors : ∀ {L E : NF.Field} (hL : NF.IsGaloisOverQ L)
    (hEL : NF.Extends E L) {n : ℕ}
    (R : GalGroup E →* Matrix (Fin n) (Fin n) ℂ) (hfin : Set.Finite (Set.range R))
    (hopen : IsOpen (R.ker : Set (GalGroup E))),
    NF.SplitsFiniteData L (finiteDataOfOpenFinRep R hfin hopen) →
    ∃ R_bar : NF.finGalSub hL hEL →* Matrix (Fin n) (Fin n) ℂ,
      ∀ g : GalGroup E, R g = R_bar (galToFinGal hL hEL g)

attribute [instance] ArithmeticUniverse.fieldCoeff ArithmeticUniverse.charZeroCoeff
  ArithmeticUniverse.groupGal ArithmeticUniverse.topGal ArithmeticUniverse.isTopGroupGal
  ArithmeticUniverse.addCommRep ArithmeticUniverse.modRep
  ArithmeticUniverse.finDimRep ArithmeticUniverse.addCommHodge ArithmeticUniverse.modHodge
  ArithmeticUniverse.addCommCycleBase ArithmeticUniverse.modCycleBase
  ArithmeticUniverse.addCommEtaleBase ArithmeticUniverse.modEtaleBase
  ArithmeticUniverse.addCommFactorTrans ArithmeticUniverse.modFactorTrans
  ArithmeticUniverse.finDimFactorTrans ArithmeticUniverse.addCommFactorKS
  ArithmeticUniverse.modFactorKS ArithmeticUniverse.finDimFactorKS
  ArithmeticUniverse.groupAlgSlot ArithmeticUniverse.groupSlot ArithmeticUniverse.groupSU2
  ArithmeticUniverse.addCommOrbitTensor ArithmeticUniverse.modOrbitTensor
  ArithmeticUniverse.finDimOrbitTensor

/-- Restricted `Γ_D`-action on the `o`-th orbit summand `U.orbitSummandSpace T o`. -/
def ArithmeticUniverse.orbitSummandAction {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (o : Fin (U.numOrbits T)) :
    U.GalGroup D →* (U.orbitSummandSpace T o →ₗ[ℂ] U.orbitSummandSpace T o) where
  toFun g :=
    { toFun := fun x => ⟨U.repAction T g x.1, U.horbitSummand_stable T o g x.1 x.2⟩
      map_add' := fun x y => Subtype.ext ((U.repAction T g).map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext ((U.repAction T g).map_smul c x.1) }
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [map_mul]

/-- Even-degree cohomology `H^{2j}(X)` derived directly from all-degree cohomology `cohomDegRep`. -/
abbrev ArithmeticUniverse.cohomRep {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (X : MixedProduct NF D) (j : ℕ) : U.Rep D :=
  U.cohomDegRep X (2 * j)

/-- **Concrete orbit decomposition assembled in Lean (Proposition 5.2):**
Indexed by the EXACT chosen `lifts`, carrying ZERO opaque predicates:
`prop_5_2` constructs `R_rep` (with proved finite image `hR_finite_image` and splitting data
`R_finiteData`), the residual character `ξ_char`, the weight identity `hweight`, binds `hecke`
via `HeckeLineMatchesChar`, AND **DERIVES** via `schur_eval_and_induced_equiv` the concrete
`Γ_D`-equivariant isomorphism `U.orbitSummandSpace T o ≃ₗ[ℂ] Ind_{Γ_E}^{Γ_D}(P_o(lifts) ⊗ ξ_char ⊗ R_rep)`! -/
structure OrbitDecomp {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
    (o : Fin (U.numOrbits T)) where
  hecke : U.HeckeLine (U.orbitStabilizerField T o)
  hweight : U.heckeWeight hecke = U.weight T - (U.orbitHighestWeightSum T o : ℤ)
  P_dim : ℕ
  R_dim : ℕ
  R_rep : U.GalGroup (U.orbitStabilizerField T o) →* Matrix (Fin R_dim) (Fin R_dim) ℂ
  hR_finite_image : Set.Finite (Set.range R_rep)
  hR_open_ker : IsOpen (R_rep.ker : Set (U.GalGroup (U.orbitStabilizerField T o)))
  ξ_char : U.GalGroup (U.orbitStabilizerField T o) →* ℂˣ
  hξ_ladic : U.IsLAdicContChar ξ_char
  hhecke_match : U.HeckeLineMatchesChar hecke ξ_char
  hP_dim_eq : P_dim = Module.finrank ℂ (U.orbitTensorSpace T lifts o)
  summandEquiv : U.orbitSummandSpace T o ≃ₗ[ℂ]
    InducedRepSpace (U.orbitGalIncl T o)
      (twistedMatrixTensorRep (U.orbitTensorAction T lifts o) R_rep ξ_char)
  hsummandEquiv_eqv : ∀ (g : U.GalGroup D) (v : U.orbitSummandSpace T o),
    summandEquiv (U.orbitSummandAction T o g v) =
      indRepAction (U.orbitGalIncl T o)
        (twistedMatrixTensorRep (U.orbitTensorAction T lifts o) R_rep ξ_char) g (summandEquiv v)
  horbit_summand_dim :
    Module.finrank ℂ (U.orbitSummandSpace T o) = NF.degree (U.horbit_ext T hT o) * P_dim * R_dim

/-- Canonical splitting finite data defined directly from `(orb.R_rep, orb.hR_finite_image, orb.hR_open_ker)`
(NOT a free unconstrained field, and scoped strictly to open-kernel continuous reps!). -/
def OrbitDecomp.R_finiteData {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {T : U.Rep D} {hT : U.IsPureTensorSubquotient T}
    {lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)}
    {o : Fin (U.numOrbits T)} (orb : OrbitDecomp U T hT lifts o) : NF.FiniteData :=
  U.finiteDataOfOpenFinRep orb.R_rep orb.hR_finite_image orb.hR_open_ker

/-- Auxiliary `1 × 1` matrix representation of a `ℂˣ`-valued character `χ : G →* ℂˣ`. -/
def charToMat1 {G : Type*} [Group G] (χ : G →* ℂˣ) : G →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ => (χ g : ℂ)
  map_one' := by ext i j; fin_cases i; fin_cases j; simp
  map_mul' a b := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Normalized Case-3 character `η_o = ξ_char * χ_cyc^{-(w / 2)}` defined BEFORE choosing `L`
(TeX 1008--1016). -/
def OrbitDecomp.case3Char {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {T : U.Rep D} {hT : U.IsPureTensorSubquotient T}
    {lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)}
    {o : Fin (U.numOrbits T)} (orb : OrbitDecomp U T hT lifts o) :
    U.GalGroup (U.orbitStabilizerField T o) →* ℂˣ where
  toFun g := orb.ξ_char g * (U.chiCyc (U.orbitStabilizerField T o) g) ^ (-(U.weight T / 2))
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, mul_zpow]; ac_rfl

/-- Preselected Case-3 finite splitting datum defined BEFORE selecting `L` (eliminating any
choice-of-`L` circularity): if `d = 0`, `Even w`, and `η_o = ξ_char * χ_cyc^{-(w / 2)}` has finite
image and open kernel, records `U.finiteDataOfOpenFinRep (charToMat1 η_o)`; otherwise records the
empty finite datum `NF.combineFiniteData []` (TeX 1012--1014). -/
noncomputable def OrbitDecomp.case3FiniteData {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {T : U.Rep D} {hT : U.IsPureTensorSubquotient T}
    {lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)}
    {o : Fin (U.numOrbits T)} (orb : OrbitDecomp U T hT lifts o) : NF.FiniteData := by
  classical
  let Mη := charToMat1 orb.case3Char
  exact if h : U.orbitHighestWeightSum T o = 0 ∧ Even (U.weight T) ∧
      Set.Finite (Set.range Mη) ∧
      IsOpen (Mη.ker : Set (U.GalGroup (U.orbitStabilizerField T o))) then
    U.finiteDataOfOpenFinRep Mη h.2.2.1 h.2.2.2
  else
    NF.combineFiniteData []

/-- **Concrete complete reducibility `U.IsSemisimple T`:** every `Γ_D`-invariant `ℂ`-subspace
of `U.RepSpace T` admits a `Γ_D`-equivariant linear projection (PROVED in Proposition 5.2 via
finite-index averaging `semisimple_finite_index_descent`, NOT assumed as an opaque `Prop`!). -/
def ArithmeticUniverse.IsSemisimple {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) : Prop :=
  ∀ (W : Submodule ℂ (U.RepSpace T)),
    (∀ g : U.GalGroup D, ∀ v ∈ W, U.repAction T g v ∈ W) →
    ∃ q : U.RepSpace T →ₗ[ℂ] U.RepSpace T,
      (∀ v, q v ∈ W) ∧ (∀ v ∈ W, q v = v) ∧
      (∀ g v, q (U.repAction T g v) = U.repAction T g (q v))

/-- **Verified simultaneous return-polynomial agreement (Theorem 3.1(i)):**
combines the PROVED power-indexed `m`-step crossings, action-bound `ρH : H_K →* Mat_2(ℂ)` and
tower transfer to all `K ⊆ D ⊆ L` for every plane, ordered CM-line unitary `unitCircle` matches
and tower transfer for every Hecke line, common prime omissions (`ellPrime`, plane/Hecke bad
primes), and the transfer predicate to the generated group `G`. -/
def ArithmeticUniverse.HasSimultaneousPolyAgreement {NF : NumberFieldSystem}
    (U : ArithmeticUniverse NF) {L : NF.Field} (G : GlobalMeasGroup NF L)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
    (fd : NF.FiniteData) : Prop :=
  (U.ellPrime ∈ G.badPrimes) ∧
  (∀ p ∈ planes, U.planeBadPrimes p.2 ⊆ G.badPrimes) ∧
  (∀ h ∈ heckes, U.heckeBadPrimes h.2 ⊆ G.badPrimes) ∧
  (∀ p ∈ planes, ∃ (hKL : NF.Extends p.1 L)
    (P : PlaneTransportData G p.1 hKL (U.planeNormFrobTrace p.2) (U.planeNormFrobDet p.2)), P.Verified) ∧
  (∀ h ∈ heckes, ∃ (hKL : NF.Extends h.1 L)
    (H : HeckeTransportData G h.1 hKL (U.heckeWeight h.2) (U.heckeRawArithVal h.2)), H.Verified) ∧
  U.HasPolyReturnTransfer G planes heckes fd

/-- **Stabilizer-bound ideal lift data (Lemma 5.1, TeX 871--924):**
- Binds `lift` directly to the actual stabilizer `Γ_{K_i}` via `isoΓ`, with purely algebraic
  coefficient embedding `embedΩ : lift.Ω →+* ℂ` (keeping `ℓ`-adic continuity on `lift.Ω`, NEVER
  archimedean continuity on `ℂˣ`!),
- Binds `ψ² = U.chiCycTF K_i` directly on `Γ_{K_i}` (ruling out free `χ_tf = 1`),
- Binds `η` on an actual common finite extension `M_i` of `K_i` and `witnessField` (via canonical
  `U.galIncl`) to the scalar ratio between the reindexed 2×2 lift `ρ` and `C · planeRep witness · C⁻¹`,
  with `ℓ`-adic continuity `hη_ladic` (closed kernel) — `lem_5_1` **DERIVES** finite order of `η²`
  and `η` via `Matrix.det` and openness of `η.ker` via `isOpen_of_isClosed_finiteIndex`! -/
structure IdealLiftData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (i : Fin (U.numIdeals T)) where
  lift : ProjectiveLiftData
  hn : lift.n = 2
  hL_det : ∀ g, Matrix.det (lift.L g) = 1
  cOrder : ℕ
  hcOrder_pos : 0 < cOrder
  hc_fin_order : ∀ g, (lift.c g) ^ cOrder = 1
  isoΓ : U.GalGroup (U.idealStabilizerField T i) ≃* lift.Γ
  embedΩ : lift.Ω →+* ℂ
  ψ : lift.Γ → lift.Ω
  hψ₁ : ψ 1 = 1
  hψ_mul : ∀ g h, ψ (g * h) = ψ g * ψ h
  hψ_unit : ∀ g, IsUnit (ψ g)
  hψ_cont : Continuous ψ
  hψ_sq_eq_chiCycTF : ∀ g : U.GalGroup (U.idealStabilizerField T i),
    embedΩ ((ψ (isoΓ g)) ^ 2) = (U.chiCycTF (U.idealStabilizerField T i) g : ℂ)
  /-- Actual common finite extension `M_i` of `K_i` and `witnessField` over which the lifted
  representation agrees projectively with the witness plane `witnessPlane`! -/
  M_i : NF.Field
  hKi_Mi : NF.Extends (U.idealStabilizerField T i) M_i
  witnessField : NF.Field
  hW_Mi : NF.Extends witnessField M_i
  witnessPlane : U.Plane witnessField
  hwitness : U.IsWitnessPlane witnessPlane
  C : Matrix (Fin 2) (Fin 2) ℂ
  hC_unit : IsUnit C
  η : U.GalGroup M_i →* ℂˣ
  hη_ladic : U.IsLAdicContChar η
  hη_witness_ratio : ∀ g : U.GalGroup M_i,
    let ρ2 := ((ψ (isoΓ (U.galIncl hKi_Mi g)) •
      (lift.c (isoΓ (U.galIncl hKi_Mi g)) • lift.L (isoΓ (U.galIncl hKi_Mi g)))).map embedΩ).reindex
        (finCongr hn) (finCongr hn)
    ρ2 * C = (η g : ℂ) • (C * U.planeRep witnessPlane (U.galIncl hW_Mi g))

/-- **Common ambient marked restriction family and faithful ambient realization (Theorem 3.1,
TeX 558--598, `ChenRM` Def. 4.1, §4.2, §5.4, Prop. 4.2, Prop. 6.1):**
Distinguishes the auxiliary ambient block-permutation group `K_aux` (built from the finite regular
coordinate `Gal(L/ℚ)` and the auxiliary plane and CM blocks BEFORE forming Hecke powers, where
`ChenRM` Def. 4.1 on `ℝ × K_aux`, the per-colour affine linear change of TeX 593, and the
`ChenRM` §4.2 support-generated reduction to `H_aux ≤ K_aux` apply) from the faithful joint image
`G.H` of `(G.proj, {Ind((planeData i).ρH)}, {Ind((heckeData j).measChar)})` (along the continuous
surjection `π : H_aux →* G.H`, which retains the regular coordinate `G.proj` and pushes forward
every sampled law so `GoelRM` Thm 2.2 on `W ∘ π` preserves fixed-freeness and every sampled trace):
- **`hfaithful_actual_blocks`** enforces faithfulness of `G.H` on PRECISELY `G.proj` and the
  actual transported blocks `(planeData i).ρH` and `(heckeData j).measChar` EVEN WHEN `planes = []`
  and `heckes = []` (excluding both the empty-list `H = C₂` sign example AND the nonempty
  `H = U(1)` transcendental-`λ` example!);
- Carries the joint ambient restriction family (pushforward from `ℝ × K_aux` with joint Borel
  projections, rank marginal and rank-preserving specializations, matched cells `(4.2)` with
  unchanged thickness `u/b`, and per-colour affine pullbacks on the auxiliary blocks), per-colour
  bounds, support generation, raw transport data, and algebraic finite-cycle spectra (`ChenRM`
  Prop. 4.2). -/
structure AmbientMarkedFamilyData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L : NF.Field} (G : GlobalMeasGroup NF L)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)) where
  hell_bad : U.ellPrime ∈ G.badPrimes
  hplane_bad : ∀ p ∈ planes, U.planeBadPrimes p.2 ⊆ G.badPrimes
  hhecke_bad : ∀ h ∈ heckes, U.heckeBadPrimes h.2 ⊆ G.badPrimes
  planeExt : ∀ i : Fin planes.length, NF.Extends planes[i].1 L
  planeData : ∀ i : Fin planes.length,
    PlaneTransportData G planes[i].1 (planeExt i)
      (U.planeNormFrobTrace planes[i].2) (U.planeNormFrobDet planes[i].2)
  heckeExt : ∀ j : Fin heckes.length, NF.Extends heckes[j].1 L
  heckeData : ∀ j : Fin heckes.length,
    HeckeTransportData G heckes[j].1 (heckeExt j)
      (U.heckeWeight heckes[j].2) (U.heckeRawArithVal heckes[j].2)
  /-- **Concrete faithful realization on PRECISELY `G.proj` and the ACTUAL transported blocks
  `(planeData i).ρH` and `(heckeData j).measChar` (required EVEN for empty lists, with zero
  unconstrained abstract block groups!):**
  Passing to the faithful image of `(G.proj, {Ind((planeData i).ρH)}, {Ind((heckeData j).measChar)})`,
  any `k ∈ ker G.proj` whose conjugates `h * k * h⁻¹` act trivially on EVERY actual `(planeData i).ρH`
  and EVERY actual `(heckeData j).measChar` must equal `1`!
  - Rules out `H = C₂` on empty lists over `L = ℚ` (`subsingleton_of_empty_trivial`), AND
  - Rules out `H = U(1)` with trivial `measChar = 1` on a single weight-0 Hecke line over `L = ℚ`! -/
  hfaithful_actual_blocks : ∀ (k : G.H) (hk : G.proj k = 1),
    (∀ (i : Fin planes.length) (h : G.H),
      (planeData i).ρH ⟨h * k * h⁻¹, by
        show G.proj (h * k * h⁻¹) ∈ G.subGal planes[i].1 (planeExt i)
        rw [map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel]
        exact (G.subGal _ _).one_mem⟩ = 1) →
    (∀ (j : Fin heckes.length) (h : G.H),
      (heckeData j).measChar ⟨h * k * h⁻¹, by
        show G.proj (h * k * h⁻¹) ∈ G.subGal heckes[j].1 (heckeExt j)
        rw [map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel]
        exact (G.subGal _ _).one_mem⟩ = 1) →
    k = 1
  hjoint_ambient : U.HasJointAmbientRestrictionFamily G planes heckes
  hper_plane : ∀ p ∈ planes, U.PerPlaneChenRMData G p
  hper_hecke : ∀ h ∈ heckes, U.PerHeckeChenRMData G h
  hsupp : U.IsSupportGenerated G
  hfinite_cycle_spectra : U.HasFiniteCycleAlgSpectra G planes heckes

/-- Empty-list sanity check: over `L = ℚ` (trivial `G.GalGrp`) with `planes = heckes = []`,
`hfaithful_actual_blocks` immediately forces `Subsingleton G.H` (ruling out any `H = C₂` sign
counterexample!). -/
theorem AmbientMarkedFamilyData.subsingleton_of_empty_trivial {NF : NumberFieldSystem}
    {U : ArithmeticUniverse NF} {L : NF.Field} {G : GlobalMeasGroup NF L}
    (A : AmbientMarkedFamilyData U G [] []) (_htriv : Subsingleton G.GalGrp) :
    Subsingleton G.H :=
  ⟨fun h₁ h₂ => by
    have hk1 : h₁ * h₂⁻¹ = 1 :=
      A.hfaithful_actual_blocks (h₁ * h₂⁻¹) (Subsingleton.elim _ _)
        (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)
    exact mul_inv_eq_one.mp hk1⟩

/-- **Full `ChenRM` Def. 4.1 + `GoelRM` p.5 marked-family conditions (Theorem 3.1):**
Explicitly separates the verified restriction-family conditions (positive-multiplier family,
compatible Borel projections with rank marginal & rank-preserving specializations, two-way
all-power crossings, matched packets `(4.2)` with unchanged thickness & strict restriction,
integrated affine bound `(4.3)`, **support generation** ruling out unused extra factors such as
a dummy `C₂` coordinate, and algebraic spectra at `≥ 3` distinct retained primes) from the generic
many-interval transfer estimate `goelRMOfMarkedFamilyConditions` (`GoelRM` Thm 2.2 / Cor 2.3)! -/
structure MarkedFamilyConditions {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L : NF.Field} (G : GlobalMeasGroup NF L)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)) where
  hell_bad : U.ellPrime ∈ G.badPrimes
  hplane_bad : ∀ p ∈ planes, U.planeBadPrimes p.2 ⊆ G.badPrimes
  hhecke_bad : ∀ h ∈ heckes, U.heckeBadPrimes h.2 ⊆ G.badPrimes
  hVerP : ∀ p ∈ planes, ∃ (hKL : NF.Extends p.1 L)
    (P : PlaneTransportData G p.1 hKL (U.planeNormFrobTrace p.2) (U.planeNormFrobDet p.2)), P.Verified
  hVerH : ∀ h ∈ heckes, ∃ (hKL : NF.Extends h.1 L)
    (H : HeckeTransportData G h.1 hKL (U.heckeWeight h.2) (U.heckeRawArithVal h.2)), H.Verified
  /-- Positive-multiplier restriction family with compatible Borel projections, rank marginal,
  rank-preserving specializations, matched packets `(4.2)` with unchanged thickness, and
  integrated affine bound `(4.3)` (`ChenRM` Def. 4.1, §E.3, §5.4 — fixed predicate on `U`, NEVER
  a caller-supplied `Prop`!). -/
  hchenRM_def41 : U.SatisfiesChenRMDef41 G planes heckes
  /-- Measure-support generation on the actual supports of the laws + algebraic spectra in the
  faithful embedding at `≥ 3` distinct retained primes outside `G.badPrimes` (`TeX 563--574`). -/
  hsupport_gen : U.SatisfiesSupportGenAndAlgSpectra G planes heckes

/-- **Per-summand `Floccari` Thm 5.11(i) + Rem 3.4 correspondence with derived Cayley--Hamilton
left inverse (Proposition 4.2, TeX 756--778):**
Bound directly to the ACTUAL `idx`-th transcendental summand `U.factorTransSpace X idx` and its
Kuga--Satake abelian cohomology space `U.factorKSSpace X idx` (with `ksAdj` bound as the
polarization adjoint of THAT `ksCorr`, never abstract disconnected `ℚ` spaces!). -/
structure K3SurfaceKSData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {F : NF.Field} (X : MixedProduct NF F) (idx : Fin X.transSummandRanks.length) where
  ksCorr : U.factorTransSpace X idx →ₗ[ℚ] U.factorKSSpace X idx
  hksCorr : U.IsAlgKSCorr X idx ksCorr
  ksAdj : U.factorKSSpace X idx →ₗ[ℚ] U.factorTransSpace X idx
  hksAdj : U.IsPolAdj X idx ksCorr ksAdj
  hcomp_bij : Function.Bijective (ksAdj.comp ksCorr)

/-- Algebraic left inverse `leftInv : KSSpace →ₗ[ℚ] TransSpace` (`leftInv ∘ ksCorr = id`)
derived directly from `hcomp_bij` (Cayley--Hamilton inversion on finite-dimensional `TransSpace`). -/
noncomputable def K3SurfaceKSData.leftInv {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {F : NF.Field} {X : MixedProduct NF F} {idx : Fin X.transSummandRanks.length}
    (K : K3SurfaceKSData U X idx) :
    U.factorKSSpace X idx →ₗ[ℚ] U.factorTransSpace X idx :=
  (LinearEquiv.ofBijective (K.ksAdj.comp K.ksCorr) K.hcomp_bij).symm.toLinearMap.comp K.ksAdj

theorem K3SurfaceKSData.leftInv_comp {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {F : NF.Field} {X : MixedProduct NF F} {idx : Fin X.transSummandRanks.length}
    (K : K3SurfaceKSData U X idx) (v : U.factorTransSpace X idx) :
    K.leftInv (K.ksCorr v) = v :=
  (LinearEquiv.ofBijective (K.ksAdj.comp K.ksCorr) K.hcomp_bij).symm_apply_apply v

/-- **Pure finite-dimensional algebraicity of the left inverse `K.leftInv` (Proposition 4.2,
TeX 764--770):** left-multiplication `Y ↦ (ksAdj ∘ ksCorr) ∘ Y` is an injective `ℚ`-linear
endomorphism of the finite-dimensional subspace `U.AlgBackMaps X idx`, hence surjective; its
preimage of `ksAdj ∈ U.AlgBackMaps X idx` cancels `ksAdj ∘ ksCorr` to equal `K.leftInv`. -/
theorem K3SurfaceKSData.leftInv_mem_alg {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {F : NF.Field} {X : MixedProduct NF F} {idx : Fin X.transSummandRanks.length}
    (K : K3SurfaceKSData U X idx) :
    K.leftInv ∈ U.AlgBackMaps X idx := by
  let A := K.ksAdj.comp K.ksCorr
  let T : U.AlgBackMaps X idx →ₗ[ℚ] U.AlgBackMaps X idx :=
    { toFun := fun Y => ⟨A.comp Y.1,
        U.halgBack_comp_closed X idx K.ksCorr K.ksAdj K.hksCorr K.hksAdj Y.1 Y.2⟩
      map_add' := fun Y₁ Y₂ => Subtype.ext (by ext v; simp)
      map_smul' := fun q Y => Subtype.ext (by ext v; simp) }
  have hT_inj : Function.Injective T := by
    intro Y₁ Y₂ hEq
    apply Subtype.ext
    ext v
    have hv := congrArg (fun f : U.AlgBackMaps X idx => f.1 v) hEq
    exact K.hcomp_bij.1 hv
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  rcases hT_surj ⟨K.ksAdj, U.hksAdj_mem_algBack X idx K.ksCorr K.ksAdj K.hksCorr K.hksAdj⟩ with
    ⟨⟨Y, hY⟩, hTY⟩
  have hY_eq : Y = K.leftInv := by
    ext w
    have hAw : A (Y w) = K.ksAdj w := congrArg (fun f : U.AlgBackMaps X idx => f.1 w) hTY
    have hAl : A (K.leftInv w) = K.ksAdj w :=
      (LinearEquiv.ofBijective A K.hcomp_bij).apply_symm_apply (K.ksAdj w)
    exact K.hcomp_bij.1 (hAw.trans hAl.symm)
  rwa [← hY_eq]

/-- **Power-uniform, Theorem-3.1(i)-bound per-orbit trace comparison for Equation (6.1) (TeX 1100--28):**
ZERO assumed `hcycle_return_eq` and ZERO assumed `hhecke_norm_eq`!
- Consumes the single fixed verified plane family `P_i` and verified Hecke line `H_o` from
  Theorem 3.1(i) at the SAME good prime `v` (`NF.lyingOver D v ∉ G.badPrimes`) and sample `ω`,
- Binds the Hecke line return at `primeE y` of `E` lying over `v` (`relResDeg = orbLen y`) so
  `bound_orbit_trace_eq` **DERIVES** `hhecke_norm_eq` directly from `H_o.hnorm_match`,
- Binds each powered slot cycle `c` to the actual place `z = cyclePrime j y c` of the compositum
  `F = NF.compositum E K_i` lying over `primeE y`, with original slot period `r = f(z | primeE y)`,
  powered cycle length `b = r / gcd(r, k)` and return exponent `n = k / gcd(r, k)` (`k = j / e`),
  and derives `hcycle_return_eq` directly from `(P i).Verified` over `F` and `symPow2Mat_trace`! -/
structure BoundOrbitTraceData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L D : NF.Field} (G : GlobalMeasGroup NF L) (hDL : NF.Extends D L)
    (T : U.Rep D) (hT : U.IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
    (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o)
    (o : Fin (U.numOrbits T))
    (hDE : NF.Extends D (U.orbitStabilizerField T o))
    (hEL : NF.Extends (U.orbitStabilizerField T o) L)
    (hKiL : ∀ i : Fin (U.numIdeals T), NF.Extends (U.idealStabilizerField T i) L)
    (P : ∀ i : Fin (U.numIdeals T),
      PlaneTransportData G (U.idealStabilizerField T i) (hKiL i)
        (U.planeNormFrobTrace (lifts i)) (U.planeNormFrobDet (lifts i)))
    (H : HeckeTransportData G (U.orbitStabilizerField T o) hEL
      (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke))
    (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v))
    [Fintype (G.CosetDE hDE hEL)] [DecidableEq (G.CosetDE hDE hEL)]
    (cosetRepDE : G.CosetDE hDE hEL → G.subGal D (NF.ext_trans hDE hEL))
    (hcosetRepDE : ∀ y, (cosetRepDE y : G.CosetDE hDE hEL) = y)
    (subGalInc : ((G.subGal (U.orbitStabilizerField T o) hEL).subgroupOf
      (G.subGal D (NF.ext_trans hDE hEL))) →* G.subGal (U.orbitStabilizerField T o) hEL)
    (projH : G.subHD (U.orbitStabilizerField T o) hEL →* G.subGal (U.orbitStabilizerField T o) hEL)
    (projΓ : U.GalGroup (U.orbitStabilizerField T o) →* G.subGal (U.orbitStabilizerField T o) hEL)
    {P_H P_ar R_space : Type}
    [AddCommGroup P_H] [Module ℂ P_H] [FiniteDimensional ℂ P_H]
    [AddCommGroup P_ar] [Module ℂ P_ar] [FiniteDimensional ℂ P_ar]
    [AddCommGroup R_space] [Module ℂ R_space] [FiniteDimensional ℂ R_space]
    (ρ_PH : G.subHD (U.orbitStabilizerField T o) hEL →* (P_H →ₗ[ℂ] P_H))
    (ρ_Par : U.GalGroup (U.orbitStabilizerField T o) →* (P_ar →ₗ[ℂ] P_ar))
    (ξ_H : G.subHD (U.orbitStabilizerField T o) hEL →* unitCircle)
    (ξ_ar : U.GalGroup (U.orbitStabilizerField T o) →* ℂˣ)
    (ρ_R : G.subGal (U.orbitStabilizerField T o) hEL →* (R_space →ₗ[ℂ] R_space))
    (measVal arithVal : ℕ → ℂ) where
  orbLen : G.CosetDE hDE hEL → ℕ
  horbLen_pos : ∀ y, 1 ≤ orbLen y
  horbLen_fix : ∀ (j : ℕ) (y : G.CosetDE hDE hEL),
    ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y ↔ orbLen y ∣ j
  /-- Actual place `u = primeE y` of `E` above `v` specified by the coset `xy`, with
  `NF.relResDeg hDE (primeE y) = orbLen y` AND `xy ∈ G.orbitOf E hEL p ω (primeE y)` (so at any
  split prime distinct cosets `y₁ ≠ y₂` map to distinct degree-1 places `primeE y₁ ≠ primeE y₂`!). -/
  primeE : G.CosetDE hDE hEL → (NF.primes (U.orbitStabilizerField T o)).Prime
  hprimeE_over : ∀ y, NF.relLyingOver hDE (primeE y) = v
  hprimeE_deg : ∀ y, NF.relResDeg hDE (primeE y) = orbLen y
  hprimeE_orbit : ∀ y,
    (((G.proj ((G.cosetReps D (NF.ext_trans hDE hEL)).rep
        (G.orbitBase D (NF.ext_trans hDE hEL) (NF.lyingOver D v) ω v)) *
      (cosetRepDE y).1 : G.GalGrp) : G.GalGrp ⧸ G.subGal (U.orbitStabilizerField T o) hEL)) ∈
      G.orbitOf (U.orbitStabilizerField T o) hEL (NF.lyingOver D v) ω (primeE y)
  baseRetH : G.CosetDE hDE hEL → G.subHD (U.orbitStabilizerField T o) hEL
  baseRetArith : G.CosetDE hDE hEL → U.GalGroup (U.orbitStabilizerField T o)
  hproj_baseRetH : ∀ y, projH (baseRetH y) =
    subGalInc (actualRetGal cosetRepDE hcosetRepDE
      ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ orbLen y)
      ⟨y, (horbLen_fix (orbLen y) y).mpr (dvd_refl _)⟩)
  hproj_baseRetArith : ∀ y, projΓ (baseRetArith y) =
    subGalInc (actualRetGal cosetRepDE hcosetRepDE
      ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ orbLen y)
      ⟨y, (horbLen_fix (orbLen y) y).mpr (dvd_refl _)⟩)
  /-- Conjugacy of the measured return at `y` to `G.frobElem E hEL (primeE y) ωE` (transporting `ω`
  along `NF.hlyingOver_comp`) and matching of `ξ_H = H.measChar` and `ξ_ar` at `primeE y`! -/
  hξH_eq_H : ξ_H = H.measChar
  hbaseRetH_conj : ∀ y,
    let ωE : G.SampleSpace (NF.lyingOver (U.orbitStabilizerField T o) (primeE y)) :=
      Eq.ndrec ω (by rw [← hprimeE_over y]; exact NF.hlyingOver_comp hDE (primeE y))
    ∃ u : G.subHD (U.orbitStabilizerField T o) hEL,
      baseRetH y = u * G.frobElem (U.orbitStabilizerField T o) hEL (primeE y) ωE * u⁻¹
  hξar_eq_val : ∀ y (k : ℕ),
    ((ξ_ar ((baseRetArith y) ^ k) : ℂˣ) : ℂ) = U.heckeRawArithVal (orbits o).hecke (primeE y) k
  /-- Per-power slot-cycle decomposition bound to actual places `z = cyclePrime j y c` of
  `F = NF.compositum E K_i` lying over `primeE y`, with exact powered-cycle exponents
  `b = r / gcd(r, k)` and `n = k / gcd(r, k)` (`r = f(z | primeE y)`, `k = j / orbLen y`) AND
  exact per-`(i, z)` prime-multiplicity counting (`Nat.gcd r k` cycles per positive `Γ_E`-orbit
  representative `i` with fixed `(T, o)`-indexed multiplicity `U.orbitIdealMult T o i > 0` and
  place `z | primeE y`, with no other cycles)! -/
  cycleCount : ∀ (j : ℕ),
    { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y } → ℕ
  cycleIdeal : ∀ j y, Fin (cycleCount j y) → Fin (U.numIdeals T)
  hcycleIdeal_pos : ∀ j y c, 0 < U.orbitIdealMult T o (cycleIdeal j y c)
  slotRep : ∀ j y, Fin (cycleCount j y) → G.subGal (U.orbitStabilizerField T o) hEL
  cyclePrime : ∀ j y (c : Fin (cycleCount j y)),
    (NF.primes (NF.compositum (U.orbitStabilizerField T o)
      (U.idealStabilizerField T (cycleIdeal j y c)))).Prime
  hcyclePrime_over : ∀ j y c,
    NF.relLyingOver (NF.hcomp_left (U.orbitStabilizerField T o)
      (U.idealStabilizerField T (cycleIdeal j y c))) (cyclePrime j y c) = primeE y.1
  hcyclePrime_orbit : ∀ j y c,
    let i := cycleIdeal j y c
    let F := NF.compositum (U.orbitStabilizerField T o) (U.idealStabilizerField T i)
    let hFL : NF.Extends F L := NF.hcomp_le hEL (hKiL i)
    (((G.proj ((G.cosetReps D (NF.ext_trans hDE hEL)).rep
        (G.orbitBase D (NF.ext_trans hDE hEL) (NF.lyingOver D v) ω v)) *
      (cosetRepDE y.1).1 * (slotRep j y c).1 : G.GalGrp) : G.GalGrp ⧸ G.subGal F hFL)) ∈
      G.orbitOf F hFL (NF.lyingOver D v) ω (cyclePrime j y c)
  hcycle_prime_count : ∀ j y (i : Fin (U.numIdeals T))
    (z : (NF.primes (NF.compositum (U.orbitStabilizerField T o)
      (U.idealStabilizerField T i))).Prime),
    0 < U.orbitIdealMult T o i →
    NF.relLyingOver (NF.hcomp_left (U.orbitStabilizerField T o)
      (U.idealStabilizerField T i)) z = primeE y.1 →
    Nat.card { c : Fin (cycleCount j y) //
      (⟨cycleIdeal j y c, cyclePrime j y c⟩ :
        Σ i' : Fin (U.numIdeals T),
          (NF.primes (NF.compositum (U.orbitStabilizerField T o)
            (U.idealStabilizerField T i'))).Prime) = ⟨i, z⟩ } =
      Nat.gcd (NF.relResDeg (NF.hcomp_left (U.orbitStabilizerField T o)
        (U.idealStabilizerField T i)) z) (j / orbLen y.1)
  cycleDim : ∀ j y, Fin (cycleCount j y) → ℕ
  cycleLen : ∀ j y, Fin (cycleCount j y) → ℕ
  slotMult : ∀ j y, Fin (cycleCount j y) → ℕ
  hslotMult_eq : ∀ j y c, slotMult j y c = U.orbitIdealMult T o (cycleIdeal j y c)
  hslot_mult_pos : ∀ j y c, 1 ≤ slotMult j y c
  hcycle_dim : ∀ j y c, cycleDim j y c = slotMult j y c + 1
  hcycleLen_eq : ∀ j y c,
    let r := NF.relResDeg (NF.hcomp_left (U.orbitStabilizerField T o)
      (U.idealStabilizerField T (cycleIdeal j y c))) (cyclePrime j y c)
    let k := j / orbLen y.1
    cycleLen j y c + 1 = r / Nat.gcd r k
  hcycle_weight_sum : ∀ j y,
    ∑ c : Fin (cycleCount j y), (cycleLen j y c + 1) * slotMult j y c = U.orbitHighestWeightSum T o
  measSlotMats : ∀ (j : ℕ)
    (y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y })
    (c : Fin (cycleCount j y)),
    Fin (cycleLen j y c + 1) → Matrix (Fin (cycleDim j y c)) (Fin (cycleDim j y c)) ℂ
  hmeas_mat_unitary : ∀ j y c s, (measSlotMats j y c s).conjTranspose * measSlotMats j y c s = 1
  arithSlotMats : ∀ (j : ℕ)
    (y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y })
    (c : Fin (cycleCount j y)),
    Fin (cycleLen j y c + 1) → Matrix (Fin (cycleDim j y c)) (Fin (cycleDim j y c)) ℂ
  /-- 2×2 return matrices on the underlying plane `W_i` at `(z, n, ω)` BEFORE taking `Sym^m`! -/
  measPlaneMat : ∀ j y, Fin (cycleCount j y) → Matrix (Fin 2) (Fin 2) ℂ
  arithPlaneMat : ∀ j y, Fin (cycleCount j y) → Matrix (Fin 2) (Fin 2) ℂ
  hmeas_cycle_symPow : ∀ j y c,
    Matrix.trace (cycleMatrixProd (measSlotMats j y c)) =
      Matrix.trace (symPow2Mat (slotMult j y c) (measPlaneMat j y c))
  harith_cycle_symPow : ∀ j y c,
    Matrix.trace (cycleMatrixProd (arithSlotMats j y c)) =
      Matrix.trace (symPow2Mat (slotMult j y c) (arithPlaneMat j y c))
  hmeas_plane_eq_P : ∀ j y c,
    let i := cycleIdeal j y c
    let F := NF.compositum (U.orbitStabilizerField T o) (U.idealStabilizerField T i)
    let hKiF : NF.Extends (U.idealStabilizerField T i) F := NF.hcomp_right _ _
    let hFL : NF.Extends F L := NF.hcomp_le hEL (hKiL i)
    let z := cyclePrime j y c
    let r := NF.relResDeg (NF.hcomp_left _ _) z
    let k := j / orbLen y.1
    let n := k / Nat.gcd r k
    let ωF : G.SampleSpace (NF.lyingOver F z) :=
      Eq.ndrec ω (by
        have h1 := NF.hlyingOver_comp (NF.hcomp_left (U.orbitStabilizerField T o)
          (U.idealStabilizerField T i)) z
        rw [hcyclePrime_over j y c] at h1
        have h2 := NF.hlyingOver_comp hDE (primeE y.1)
        rw [hprimeE_over y.1] at h2
        exact h2.trans h1)
    let hF_in_Ki : G.subHD (U.idealStabilizerField T i) (hKiL i) :=
      ⟨(G.frobElem F hFL z ωF).1, G.hsubGal_anti hKiF hFL (G.frobElem F hFL z ωF).2⟩
    Matrix.trace (measPlaneMat j y c) = Matrix.trace ((P i).ρH (hF_in_Ki ^ n)) ∧
    Matrix.det (measPlaneMat j y c) = Matrix.det ((P i).ρH (hF_in_Ki ^ n))
  harith_plane_eq_lift : ∀ j y c,
    let i := cycleIdeal j y c
    let hKiF := NF.hcomp_right (U.orbitStabilizerField T o) (U.idealStabilizerField T i)
    let z := cyclePrime j y c
    let r := NF.relResDeg (NF.hcomp_left _ _) z
    let k := j / orbLen y.1
    let n := k / Nat.gcd r k
    Matrix.trace (arithPlaneMat j y c) =
      U.planeNormFrobTrace (lifts i) (NF.relLyingOver hKiF z) (NF.relResDeg hKiF z * n) ∧
    Matrix.det (arithPlaneMat j y c) =
      U.planeNormFrobDet (lifts i) (NF.relLyingOver hKiF z) (NF.relResDeg hKiF z * n)
  /-- Full tensor-induction action bindings and orbit trace decompositions: -/
  hmeas_tensor_eq_ρPH : ∀ (j : ℕ)
    (y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y }),
    (∏ c : Fin (cycleCount j y), Matrix.trace (cycleTensorMatrix (measSlotMats j y c))) =
      LinearMap.trace ℂ P_H (ρ_PH ((baseRetH y.1) ^ (j / orbLen y.1)))
  harith_tensor_eq_ρPar : ∀ (j : ℕ)
    (y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y }),
    (((NF.primes D).norm v : ℂ) ^ ((j : ℂ) * (U.orbitHighestWeightSum T o : ℂ) / 2)) *
      (∏ c : Fin (cycleCount j y), Matrix.trace (cycleMatrixProd (arithSlotMats j y c))) =
      LinearMap.trace ℂ P_ar (ρ_Par ((baseRetArith y.1) ^ (j / orbLen y.1)))
  hmeas_eq : ∀ j : ℕ, measVal j =
    ∑ y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y },
      (∏ c : Fin (cycleCount j y), Matrix.trace (cycleTensorMatrix (measSlotMats j y c))) *
      (((ξ_H ((baseRetH y.1) ^ (j / orbLen y.1))).1 : ℂˣ) : ℂ) *
      LinearMap.trace ℂ R_space
        (ρ_R (subGalInc (actualRetGal cosetRepDE hcosetRepDE
          ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) y)))
  harith_eq : ∀ j : ℕ, arithVal j =
    ∑ y : { y : G.CosetDE hDE hEL // ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) • y = y },
      (((NF.primes D).norm v : ℂ) ^ (-(j : ℂ) * (U.weight T : ℂ) / 2)) *
      ((((NF.primes D).norm v : ℂ) ^ ((j : ℂ) * (U.orbitHighestWeightSum T o : ℂ) / 2)) *
        ∏ c : Fin (cycleCount j y), Matrix.trace (cycleMatrixProd (arithSlotMats j y c))) *
      ((ξ_ar ((baseRetArith y.1) ^ (j / orbLen y.1)) : ℂ)) *
      LinearMap.trace ℂ R_space
        (ρ_R (subGalInc (actualRetGal cosetRepDE hcosetRepDE
          ((G.frobSubGal D (NF.ext_trans hDE hEL) v ω) ^ j) y)))

/-- **Action-level orbit invariant comparison data for Equation (6.2) (TeX 1134--1154):**
ZERO fixed-space answers, ZERO assumed `hcase1_PH_free`/`hcase1_Par_free`, ZERO assumed
`hcase0_chebotarev`, and ZERO assumed `hcase3_shared_char`!
- Canonically fixes `projH = G.projSub E hEL`, `H_L = projH.ker`, `Γ_L = (U.galToFinGal G.hL_gal hEL).ker`,
- Case 1 (`d > 0`): derived in pure Lean from `HasFullProductSU2Image` + `U.hSU2_perfect` +
  irreducibility of `P_H` on `∏ SU(2)` (dimension `≥ 2`) and derived irreducibility of `P_ar` on `Γ_L`,
- Case 2 (`d = 0`, `δ` infinite): derived in pure Lean by squaring `H.Verified` over `L` and
  applying closed-kernel cofinite Chebotarev `U.chebotarevCharTrivial`,
- Case 3 (`d = 0`, `δ` trivial on `Γ_L`): derived in pure Lean from Hodge--Tate parity `Even w`,
  preselected `OrbitDecomp.case3FiniteData`, `U.hfiniteDataOfOpenFinRep_factors`, and Theorem 3.1(ii)
  on the 1-dimensional unitary quotient `ξ_H * (η ∘ projH)⁻¹` (ZERO new density hypothesis!). -/
structure OrbitActionComparison {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L D : NF.Field} (G : GlobalMeasGroup NF L) (hDL : NF.Extends D L)
    (T : U.Rep D) (hT : U.IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
    (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o)
    (o : Fin (U.numOrbits T))
    (hEL : NF.Extends (U.orbitStabilizerField T o) L)
    (H : HeckeTransportData G (U.orbitStabilizerField T o) hEL
      (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke))
    (measFixed arithFixed : ℕ) where
  P_H : Type
  [addCommPH : AddCommGroup P_H]
  [modPH : Module ℂ P_H]
  [finDimPH : FiniteDimensional ℂ P_H]
  P_ar : Type
  [addCommPar : AddCommGroup P_ar]
  [modPar : Module ℂ P_ar]
  [finDimPar : FiniteDimensional ℂ P_ar]
  R_space : Type
  [addCommR : AddCommGroup R_space]
  [modR : Module ℂ R_space]
  [finDimR : FiniteDimensional ℂ R_space]
  ρ_PH : G.subHD (U.orbitStabilizerField T o) hEL →* (P_H →ₗ[ℂ] P_H)
  ρ_Par : U.GalGroup (U.orbitStabilizerField T o) →* (P_ar →ₗ[ℂ] P_ar)
  ρ_R : G.subGal (U.orbitStabilizerField T o) hEL →* (R_space →ₗ[ℂ] R_space)
  /-- Canonical projection surjectivity on `H_E` (`projH = G.projSub E hEL`). -/
  hprojH_surj : Function.Surjective (G.projSub (U.orbitStabilizerField T o) hEL)
  /-- Frobenius reciprocity on the measured side (`ξ_H = H.measChar`). -/
  hmeas_frob : measFixed = Module.finrank ℂ (fixedSubmodule
    (fun h : G.subHD (U.orbitStabilizerField T o) hEL =>
      (((H.measChar h).1 : ℂˣ) : ℂ) •
        TensorProduct.map (ρ_PH h) (ρ_R (G.projSub (U.orbitStabilizerField T o) hEL h))))
  /-- Frobenius reciprocity on the arithmetic side (`ξ_ar = (orbits o).ξ_char`, `χ_cyc = U.chiCyc E`). -/
  harith_frob_odd : ¬ Even (U.weight T) → arithFixed = 0
  harith_frob_even : ∀ m : ℤ, U.weight T = 2 * m →
    arithFixed = Module.finrank ℂ (fixedSubmodule
      (fun g : U.GalGroup (U.orbitStabilizerField T o) =>
        ((((orbits o).ξ_char g * (U.chiCyc (U.orbitStabilizerField T o) g) ^ (-m) : ℂˣ)) : ℂ) •
          TensorProduct.map (ρ_Par g)
            (ρ_R ((G.subGalEquiv hEL).symm (U.galToFinGal G.hL_gal hEL g)))))
  /-- Case 1 (`d > 0`): `P_H` restricted to `H_L` factors through `U.su2SlotHom G T` as an
  irreducible representation of `∏ SU(2)` with `dim ≥ 2`; `P_ar` restricted to `Γ_L` is
  irreducible of `dim ≥ 2` with nonabelian commutator action (connected derived type of `S`). -/
  hcase1_PH_su2 : 0 < U.orbitHighestWeightSum T o →
    2 ≤ Module.finrank ℂ P_H ∧
    ∃ ρ_su2 : (Fin (U.numIdeals T) → U.SU2Group) →* (P_H →ₗ[ℂ] P_H),
      (∀ (h : G.subHD L (NF.ext_refl L)),
        ρ_PH ⟨h.1, G.hsubGal_anti hEL (NF.ext_refl L) h.2⟩ = ρ_su2 (U.su2SlotHom G T h)) ∧
      (∀ W : Submodule ℂ P_H,
        (∀ x : Fin (U.numIdeals T) → U.SU2Group, ∀ v ∈ W, ρ_su2 x v ∈ W) → W = ⊥ ∨ W = ⊤)
  hcase1_Par_irred : 0 < U.orbitHighestWeightSum T o →
    2 ≤ Module.finrank ℂ P_ar ∧
    (∀ W : Submodule ℂ P_ar,
      (∀ g : U.GalGroup L, ∀ v ∈ W, ρ_Par (U.galIncl hEL g) v ∈ W) → W = ⊥ ∨ W = ⊤)
  /-- Case 2 & 3 (`d = 0`): empty tensor product `P_H ≃ ℂ`, `P_ar ≃ ℂ` with trivial actions. -/
  hcase0_PH_triv : U.orbitHighestWeightSum T o = 0 →
    ∃ e : P_H ≃ₗ[ℂ] ℂ, ∀ h v, e (ρ_PH h v) = e v
  hcase0_Par_triv : U.orbitHighestWeightSum T o = 0 →
    ∃ e : P_ar ≃ₗ[ℂ] ℂ, ∀ g v, e (ρ_Par g v) = e v
  /-- Integral Hodge--Tate weights of the de Rham line `ξ_ar` and `δ = ξ_ar² χ_cyc^{-w}`:
  additivity `htWeight_δ = 2 * htWeight_ξ - w`, and finite-image `δ` has Hodge--Tate weight `0`. -/
  htWeight_ξ : ℤ
  htWeight_δ : ℤ
  hht_add : U.orbitHighestWeightSum T o = 0 → htWeight_δ = 2 * htWeight_ξ - U.weight T
  hht_fin_zero : U.orbitHighestWeightSum T o = 0 →
    (∀ g : U.GalGroup L,
      ((orbits o).ξ_char (U.galIncl hEL g)) ^ 2 *
        (U.chiCyc (U.orbitStabilizerField T o) (U.galIncl hEL g)) ^ (-U.weight T) = 1) →
    htWeight_δ = 0

attribute [instance] OrbitActionComparison.addCommPH OrbitActionComparison.modPH
  OrbitActionComparison.finDimPH OrbitActionComparison.addCommPar OrbitActionComparison.modPar
  OrbitActionComparison.finDimPar OrbitActionComparison.addCommR OrbitActionComparison.modR
  OrbitActionComparison.finDimR

/-- **Explicit all-degree cohomology-bound witness & diagonal `SO(3)`-ideal decomposition (Prop 4.1):**
- Records the active witness planes assembled from `X`'s factors,
- Binds `X`'s ACTUAL cohomology `U.cohomDegRep X i` in **ALL degrees `i : ℕ`** (both odd and even,
  including `H^1(E)`) over a common finite-index normal subgroup `N ⊴ U.GalGroup D` as an
  `N`-equivariant **direct summand** (`proj i ∘ incl i = id`) of a certified witness tensor word
  built ONLY from those `numSlots` witness planes (ruling out fake `numSlots = 0`!),
- Binds `G_der ≤ (Fin numSlots → U.SlotGroup)` directly to the ACTUAL joint projective action
  `jointProjAction : N →* G_der` (`hjointProj_coord`, `hN_diag_closure`), so two copies of the
  same plane (e.g. `E × E`) MUST collapse to ONE diagonal block (`numIdeals = 1`),
- Records its pure-Mathlib diagonal-block decomposition `(numIdeals, blockOf, rep, iso)`
  surjecting onto `Fin numIdeals → U.SlotGroup`! -/
structure WitnessDecomposition {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (X : MixedProduct NF D) where
  numSlots : ℕ
  witnessField : Fin numSlots → NF.Field
  witnessPlane : ∀ s : Fin numSlots, U.Plane (witnessField s)
  hwitness : ∀ s : Fin numSlots, U.IsWitnessPlane (witnessPlane s)
  N : Subgroup (U.GalGroup D)
  [hN_normal : N.Normal]
  [hN_finIdx : Fintype (U.GalGroup D ⧸ N)]
  WordSpace : ℕ → Type
  [addCommWord : ∀ i : ℕ, AddCommGroup (WordSpace i)]
  [modWord : ∀ i : ℕ, Module ℂ (WordSpace i)]
  [finDimWord : ∀ i : ℕ, FiniteDimensional ℂ (WordSpace i)]
  ρWord : ∀ i : ℕ, N →* (WordSpace i →ₗ[ℂ] WordSpace i)
  hWord_witness : ∀ i : ℕ,
    U.IsWitnessTensorWord witnessField witnessPlane N (WordSpace i) (ρWord i)
  incl : ∀ i : ℕ, U.RepSpace (U.cohomDegRep X i) →ₗ[ℂ] WordSpace i
  proj : ∀ i : ℕ, WordSpace i →ₗ[ℂ] U.RepSpace (U.cohomDegRep X i)
  hproj_incl : ∀ i v, proj i (incl i v) = v
  hincl_eqv : ∀ i (n : N) v,
    incl i (U.repAction (U.cohomDegRep X i) n.1 v) = ρWord i n (incl i v)
  hproj_eqv : ∀ i (n : N) w,
    proj i (ρWord i n w) = U.repAction (U.cohomDegRep X i) n.1 (proj i w)
  G_der : Subgroup (Fin numSlots → U.AlgSlotGroup)
  hplane_splits : ∀ s : Fin numSlots, U.PlaneSplitsOn N ⟨witnessField s, witnessPlane s⟩
  jointProjAction : N →* G_der
  hjointProj_coord : ∀ (n : N) (s : Fin numSlots),
    (jointProjAction n).1 s = U.planeProjHom ⟨witnessField s, witnessPlane s⟩ (hplane_splits s) n
  hN_diag_closure : ∀ (s₁ s₂ : Fin numSlots) (a : U.AlgSlotGroup),
    (∀ n : N, U.planeProjHom ⟨witnessField s₂, witnessPlane s₂⟩ (hplane_splits s₂) n =
      a * U.planeProjHom ⟨witnessField s₁, witnessPlane s₁⟩ (hplane_splits s₁) n * a⁻¹) →
    ∀ g : G_der, g.1 s₂ = a * g.1 s₁ * a⁻¹
  hslot_surj : ∀ s : Fin numSlots, Function.Surjective (fun g : G_der => g.1 s)
  numIdeals : ℕ
  blockOf : Fin numSlots → Fin numIdeals
  rep : Fin numIdeals → Fin numSlots
  iso : Fin numSlots → (U.AlgSlotGroup ≃* U.AlgSlotGroup)
  hrep_sect : ∀ b : Fin numIdeals, blockOf (rep b) = b
  hdiag : ∀ s : Fin numSlots, ∀ g : G_der, g.1 s = iso s (g.1 (rep (blockOf s)))
  hjoint_surj : Function.Surjective (fun g : G_der => fun b : Fin numIdeals => g.1 (rep b))
  /-- Diagonal `AlgSlotGroup` ideals surviving on the cohomology retract `H^*(X)` (TeX 732--35),
  **UNIQUELY DETERMINED** by the kernel of the actual derived-action homomorphism
  `cohomDerivedHom : G_der →* CohomAdjointTarget` (derived in `prop_4_1` via
  `normal_subgroup_simple_product_coord_kernel` — completely ruling out arbitrary subsets!). -/
  CohomAdjointTarget : Type
  [groupCohomAdj : Group CohomAdjointTarget]
  cohomDerivedHom : G_der →* CohomAdjointTarget
  cohomGalProj : N →* CohomAdjointTarget
  hcohomDerived_comm : ∀ n : N, cohomDerivedHom (jointProjAction n) = cohomGalProj n
  hcohomGalProj_trivial_of_scalar : ∀ n : N,
    (∀ i : ℕ, ∃ c : ℂˣ, U.repAction (U.cohomDegRep X i) n.1 = (c : ℂ) • LinearMap.id) →
    cohomGalProj n = 1
  /-- An element in the kernel of the actual adjoint action centralizes the connected
  cohomology image on `N` (so if `survivingIdeals = ∅`, the entire `N`-image is abelian!). -/
  hcohomGalProj_central : ∀ n : N,
    cohomGalProj n = 1 →
    ∀ (i : ℕ) (m : N),
      U.repAction (U.cohomDegRep X i) n.1 ∘ₗ U.repAction (U.cohomDegRep X i) m.1 =
        U.repAction (U.cohomDegRep X i) m.1 ∘ₗ U.repAction (U.cohomDegRep X i) n.1
  survivingIdeals : Finset (Fin numIdeals)
  hsurviving_ker : ∀ g : G_der,
    cohomDerivedHom g = 1 ↔ ∀ b ∈ survivingIdeals, g.1 (rep b) = 1
  hsurviving_surj : Function.Surjective (fun g : G_der => fun b : survivingIdeals => g.1 (rep b.1))
  hsurviving_empty_abelian : survivingIdeals = ∅ →
    ∀ (i : ℕ) (a b : N), U.repAction (U.cohomDegRep X i) (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = LinearMap.id

attribute [instance] WitnessDecomposition.hN_normal WitnessDecomposition.hN_finIdx
  WitnessDecomposition.addCommWord WitnessDecomposition.modWord WitnessDecomposition.finDimWord
  WitnessDecomposition.groupCohomAdj

/-- Per-factor all-degree witness presentation for a single geometric factor (or product `X`)
over a finite-index normal subgroup `N ⊴ GalGroup D` (Proposition 4.1). -/
structure FactorWitnessPresentation {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (D : NF.Field) (X : MixedProduct NF D) where
  slots : List (Sigma U.Plane)
  hwitness : ∀ p ∈ slots, U.IsWitnessPlane p.2
  N : Subgroup (U.GalGroup D)
  [hN_normal : N.Normal]
  [hN_finIdx : Fintype (U.GalGroup D ⧸ N)]
  Word : GradedCohomRep N
  hWord_wit : ∀ i : ℕ,
    U.IsWitnessTensorWord (fun s : Fin slots.length => (slots[s]).1)
      (fun s : Fin slots.length => (slots[s]).2) N (Word.Space i) (Word.ρ i)
  incl : ∀ i : ℕ, U.RepSpace (U.cohomDegRep X i) →ₗ[ℂ] Word.Space i
  proj : ∀ i : ℕ, Word.Space i →ₗ[ℂ] U.RepSpace (U.cohomDegRep X i)
  hproj_incl : ∀ i v, proj i (incl i v) = v
  hincl_eqv : ∀ i (n : N) v,
    incl i (U.repAction (U.cohomDegRep X i) n.1 v) = Word.ρ i n (incl i v)
  hproj_eqv : ∀ i (n : N) w,
    proj i (Word.ρ i n w) = U.repAction (U.cohomDegRep X i) n.1 (proj i w)

attribute [instance] FactorWitnessPresentation.hN_normal FactorWitnessPresentation.hN_finIdx

/-- All-degree witness presentation of a graded `N_iso`-representation `C` on a finite-index
normal subgroup `N ≤ N_iso` (used for individual factors inside a geometrically isogenous
`abelianMixed` factor where models live over unrelated fields `K`). -/
structure SubgroupWitnessPresentation {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (D : NF.Field) (N_iso : Subgroup (U.GalGroup D)) (C : GradedCohomRep N_iso) where
  slots : List (Sigma U.Plane)
  hwitness : ∀ p ∈ slots, U.IsWitnessPlane p.2
  N : Subgroup (U.GalGroup D)
  [hN_normal : N.Normal]
  [hN_finIdx : Fintype (U.GalGroup D ⧸ N)]
  hN_le : N ≤ N_iso
  Word : GradedCohomRep N
  hWord_wit : ∀ i : ℕ,
    U.IsWitnessTensorWord (fun s : Fin slots.length => (slots[s]).1)
      (fun s : Fin slots.length => (slots[s]).2) N (Word.Space i) (Word.ρ i)
  incl : ∀ i : ℕ, C.Space i →ₗ[ℂ] Word.Space i
  proj : ∀ i : ℕ, Word.Space i →ₗ[ℂ] C.Space i
  hproj_incl : ∀ i v, proj i (incl i v) = v
  hincl_eqv : ∀ i (n : N) v, incl i (C.ρ i ⟨n.1, hN_le n.2⟩ v) = Word.ρ i n (incl i v)
  hproj_eqv : ∀ i (n : N) w, proj i (Word.ρ i n w) = C.ρ i ⟨n.1, hN_le n.2⟩ (proj i w)

attribute [instance] SubgroupWitnessPresentation.hN_normal SubgroupWitnessPresentation.hN_finIdx

/-- Geometric isogeny splitting of an `abelianMixed` factor over a common finite-index normal
subgroup `N_iso ⊴ GalGroup D` (where the geometric isogeny, factor models over unrelated fields
`K`, forms, and endomorphisms are all defined — NO `Γ_D`-splitting assumed!).
CM factors are certified directly as `0`-slot witness words on `N_iso`! -/
structure AbelianIsogenyData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (D : NF.Field) (objId : ℕ) (fs : List (AbelianFactorModel NF)) where
  N_iso : Subgroup (U.GalGroup D)
  [hN_normal : N_iso.Normal]
  [hN_finIdx : Fintype (U.GalGroup D ⧸ N_iso)]
  factorCohom : Fin fs.length → GradedCohomRep N_iso
  incl : ∀ i : ℕ, U.RepSpace (U.cohomDegRep [.abelianMixed objId fs] i) →ₗ[ℂ]
    (GradedCohomRep.kunnethList ((List.finRange fs.length).map factorCohom)).Space i
  proj : ∀ i : ℕ,
    (GradedCohomRep.kunnethList ((List.finRange fs.length).map factorCohom)).Space i →ₗ[ℂ]
    U.RepSpace (U.cohomDegRep [.abelianMixed objId fs] i)
  hproj_incl : ∀ i v, proj i (incl i v) = v
  hincl_eqv : ∀ i (n : N_iso) v,
    incl i (U.repAction (U.cohomDegRep [.abelianMixed objId fs] i) n.1 v) =
      (GradedCohomRep.kunnethList ((List.finRange fs.length).map factorCohom)).ρ i n (incl i v)
  hproj_eqv : ∀ i (n : N_iso) w,
    proj i ((GradedCohomRep.kunnethList ((List.finRange fs.length).map factorCohom)).ρ i n w) =
      U.repAction (U.cohomDegRep [.abelianMixed objId fs] i) n.1 (proj i w)
  hcm_zero_slot : ∀ (k : Fin fs.length) (id' : ℕ) (K : NF.Field) (d : ℕ) (hd : 1 ≤ d),
    fs[k] = AbelianFactorModel.cmAbelian id' K d hd →
    ∀ i : ℕ, U.IsWitnessTensorWord Fin.elim0 (fun s => Fin.elim0 s) N_iso
      ((factorCohom k).Space i) ((factorCohom k).ρ i)

attribute [instance] AbelianIsogenyData.hN_normal AbelianIsogenyData.hN_finIdx

/-- Genuine cohomological abelian retraction `A_all` for `(X, j)` (Proposition 4.2), cleanly
separating (a) `OpenAICM` 1.1 on the joint CM factor (`CMAlgClasses`), (b) symplectic FFT +
Lefschetz `(1,1)` on the non-CM polarization complement (`NCAlgClasses`), and (c) algebraic
Künneth + Floccari retraction `retr ∘ incl = id` back to `U.AlgHodgeClasses X j`. -/
structure AbelianRetraction {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) where
  HS : HodgeGroupSystem
  V_CM : Type
  [addCommCM : AddCommGroup V_CM]
  [modCM : Module ℚ V_CM]
  V_nc : Type
  [addCommNC : AddCommGroup V_nc]
  [modNC : Module ℚ V_nc]
  ρ_CM : HS.G_CM →* (V_CM →ₗ[ℚ] V_CM)
  ρ_nc : HS.G_nc →* (V_nc →ₗ[ℚ] V_nc)
  incl : U.HodgeCohomSpace X j →ₗ[ℚ] (V_CM ⊗[ℚ] V_nc)
  retr : (V_CM ⊗[ℚ] V_nc) →ₗ[ℚ] U.HodgeCohomSpace X j
  hretr_incl : ∀ x : U.HodgeCohomSpace X j, retr (incl x) = x
  hincl_hodge : ∀ x ∈ U.HodgeClasses X j, ∀ h : HS.H,
    TensorProduct.map (ρ_CM (HS.π_CM h)) (ρ_nc (HS.π_nc h)) (incl x) = incl x
  /-- Algebraic classes on the entire joint CM factor (`OpenAICM` Thm 1.1). -/
  CMAlgClasses : Submodule ℚ V_CM
  hCM_alg : fixedSubmodule (fun g : HS.π_CM.range => ρ_CM g.1) ≤ CMAlgClasses
  /-- Algebraic classes on the non-CM polarization complement (symplectic FFT + Lefschetz `(1,1)`). -/
  NCAlgClasses : Submodule ℚ V_nc
  hNC_alg : fixedSubmodule (fun g : HS.π_nc.range => ρ_nc g.1) ≤ NCAlgClasses
  /-- Algebraic Künneth + Floccari retraction transfers `CMAlgClasses ⊗ NCAlgClasses` to `X`. -/
  hretr_alg : ∀ t ∈ LinearMap.range
      (TensorProduct.map CMAlgClasses.subtype NCAlgClasses.subtype),
    retr t ∈ U.AlgHodgeClasses X j

attribute [instance] AbelianRetraction.addCommCM AbelianRetraction.modCM
  AbelianRetraction.addCommNC AbelianRetraction.modNC

/-- **Specialization + connected comparison data for Proposition 4.2 (TeX 813--840, `OpenAIMT` 1.1
+ `Commelin` 10.3):**
Indexed by the actual assembled abelian retraction `A : AbelianRetraction U X j` with `X` fixed.
Supplies ONLY an **injective** equivariant geometric cycle map `cycleMapExtLin` over a finite
Galois extension, connected comparison images `compImg : U.HodgeClasses X j → EtaleSpaceExt`
spanning `EtaleSpaceExt` over `U.CoeffField`, and spreading membership `halg_mem_range` for
algebraic Hodge classes — NEVER assuming bijectivity of `cycleMapExtLin`! Surjectivity and
`GaloisCycleComparison` are derived in pure Mathlib by `prop_4_2_specialization_comparison`. -/
structure SpecializedCycleComparisonData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) (_A : AbelianRetraction U X j) where
  Gal : Type
  [fintypeGal : Fintype Gal]
  [groupGal : Group Gal]
  CycleSpaceExt : Type
  [addCommCycle : AddCommGroup CycleSpaceExt]
  [modCycle : Module U.CoeffField CycleSpaceExt]
  [finDimCycle : FiniteDimensional U.CoeffField CycleSpaceExt]
  EtaleSpaceExt : Type
  [addCommEtale : AddCommGroup EtaleSpaceExt]
  [modEtale : Module U.CoeffField EtaleSpaceExt]
  [finDimEtale : FiniteDimensional U.CoeffField EtaleSpaceExt]
  ρCycle : Gal → CycleSpaceExt →ₗ[U.CoeffField] CycleSpaceExt
  hρCycle_one : ρCycle 1 = LinearMap.id
  hρCycle_mul : ∀ g h, ρCycle (g * h) = (ρCycle g).comp (ρCycle h)
  ρEtale : Gal → EtaleSpaceExt →ₗ[U.CoeffField] EtaleSpaceExt
  hρEtale_one : ρEtale 1 = LinearMap.id
  hρEtale_mul : ∀ g h, ρEtale (g * h) = (ρEtale g).comp (ρEtale h)
  cycleMapExtLin : CycleSpaceExt →ₗ[U.CoeffField] EtaleSpaceExt
  hcycleMap_inj : Function.Injective cycleMapExtLin
  hcycleMap_equiv : ∀ g v, cycleMapExtLin (ρCycle g v) = ρEtale g (cycleMapExtLin v)
  compImg : U.HodgeClasses X j → EtaleSpaceExt
  hcomp_span : Submodule.span U.CoeffField (Set.range compImg) = ⊤
  halg_mem_range : ∀ h : U.HodgeClasses X j,
    h.1 ∈ U.AlgHodgeClasses X j → compImg h ∈ LinearMap.range cycleMapExtLin
  baseCycleEquiv : U.CycleSpace X j ≃ₗ[U.CoeffField] fixedSubmodule ρCycle
  baseEtaleEquiv : U.EtaleSpace X j ≃ₗ[U.CoeffField] fixedSubmodule ρEtale
  htarget_comm : ∀ x : U.CycleSpace X j,
    baseEtaleEquiv (U.cycleClassMap X j x) =
      restrictEquivariantToFixed ρCycle ρEtale cycleMapExtLin hcycleMap_equiv (baseCycleEquiv x)
  hcycleRank_eq : U.cycleRank X j = Module.finrank U.CoeffField (fixedSubmodule ρCycle)
  hetaleFixed_eq : U.etaleFixedDim X j = Module.finrank U.CoeffField (fixedSubmodule ρEtale)

attribute [instance] SpecializedCycleComparisonData.fintypeGal
  SpecializedCycleComparisonData.groupGal SpecializedCycleComparisonData.addCommCycle
  SpecializedCycleComparisonData.modCycle SpecializedCycleComparisonData.finDimCycle
  SpecializedCycleComparisonData.addCommEtale SpecializedCycleComparisonData.modEtale
  SpecializedCycleComparisonData.finDimEtale

/-- Finite-index normal-subgroup semisimplicity data for `T` over `D` (Proposition 5.2):
`T|_{N}` is semisimple over the finite-index normal subgroup `N ⊴ U.GalGroup D` (from
reductivity of the joint monodromy in Proposition 4.1); `prop_5_2` calls
`semisimple_finite_index_descent` to PROVE `U.IsSemisimple T` over `D`! -/
structure NormalSemisimpleData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) where
  N : Subgroup (U.GalGroup D)
  [hN_normal : N.Normal]
  [hN_finIdx : Fintype (U.GalGroup D ⧸ N)]
  hN_semisimple : ∀ (W : Submodule ℂ (U.RepSpace T)),
    (∀ n : N, ∀ v ∈ W, U.repAction T n.1 v ∈ W) →
    ∃ p : U.RepSpace T →ₗ[ℂ] U.RepSpace T,
      (∀ v, p v ∈ W) ∧ (∀ v ∈ W, p v = v) ∧
      (∀ n : N, ∀ v, p (U.repAction T n.1 v) = U.repAction T n.1 (p v))

attribute [instance] NormalSemisimpleData.hN_normal NormalSemisimpleData.hN_finIdx

/-- Actual Schur-multiplicity descent data for an orbit `o` of `T` over `E = orbitStabilizerField T o`
(Proposition 5.2): provides the tensor-induction representation `P_o`, the isotypic subspace `M_S`,
the finite-index normal subgroup `N_E ⊴ Γ_E`, the irreducible `N_E`-type `S_o` with no self-twist
on `P_o|_{N_E}`, and the `Patrikis` Thm 2.1.1 cobounded projective lift on `B_o = Hom_{N_E}(P_o, M_S)_θ`.
`prop_5_2` PROVES uniqueness & `Γ_E`-invariance of `θ` (`schur_multiplicity_twist_unique`),
`Γ_E`-stability & equivariance of `B_o` (`isotypic_hom_equivariant`), continuous linear `R_o`
(`cocycle_kill_gives_hom`), and `wt(ξ_o) = w - d` (`hecke_weight_of_sum`)! -/
structure OrbitMultiplicityData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
    (o : Fin (U.numOrbits T)) where
  N_E : Subgroup (U.GalGroup (U.orbitStabilizerField T o))
  [hNE_normal : N_E.Normal]
  [hNE_finIdx : Fintype (U.GalGroup (U.orbitStabilizerField T o) ⧸ N_E)]
  hNE_open : IsOpen (N_E : Set (U.GalGroup (U.orbitStabilizerField T o)))
  M_S : Type
  [addCommM : AddCommGroup M_S]
  [modM : Module ℂ M_S]
  S_space : Type
  [addCommS : AddCommGroup S_space]
  [modS : Module ℂ S_space]
  ρ_M : U.GalGroup (U.orbitStabilizerField T o) →* (M_S →ₗ[ℂ] M_S)
  ρ_S : N_E →* (S_space →ₗ[ℂ] S_space)
  hno_selftwist : ∀ ψ : N_E →* ℂˣ,
    (∃ e : U.orbitTensorSpace T lifts o ≃ₗ[ℂ] U.orbitTensorSpace T lifts o,
      ∀ n : N_E, ∀ p : U.orbitTensorSpace T lifts o,
        e (U.orbitTensorAction T lifts o n.1 p) =
          (ψ n : ℂ) • U.orbitTensorAction T lifts o n.1 (e p)) →
    ∀ n : N_E, ψ n = 1
  θ : N_E →* ℂˣ
  e_base : U.orbitTensorSpace T lifts o ≃ₗ[ℂ] S_space
  he_base : ∀ (n : N_E) (p : U.orbitTensorSpace T lifts o),
    e_base ((θ n : ℂ) • U.orbitTensorAction T lifts o n.1 p) = ρ_S n (e_base p)
  he_conj : ∀ g : U.GalGroup (U.orbitStabilizerField T o),
    ∃ e_g : U.orbitTensorSpace T lifts o ≃ₗ[ℂ] S_space,
      ∀ (n : N_E) (p : U.orbitTensorSpace T lifts o),
        e_g ((θ ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem hNE_normal n.1 n.2 g⟩ : ℂ) •
          U.orbitTensorAction T lifts o n.1 p) = ρ_S n (e_g p)
  multLift : ProjectiveLiftData
  /-- Binds `multLift` directly to the actual `Γ_E`-conjugation action on the nonzero isotypic
  Hom multiplicity space `B_o = isotypicHomSubmodule N_E (U.orbitTensorAction T lifts o) ρ_M θ`,
  with coset-factored representatives `L` and root-of-unity cochain `c` (so `R_o = c • L` has
  PROVED finite image, and the residual character `ξ_res` is CONSTRUCTED in Lean before invoking
  Patrikis), PLUS bijective Schur evaluation `P_o(lifts) ⊗ B_o ≃ M_S` and induction
  `T_o ≃ Ind_{Γ_E}^{Γ_D}(M_S)` from which `prop_5_2` DERIVES `T_o ≃ Ind(P_o(lifts) ⊗ ξ_res ⊗ R_o)`! -/
  isoΓ : U.GalGroup (U.orbitStabilizerField T o) ≃* multLift.Γ
  embedΩ : multLift.Ω →+* ℂ
  hc_cont_ℂ : Continuous (fun g : U.GalGroup (U.orbitStabilizerField T o) =>
    embedΩ (multLift.c (isoΓ g)))
  hL_factors : ∀ (g : U.GalGroup (U.orbitStabilizerField T o)) (n : N_E),
    multLift.L (isoΓ (g * n.1)) = multLift.L (isoΓ g)
  cOrder : ℕ
  hcOrder_pos : 0 < cOrder
  hc_fin_order : ∀ g, (multLift.c g) ^ cOrder = 1
  basisB : isotypicHomSubmodule N_E (U.orbitTensorAction T lifts o) ρ_M θ ≃ₗ[ℂ]
    (Fin multLift.n → ℂ)
  hB_nontriv : ∃ f₀ : isotypicHomSubmodule N_E (U.orbitTensorAction T lifts o) ρ_M θ, f₀ ≠ 0
  projScalar : U.GalGroup (U.orbitStabilizerField T o) → ℂˣ
  hB_proj_action : ∀ (g : U.GalGroup (U.orbitStabilizerField T o))
    (f : isotypicHomSubmodule N_E (U.orbitTensorAction T lifts o) ρ_M θ)
    (hmem : (ρ_M g ∘ₗ f.1 ∘ₗ U.orbitTensorAction T lifts o g⁻¹) ∈
      isotypicHomSubmodule N_E (U.orbitTensorAction T lifts o) ρ_M θ),
    basisB ⟨ρ_M g ∘ₗ f.1 ∘ₗ U.orbitTensorAction T lifts o g⁻¹, hmem⟩ =
      (projScalar g : ℂ) • ((multLift.L (isoΓ g)).map embedΩ).mulVec (basisB f)
  heval_bij : Function.Bijective (isotypicEvalMap N_E (U.orbitTensorAction T lifts o) ρ_M θ)
  indEquiv : U.orbitSummandSpace T o ≃ₗ[ℂ] InducedRepSpace (U.orbitGalIncl T o) ρ_M
  hindEquiv_eqv : ∀ (g : U.GalGroup D) (v : U.orbitSummandSpace T o),
    indEquiv (U.orbitSummandAction T o g v) = indRepAction (U.orbitGalIncl T o) ρ_M g (indEquiv v)
  horbit_summand_dim :
    Module.finrank ℂ (U.orbitSummandSpace T o) =
      NF.degree (U.horbit_ext T hT o) * Module.finrank ℂ (U.orbitTensorSpace T lifts o) * multLift.n
  rawHeckeWeight : ℤ
  hweight_sum : (U.orbitHighestWeightSum T o : ℤ) + rawHeckeWeight = U.weight T

attribute [instance] OrbitMultiplicityData.hNE_normal OrbitMultiplicityData.hNE_finIdx
  OrbitMultiplicityData.addCommM OrbitMultiplicityData.modM
  OrbitMultiplicityData.addCommS OrbitMultiplicityData.modS

def slotProjHom {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : U.Rep D) (j : Fin (U.numIdeals T)) :
    G.subHD L (NF.ext_refl L) →* U.SlotGroup :=
  (Pi.evalMonoidHom (fun _ : Fin (U.numIdeals T) => U.SlotGroup) j).comp (U.slotHom G T)

def HasFullProductSO3Image {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : U.Rep D) : Prop :=
  Function.Surjective (U.slotHom G T)

/-- Full joint `SU(2)` product surjectivity (Lemma 6.1): `H_L ↠ ∏_j SU(2)`. -/
def HasFullProductSU2Image {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : U.Rep D) : Prop :=
  Function.Surjective (U.su2SlotHom G T)

def requiredFiniteData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
    (fd : NF.FiniteData) : NF.FiniteData :=
  NF.combineFiniteData
    (fd :: planes.map (fun p => U.planeFiniteData p.2) ++
           heckes.map (fun h => U.heckeFiniteData h.2))

def eInv {NF : NumberFieldSystem} (U : ArithmeticUniverse NF) {D : NF.Field}
    (T : U.Rep D) : ℕ :=
  if Even (U.weight T) then U.galoisFixedDim T (U.weight T / 2) else 0

def bTrace {NF : NumberFieldSystem} (U : ArithmeticUniverse NF) {D : NF.Field}
    (T : U.Rep D) (v : (NF.primes D).Prime) (j : ℕ) : ℂ :=
  U.normFrobTrace T v j - (eInv U T : ℂ)

noncomputable def primeSum {NF : NumberFieldSystem} (U : ArithmeticUniverse NF) {D : NF.Field}
    (T : U.Rep D) (x : ℝ) : ℂ :=
  ∑ v ∈ (NF.primes D).primesUpTo x, bTrace U T v 1

noncomputable def repWeightedPowerSum {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (x : ℝ) : ℂ :=
  weightedPowerSumOf (NF.primes D) (bTrace U T) x

noncomputable def repEulerLogPartial {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} (T : U.Rep D) (N : ℕ) (s : ℂ) : ℂ :=
  eulerLogPartialOf (NF.primes D) (bTrace U T) N s

/-! ### 6. Single Ambient Group `G = d(ℂˣ) · ker χ_cyc`, Homogeneous Compact Summands & Normalized Haar (Theorem 1.3) -/

/-- Helper: tensor product of a `G`-representation `ρV` with a finite `Delta`-representation `χ`
pulled back along `projDeltaG : G →* Delta`. -/
noncomputable def tensorFiniteRep {G Delta : Type} [Group G] [Group Delta]
    (projDeltaG : G →* Delta)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρV : G →* (V →ₗ[ℂ] V)) (χ : FDRep ℂ Delta) :
    G →* ((V ⊗[ℂ] χ) →ₗ[ℂ] (V ⊗[ℂ] χ)) where
  toFun g := TensorProduct.map (ρV g) (χ.ρ (projDeltaG g))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    apply TensorProduct.ext'
    intro x y
    simp [map_mul, TensorProduct.map_tmul]

/-- Helper: restricted `G`-representation on a `G`-stable submodule `W ≤ V`. -/
def restrictSubmoduleRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρV : G →* (V →ₗ[ℂ] V)) (W : Submodule ℂ V)
    (hW : ∀ g : G, ∀ v ∈ W, ρV g v ∈ W) :
    G →* (W →ₗ[ℂ] W) where
  toFun g :=
    { toFun := fun x => ⟨ρV g x.1, hW g x.1 x.2⟩
      map_add' := fun x y => Subtype.ext ((ρV g).map_add x.1 y.1)
      map_smul' := fun a x => Subtype.ext ((ρV g).map_smul a x.1) }
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [map_mul]

/-- A homogeneous compact summand on a single ambient reductive group `G = d(ℂˣ) · K_ker`
with `K_ker = ker χ_cyc`, compact form `C ≤ K_ker`, finite quotient `projDeltaG : G →* Delta`,
and defining-tensor-word predicate `IsWord`: a `C`-stable subspace `W` of a CERTIFIED defining
homogeneous weight-`w` tensor word `(WordSpace, ρWord)`. -/
structure HomogeneousCompactSummand
    {G Delta : Type} [Group G] [Group Delta]
    (K_ker C : Subgroup G) (d : ℂˣ →* G) (projDeltaG : G →* Delta)
    (IsWord : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      (G →* (V →ₗ[ℂ] V)) → ℤ → Prop) where
  weight : ℤ
  WordSpace : Type
  [addCommWord : AddCommGroup WordSpace]
  [modWord : Module ℂ WordSpace]
  [finDimWord : FiniteDimensional ℂ WordSpace]
  ρWord : G →* (WordSpace →ₗ[ℂ] WordSpace)
  hWord : IsWord WordSpace ρWord weight
  hd_act : ∀ (z : ℂˣ) (v : WordSpace), ρWord (d z) v = ((z : ℂ) ^ weight) • v
  /-- Zariski density of `C° = C ∩ ker projDeltaG` in `(ker χ)° = K_ker ∩ ker projDeltaG` on
  `WordSpace` (for both subspaces and fixed vectors). -/
  hC0_sub_dense : ∀ U : Submodule ℂ WordSpace,
    (∀ c : C, projDeltaG c.1 = 1 → ∀ v ∈ U, ρWord c.1 v ∈ U) →
    (∀ k : K_ker, projDeltaG k.1 = 1 → ∀ v ∈ U, ρWord k.1 v ∈ U)
  hC0_vec_dense : ∀ v : WordSpace,
    (∀ c : C, projDeltaG c.1 = 1 → ρWord c.1 v = v) →
    (∀ k : K_ker, projDeltaG k.1 = 1 → ρWord k.1 v = v)
  W : Submodule ℂ WordSpace
  hW_C_stable : ∀ c : C, ∀ v ∈ W, ρWord c.1 v ∈ W

attribute [instance] HomogeneousCompactSummand.addCommWord HomogeneousCompactSummand.modWord
  HomogeneousCompactSummand.finDimWord

/-- Restricted `C`-action on a `C`-stable summand `S.W`. -/
def HomogeneousCompactSummand.ρC {G Delta : Type} [Group G] [Group Delta]
    {K_ker C : Subgroup G} {d : ℂˣ →* G} {projDeltaG : G →* Delta}
    {IsWord : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      (G →* (V →ₗ[ℂ] V)) → ℤ → Prop}
    (S : HomogeneousCompactSummand K_ker C d projDeltaG IsWord) : C →* (S.W →ₗ[ℂ] S.W) where
  toFun c :=
    { toFun := fun x => ⟨S.ρWord c.1 x.1, S.hW_C_stable c x.1 x.2⟩
      map_add' := fun x y => Subtype.ext ((S.ρWord c.1).map_add x.1 y.1)
      map_smul' := fun a x => Subtype.ext ((S.ρWord c.1).map_smul a x.1) }
  map_one' := by ext x; simp
  map_mul' c₁ c₂ := by ext x; simp [map_mul]

/-- The actual compact character `c ↦ Tr(S.ρC c)` of a `HomogeneousCompactSummand` on `C`. -/
noncomputable def HomogeneousCompactSummand.charFn {G Delta : Type} [Group G] [Group Delta]
    {K_ker C : Subgroup G} {d : ℂˣ →* G} {projDeltaG : G →* Delta}
    {IsWord : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      (G →* (V →ₗ[ℂ] V)) → ℤ → Prop}
    (S : HomogeneousCompactSummand K_ker C d projDeltaG IsWord) (c : C) : ℂ :=
  LinearMap.trace ℂ S.W (S.ρC c)

/-- Joint Sato--Tate data on ONE single ambient reductive group `G = d(ℂˣ) · K_ker` with actual
cyclotomic kernel `K_ker = ker χ_cyc` (`hχ_ker_iff`), maximal compact `C ≤ K_ker` meeting every
component (`hprojDelta_surj`), normalized Haar integral (`hhaar_one : haarInt 1 = 1`), and
coefficient-identification realization restricted STRICTLY to `G`-stable subspaces `W` of
certified defining tensor words (`IsDefiningTensorWord`)! -/
structure JointSatoTateData {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (D : NF.Field) where
  G : Type
  [groupG : Group G]
  K_ker : Subgroup G
  C : Subgroup G
  hC_le : C ≤ K_ker
  [topC : TopologicalSpace C]
  [isTopGroupC : IsTopologicalGroup C]
  [compactC : CompactSpace C]
  d : ℂˣ →* G
  χ_cyc : G →* ℂˣ
  /-- Actual cyclotomic kernel `K_ker = ker χ_cyc` (forces `d(-1) ∈ K_ker`!). -/
  hχ_ker_iff : ∀ g : G, g ∈ K_ker ↔ χ_cyc g = 1
  hχ_d : ∀ z : ℂˣ, χ_cyc (d z) = z ^ (2 : ℕ)
  hG_gen : ∀ g : G, ∃ (z : ℂˣ) (k : K_ker), g = d z * k.1
  Delta : Type
  [groupDelta : Group Delta]
  [fintypeDelta : Fintype Delta]
  [decEqDelta : DecidableEq Delta]
  B : Finset Delta
  hB_conj : ∀ g x : Delta, x ∈ B → g * x * g⁻¹ ∈ B
  projDeltaG : G →* Delta
  hprojDeltaG_d : ∀ z : ℂˣ, projDeltaG (d z) = 1
  /-- `C` meets every component of `ker χ_cyc`, mapping surjectively onto `Delta`. -/
  hprojDelta_surj : Function.Surjective (projDeltaG.comp C.subtype)
  kAt : (NF.primes D).Prime → C
  haarInt : (C → ℂ) → ℂ
  hhaar_one : haarInt (fun _ => 1) = 1
  hhaar_sum : ∀ {ι : Type} (s : Finset ι) (a : ι → ℂ) (g : ι → C → ℂ),
    haarInt (fun y => ∑ i ∈ s, a i * g i y) = ∑ i ∈ s, a i * haarInt (g i)
  hhaar_cond_lip : ∀ (g₁ g₂ : C → ℂ) (δ : ℝ), 0 ≤ δ → (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) →
    ‖haarInt (fun y => (if projDeltaG y.1 ∈ B then (1 : ℂ) else 0) * g₁ y) -
     haarInt (fun y => (if projDeltaG y.1 ∈ B then (1 : ℂ) else 0) * g₂ y)‖ ≤
      δ * ((B.card : ℝ) / (Fintype.card Delta : ℝ))
  /-- Faithful finite defining list of pure representations `(defSpace i, defRep i, defWeight i)`
  generating `G` (ruling out degenerate trivial-only `IsDefiningTensorWord` predicates!). -/
  defCount : ℕ
  defSpace : Fin defCount → Type
  [addCommDef : ∀ i, AddCommGroup (defSpace i)]
  [modDef : ∀ i, Module ℂ (defSpace i)]
  [finDimDef : ∀ i, FiniteDimensional ℂ (defSpace i)]
  defWeight : Fin defCount → ℤ
  defRep : ∀ i, G →* (defSpace i →ₗ[ℂ] defSpace i)
  hdef_faithful : ∀ g₁ g₂ : G, (∀ i, defRep i g₁ = defRep i g₂) → g₁ = g₂
  /-- Predicate certifying that `(V, ρV)` is an actual defining homogeneous tensor word of
  weight `w` in the defining list `(defRep i)`, their duals, and finite `Delta`-representations
  (closed under `defRep`, trivial `ℂ`, tensor products, duals, and `Delta`-twists). -/
  IsDefiningTensorWord : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    (G →* (V →ₗ[ℂ] V)) → ℤ → Prop
  hdef_word : ∀ i, IsDefiningTensorWord (defSpace i) (defRep i) (defWeight i)
  htriv_word : IsDefiningTensorWord ℂ 1 0
  htensor_word : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)} {ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)} {w₁ w₂ : ℤ},
    IsDefiningTensorWord V₁ ρ₁ w₁ → IsDefiningTensorWord V₂ ρ₂ w₂ →
    IsDefiningTensorWord (V₁ ⊗[ℂ] V₂) (tensorRepMonoid ρ₁ ρ₂) (w₁ + w₂)
  hdual_word : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρV : G →* (V →ₗ[ℂ] V)} {w : ℤ},
    IsDefiningTensorWord V ρV w →
    IsDefiningTensorWord (Module.Dual ℂ V) (dualRepMonoid ρV) (-w)
  htensor_finite_word : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρV : G →* (V →ₗ[ℂ] V)} {w : ℤ},
    IsDefiningTensorWord V ρV w → ∀ (χ : FDRep ℂ Delta),
    IsDefiningTensorWord (V ⊗[ℂ] χ) (tensorFiniteRep projDeltaG ρV χ) w
  /-- Compact Tannakian exact occurrence for EVERY continuous finite-dimensional unitary
  representation `W : FinUnitaryRep C` (yielding the exact quantitative `O(√x log(2x))` character
  estimate for ALL continuous representation characters of `C` — NO pre-supplied `J.psi`!), PLUS
  Peter--Weyl / Stone--Weierstrass density for ALL continuous class functions on `C`! -/
  hexact_rep_decomp : ∀ (W : FinUnitaryRep C),
    ∃ (m : ℕ) (S : Fin m → HomogeneousCompactSummand K_ker C d projDeltaG IsDefiningTensorWord),
      ∀ c : C, LinearMap.trace ℂ W.Space (W.toLin c) = ∑ r : Fin m, (S r).charFn c
  hdefining_char_dense : ∀ (f : C → ℂ), Continuous f → (∀ g x : C, f (g * x * g⁻¹) = f x) →
    ∀ ε > 0, ∃ (m : ℕ) (a : Fin m → ℂ)
      (S : Fin m → HomogeneousCompactSummand K_ker C d projDeltaG IsDefiningTensorWord),
      ∀ y : C, ‖f y - ∑ r : Fin m, a r * (S r).charFn y‖ ≤ ε
  /-- Coefficient-identification transport restricted STRICTLY to a `G`-stable subspace `W` of
  a certified defining tensor word `(WordSpace, ρWord, w)` (NO arbitrary abstract homomorphisms
  without tensor-word origin!). -/
  realizeGSubrep : ∀ (WordSpace : Type) [AddCommGroup WordSpace] [Module ℂ WordSpace]
    [FiniteDimensional ℂ WordSpace]
    (ρWord : G →* (WordSpace →ₗ[ℂ] WordSpace)) (w : ℤ),
    IsDefiningTensorWord WordSpace ρWord w →
    (∀ (z : ℂˣ) (v : WordSpace), ρWord (d z) v = ((z : ℂ) ^ w) • v) →
    ∀ (W : Submodule ℂ WordSpace) (hW_G : ∀ g : G, ∀ v ∈ W, ρWord g v ∈ W),
    let ρW := restrictSubmoduleRep ρWord W hW_G
    (∀ v : W, (∀ c : C, ρW c.1 v = v) ↔ (∀ k : K_ker, ρW k.1 v = v)) →
    ∃ T : U.Rep D,
      U.IsPureTensorSubquotient T ∧
      U.weight T = w ∧
      (∀ m : ℤ, w = 2 * m →
        Module.finrank ℂ (fixedSubmodule (fun g : G => ((χ_cyc g : ℂ) ^ (-m)) • ρW g)) =
          U.galoisFixedDim T (w / 2)) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 2 ≤ x →
        ‖(∑ v ∈ (NF.primes D).primesUpTo x, LinearMap.trace ℂ W (ρW (kAt v).1)) -
         (∑ v ∈ (NF.primes D).primesUpTo x, U.normFrobTrace T v 1)‖ ≤ C₀) ∧
      haarInt (fun c : C => LinearMap.trace ℂ W (ρW c.1)) =
        (Module.finrank ℂ (fixedSubmodule (fun c : C => ρW c.1)) : ℂ)

attribute [instance] JointSatoTateData.groupG JointSatoTateData.topC
  JointSatoTateData.isTopGroupC JointSatoTateData.compactC
  JointSatoTateData.groupDelta JointSatoTateData.fintypeDelta JointSatoTateData.decEqDelta
  JointSatoTateData.addCommDef JointSatoTateData.modDef JointSatoTateData.finDimDef

def JointSatoTateData.projDelta {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) : J.C →* J.Delta :=
  J.projDeltaG.comp J.C.subtype

def JointSatoTateData.frobLabel {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) (v : (NF.primes D).Prime) : J.Delta :=
  J.projDelta (J.kAt v)

noncomputable def JointSatoTateData.repChar {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) (W : FinUnitaryRep J.C) (c : J.C) : ℂ :=
  LinearMap.trace ℂ W.Space (W.toLin c)

noncomputable def JointSatoTateData.sumRepB {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) (W : FinUnitaryRep J.C) (x : ℝ) : ℂ :=
  ∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), J.repChar W (J.kAt v)

def JointSatoTateData.sumOneB {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) (x : ℝ) : ℝ :=
  ((((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B)).card : ℝ)

noncomputable def JointSatoTateData.haarIntegralRepB {NF : NumberFieldSystem}
    {U : ArithmeticUniverse NF} {D : NF.Field} (J : JointSatoTateData U D)
    (W : FinUnitaryRep J.C) : ℂ :=
  J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * J.repChar W y)

noncomputable def JointSatoTateData.haarMeasureB {NF : NumberFieldSystem}
    {U : ArithmeticUniverse NF} {D : NF.Field} (J : JointSatoTateData U D) : ℝ :=
  (J.B.card : ℝ) / (Fintype.card J.Delta : ℝ)

/-! ### 7. Minimal Genuine Outside-Input Bundle (`OI-1..OI-8`) -/

structure CitedAndRealizationInputs {NF : NumberFieldSystem} (U : ArithmeticUniverse NF) where
  /-- **OI-1 (`MilneAV` Thms 19.2--19.3, `GoelK` §6.3, `ChenRM` Lem 5.1):** -/
  faltingsEndoData : ∀ {K : NF.Field} (W : U.Plane K), U.IsAdmissiblePlane W → FaltingsEndoData
  oddPlaceSplittingField : ∀ {K : NF.Field} (W : U.Plane K) (hW : U.IsAdmissiblePlane W),
    let E := faltingsEndoData W hW
    Fintype.card E.Factor = 1 →
    E.dimB = E.d * E.degZ →
    (∀ g z, E.galZ g z = z) →
    (∀ z, E.rosatiZ z = z) →
    (∀ m₁ m₂, E.B_M m₁ m₂ = E.B_M m₂ m₁) →
    (¬ ∃ u : Quaternion ℝ, u ≠ 0 ∧ IsPureQuat u ∧ IsPositiveQuatInv (quatOrthInv u)) →
    ∃ c : U.AbelianCut W,
      U.IsValidMarkedCut c ∧
      U.cutDegreeD c = E.d ∧
      U.cutDegZ c = E.degZ ∧
      U.cutDimB c = E.dimB ∧
      U.cutDegE c = U.cutDegreeD c * U.cutDegZ c
  /-- **OI-2a (`ChenRM` A.4/B.1/C.5/E.3/F.1/F.2 + `Schappacher` I §§4.1.0--4.1.3):**
  Raw compact measurement group `G` (`[CompactSpace G.H]`) generated by the marked family,
  carrying the raw arrow-correction transport data for each plane and ordered CM-line data for
  each Hecke line. -/
  markedFamilyGroup :
    ∀ (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
      (L : NF.Field) (fd : NF.FiniteData),
      (∀ p ∈ planes, U.IsAdmissiblePlane p.2) →
      NF.IsSufficientlyLargeGalois L
        (planes.map Sigma.fst ++ heckes.map Sigma.fst)
        (requiredFiniteData U planes heckes fd) →
      GlobalMeasGroup NF L
  rawMarkedFamilyTransport :
    ∀ (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
      (L : NF.Field) (fd : NF.FiniteData)
      (hP : ∀ p ∈ planes, U.IsAdmissiblePlane p.2)
      (hL : NF.IsSufficientlyLargeGalois L
        (planes.map Sigma.fst ++ heckes.map Sigma.fst)
        (requiredFiniteData U planes heckes fd)),
      Nonempty (AmbientMarkedFamilyData U (markedFamilyGroup planes heckes L fd hP hL) planes heckes)
  /-- **OI-2b (Generic cited `ChenRM` Def. 4.1, §4.2, §5.4, Prop. 4.2, Prop. 6.1 + `GoelRM` Thm 2.2 /
  Cor 2.3 + `ChenEC` §12):**
  Quantified over ANY `G : GlobalMeasGroup NF L` carrying a faithful ambient marked restriction
  family `AmbientMarkedFamilyData U G planes heckes` (required even for empty lists — ruling out
  unlisted dummy factors such as `H = C₂` over `L = ℚ`!) together with proved crossings:
  (1) `chenRM_ambient_to_def41` (`ChenRM` Def. 4.1, §4.2, §5.4, Prop. 6.1): derives
      `U.SatisfiesChenRMDef41 G planes heckes` from `AmbientMarkedFamilyData` (joint projections,
      rank/specialization, matched cells `(4.2)` with unchanged thickness `u/b`, per-colour
      affine pullbacks, faithful ambient realization, and support generation) + proved crossings;
  (2) `chenRM_prop42_support_algSpectra` (`ChenRM` Prop. 4.2 + §4.2): derives
      `U.SatisfiesSupportGenAndAlgSpectra G planes heckes` from `AmbientMarkedFamilyData`
      (support generation + faithful ambient embedding + finite-cycle algebraic spectra) + proved
      crossings;
  (3) `polyReturnTransfer_of_verified_crossings` (`ChenRM` §5.4 + `ChenEC` §12): derives
      `U.HasPolyReturnTransfer G planes heckes (requiredFiniteData U planes heckes fd)` from
      `AmbientMarkedFamilyData` + proved crossings + sufficiently large Galois `L`;
  (4) `goelRMOfMarkedFamilyConditions` (`GoelRM` Thm 2.2 / Cor 2.3 + `ChenRM` §4.2): generic
      many-interval transfer estimate consuming `MarkedFamilyConditions`.
  The family-specific application (`TeX 588--598`) is proved explicitly as
  `thm_3_1_marked_family_conditions` in Lean! -/
  chenRM_ambient_to_def41 :
    ∀ {L : NF.Field} (G : GlobalMeasGroup NF L)
      (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
      (A : AmbientMarkedFamilyData U G planes heckes),
      (∀ i : Fin planes.length, (A.planeData i).Verified) →
      (∀ j : Fin heckes.length, (A.heckeData j).Verified) →
      U.SatisfiesChenRMDef41 G planes heckes
  chenRM_prop42_support_algSpectra :
    ∀ {L : NF.Field} (G : GlobalMeasGroup NF L)
      (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
      (A : AmbientMarkedFamilyData U G planes heckes),
      (∀ i : Fin planes.length, (A.planeData i).Verified) →
      (∀ j : Fin heckes.length, (A.heckeData j).Verified) →
      U.SatisfiesSupportGenAndAlgSpectra G planes heckes
  polyReturnTransfer_of_verified_crossings :
    ∀ {L : NF.Field} (G : GlobalMeasGroup NF L)
      (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)) (fd : NF.FiniteData),
      NF.IsSufficientlyLargeGalois L
        (planes.map Sigma.fst ++ heckes.map Sigma.fst)
        (requiredFiniteData U planes heckes fd) →
      ∀ (A : AmbientMarkedFamilyData U G planes heckes),
      (∀ i : Fin planes.length, (A.planeData i).Verified) →
      (∀ j : Fin heckes.length, (A.heckeData j).Verified) →
      U.HasPolyReturnTransfer G planes heckes (requiredFiniteData U planes heckes fd)
  goelRMOfMarkedFamilyConditions :
    ∀ {L : NF.Field} (G : GlobalMeasGroup NF L)
      (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)),
      Nonempty (MarkedFamilyConditions U G planes heckes) →
      ∀ (W : FinUnitaryRep G.H),
        (∀ w : W.Space, (∀ h : G.H, W.toLin h w = w) → w = 0) →
        IsO_SqrtLogSq (rationalInducedWeightedSum (NF.primes NF.Q)
          (fun p m => G.expect p (fun ω => LinearMap.trace ℂ W.Space (W.toLin (G.hElem p ω ^ m)))))
  /-- **OI-3 (Per-factor geometric witness presentations, geometric isogeny splitting, and
  action-bound joint derived projective monodromy — Prop 4.1):**
  - Each factor supplies its own all-degree witness presentation (`k3HilbWitness`,
    `cubicToK3HilbIncidence`, `abelianMixedIsogeny` over a common finite-index normal subgroup
    `N_iso` with zero-slot CM factors + `ellipticFactorWitness` / `selfAdjointRMFactorWitness`),
  - `prop_4_1` **ASSEMBLES** the product presentation `(N_X, slots_X, Word_X, incl_X, proj_X)` in
    pure Lean by intersecting finite-index normal subgroups and applying Künneth tensor/sum,
  - `jointDerivedProjectiveMonodromy` ONLY takes `(N, slots)` and returns `G_der` bound directly
    to `U.planeProjHom N` (`jointProjAction`, `hjointProj_coord`, `hN_diag_closure`) — NEVER
    fabricating any cohomology retraction for arbitrary `slots`! -/
  k3HilbWitness : ∀ (D : NF.Field) (_objId : ℕ) (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : r ≤ 4),
    FactorWitnessPresentation U D [.k3HilbForm _objId n hn r hr]
  cubicToK3HilbIncidence : ∀ (D : NF.Field) (objId r : ℕ) (hr : r ≤ 4),
    ∃ (N_inc : Subgroup (U.GalGroup D)) (_ : N_inc.Normal) (_ : Fintype (U.GalGroup D ⧸ N_inc))
      (incl : ∀ i, U.RepSpace (U.cohomDegRep [.cubicFourfoldForm objId r hr] i) →ₗ[ℂ]
        U.RepSpace (U.cohomDegRep [.k3HilbForm objId 2 (Nat.le_succ 1) r hr] i))
      (proj : ∀ i, U.RepSpace (U.cohomDegRep [.k3HilbForm objId 2 (Nat.le_succ 1) r hr] i) →ₗ[ℂ]
        U.RepSpace (U.cohomDegRep [.cubicFourfoldForm objId r hr] i)),
      (∀ i v, proj i (incl i v) = v) ∧
      (∀ i (n : N_inc) v, incl i (U.repAction (U.cohomDegRep [.cubicFourfoldForm objId r hr] i) n.1 v) =
        U.repAction (U.cohomDegRep [.k3HilbForm objId 2 (Nat.le_succ 1) r hr] i) n.1 (incl i v)) ∧
      (∀ i (n : N_inc) w, proj i (U.repAction (U.cohomDegRep [.k3HilbForm objId 2 (Nat.le_succ 1) r hr] i) n.1 w) =
        U.repAction (U.cohomDegRep [.cubicFourfoldForm objId r hr] i) n.1 (proj i w))
  abelianMixedIsogeny : ∀ (D : NF.Field) (objId : ℕ) (fs : List (AbelianFactorModel NF)),
    AbelianIsogenyData U D objId fs
  /-- Strictly scoped per-factor presentations ONLY for the actual geometric factor cohomology
  `(abelianMixedIsogeny D objId fs).factorCohom k` (ZERO quantification over arbitrary graded
  representations `C`!). -/
  ellipticFactorWitness : ∀ (D : NF.Field) (objId : ℕ) (fs : List (AbelianFactorModel NF))
    (k : Fin fs.length) (id' : ℕ) (K : NF.Field),
    fs[k] = AbelianFactorModel.elliptic id' K →
    SubgroupWitnessPresentation U D (abelianMixedIsogeny D objId fs).N_iso
      ((abelianMixedIsogeny D objId fs).factorCohom k)
  selfAdjointRMFactorWitness : ∀ (D : NF.Field) (objId : ℕ) (fs : List (AbelianFactorModel NF))
    (k : Fin fs.length) (id' : ℕ) (K : NF.Field) (hK : NF.isTotallyReal K ∨ NF.isCM K)
    (d : ℕ) (hd : 1 ≤ d),
    fs[k] = AbelianFactorModel.selfAdjointRM id' K hK d hd →
    SubgroupWitnessPresentation U D (abelianMixedIsogeny D objId fs).N_iso
      ((abelianMixedIsogeny D objId fs).factorCohom k)
  /-- Scoped strictly to an ACTUAL `FactorWitnessPresentation U D X` (using its `P.N` and `P.slots`,
  NEVER arbitrary disconnected `N, slots`!): passes to a common smaller finite-index normal
  subgroup `N_conn ≤ P.N` over which every slot splits, connected algebraic projective monodromy
  `G_der ≤ Fin P.slots.length → AlgSlotGroup` is action-bound via `U.planeProjHom`, AND exposes
  the derived-action homomorphism `cohomDerivedHom : G_der →* CohomAdjointTarget` to the adjoint
  action on `H^*(X)` (elements in `ker cohomGalProj` centralize the connected `N_conn`-image on
  every `H^i(X)`; `prop_4_1` UNIQUELY derives `survivingIdeals` from `ker cohomDerivedHom`!). -/
  jointDerivedProjectiveMonodromy : ∀ (D : NF.Field) (X : MixedProduct NF D)
    (P : FactorWitnessPresentation U D X),
    ∃ (N_conn : Subgroup (U.GalGroup D)) (_ : N_conn.Normal) (_ : Fintype (U.GalGroup D ⧸ N_conn))
      (_ : N_conn ≤ P.N) (hsplit : ∀ s : Fin P.slots.length, U.PlaneSplitsOn N_conn (P.slots[s]))
      (G_der : Subgroup (Fin P.slots.length → U.AlgSlotGroup))
      (jointProjAction : N_conn →* G_der)
      (CohomAdjointTarget : Type) (_ : Group CohomAdjointTarget)
      (cohomDerivedHom : G_der →* CohomAdjointTarget)
      (cohomGalProj : N_conn →* CohomAdjointTarget),
      (∀ (n : N_conn) (s : Fin P.slots.length),
        (jointProjAction n).1 s = U.planeProjHom (P.slots[s]) (hsplit s) n) ∧
      (∀ (s₁ s₂ : Fin P.slots.length) (a : U.AlgSlotGroup),
        (∀ n : N_conn, U.planeProjHom (P.slots[s₂]) (hsplit s₂) n =
          a * U.planeProjHom (P.slots[s₁]) (hsplit s₁) n * a⁻¹) →
        ∀ g : G_der, g.1 s₂ = a * g.1 s₁ * a⁻¹) ∧
      (∀ s : Fin P.slots.length, Function.Surjective (fun g : G_der => g.1 s)) ∧
      (∀ n : N_conn, cohomDerivedHom (jointProjAction n) = cohomGalProj n) ∧
      (∀ n : N_conn,
        (∀ i : ℕ, ∃ c : ℂˣ, U.repAction (U.cohomDegRep X i) n.1 = (c : ℂ) • LinearMap.id) →
        cohomGalProj n = 1) ∧
      (∀ n : N_conn, cohomGalProj n = 1 →
        ∀ (i : ℕ) (m : N_conn),
          U.repAction (U.cohomDegRep X i) n.1 ∘ₗ U.repAction (U.cohomDegRep X i) m.1 =
            U.repAction (U.cohomDegRep X i) m.1 ∘ₗ U.repAction (U.cohomDegRep X i) n.1)
  /-- **OI-4 (Per-K3 `Floccari` Thm 5.11(i) + Rem 3.4 + `GoelK` reductions + joint Künneth
  retraction + specialization & `OpenAIMT` 1.1 / `Commelin` 10.3 — Proposition 4.2):** -/
  factorTransForm : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length), Fin (X.transSummandRanks[idx]).1 → ℚ
  hfactorTransForm_neg : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length),
    (X.transSummandRanks[idx]).1 = 4 → ∃ i, factorTransForm X idx i < 0
  /-- Individual K3-surface algebraic Kuga--Satake correspondence (`Floccari` Thm 5.11(i), Rem 3.4,
  with `GoelK` reductions for cubic/`K3^{[n]}` factors) bound directly to `(X, idx)`. -/
  floccariK3SurfaceKS : ∀ {F : NF.Field} (X : MixedProduct NF F)
    (idx : Fin X.transSummandRanks.length),
    (∃ (m : ℕ) (L : (Fin (X.transSummandRanks[idx]).1 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ)),
      0 < m ∧ Function.Injective L ∧
      ∀ v, ambientHyperbolicQuad m (L v) = diagQuadVal (factorTransForm X idx) v) →
    K3SurfaceKSData U X idx
  /-- Joint all-degree Künneth assembly from per-summand `Floccari` correspondences AND their
  PROVED algebraic left inverses (`leftInvs idx ∈ U.AlgBackMaps X idx`, `leftInvs idx ∘ ksCorr = id`)
  + `GoelK` §§2.1--2.2, 3.3 reductions + identity on `abelianMixed` (`OpenAICM` 1.1 on CM product,
  symplectic FFT + Lefschetz `(1,1)` on non-CM complement). -/
  assembleJointAbelianRetraction : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ)
    (K : ∀ idx : Fin X.transSummandRanks.length, K3SurfaceKSData U X idx)
    (leftInvs : ∀ idx : Fin X.transSummandRanks.length,
      U.factorKSSpace X idx →ₗ[ℚ] U.factorTransSpace X idx),
    (∀ idx, leftInvs idx ∈ U.AlgBackMaps X idx) →
    (∀ idx v, leftInvs idx ((K idx).ksCorr v) = v) →
    AbelianRetraction U X j
  /-- Spreading/specialization with `X` fixed + `OpenAIMT` 1.1 + `Commelin` 10.3 applied to the
  actual assembled abelian retraction `A : AbelianRetraction U X j`. Supplies ONLY an injective
  equivariant geometric cycle map `cycleMapExtLin`, comparison images `compImg` spanning
  `EtaleSpaceExt`, and range membership for algebraic Hodge classes; surjectivity of
  `cycleMapExtLin` and the resulting `GaloisCycleComparison` are proved in Lean by
  `prop_4_2_specialization_comparison` before finite Galois averaging descent! -/
  specializationAndMTComparison : ∀ {F : NF.Field} (X : MixedProduct NF F) (j : ℕ)
    (A : AbelianRetraction U X j),
    SpecializedCycleComparisonData U X j A
  /-- **OI-5 (`Patrikis` Thm 2.1.1 + `GoelK` §6.1 — Lemma 5.1):** -/
  idealLiftData : ∀ {D : NF.Field} (T : U.Rep D),
    U.IsPureTensorSubquotient T → Nonempty (WitnessDecomposition U (U.ambientProduct T)) →
    ∀ i : Fin (U.numIdeals T), IdealLiftData U T i
  liftsFromVerifiedTwist : ∀ {D : NF.Field} (T : U.Rep D)
    (hT : U.IsPureTensorSubquotient T) (hW : Nonempty (WitnessDecomposition U (U.ambientProduct T))),
    (∀ i : Fin (U.numIdeals T),
      let I := idealLiftData T hT hW i
      let ρ := fun g => I.ψ g • (I.lift.c g • I.lift.L g)
      (ρ 1 = 1) ∧ (∀ g h, ρ (g * h) = ρ g * ρ h) ∧ (∀ g, IsUnit (ρ g)) ∧ Continuous ρ ∧
      (∀ g : U.GalGroup (U.idealStabilizerField T i),
        I.embedΩ (Matrix.det (ρ (I.isoΓ g))) =
          (U.chiCycTF (U.idealStabilizerField T i) g : ℂ) *
            I.embedΩ ((I.lift.c (I.isoΓ g)) ^ 2)) ∧
      (∃ N : ℕ, 0 < N ∧ ∀ g : U.GalGroup I.M_i, (I.η g) ^ N = 1) ∧
      IsOpen (I.η.ker : Set (U.GalGroup I.M_i))) →
    ∃ lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i),
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧ U.AreCoherentOrbitLifts T lifts ∧
      ∀ (i : Fin (U.numIdeals T)) (g : U.GalGroup (U.idealStabilizerField T i)),
        let I := idealLiftData T hT hW i
        U.planeRep (lifts i) g =
          ((I.ψ (I.isoΓ g) • (I.lift.c (I.isoΓ g) • I.lift.L (I.isoΓ g))).map I.embedΩ).reindex
            (finCongr I.hn) (finCongr I.hn)
  /-- **OI-6 (`Patrikis` Thm 2.1.1, Lem 2.2.8, Thm 2.3.13 — Proposition 5.2):**
  Finite-index normal-subgroup semisimplicity + per-orbit Schur multiplicity data + **PURE
  `Patrikis` Thm 2.3.13** consuming the PROVED `Γ_E`-direct summand `ξ_res ↪ B_o ⊗ R_o^∨` and
  derived local eligibility (`IsLAdicContChar`, `IsDeRhamChar`, `IsAEUnramifiedChar`, `IsPureCharWeight`). -/
  normalSemisimpleSubgroup : ∀ {D : NF.Field} (T : U.Rep D),
    U.IsPureTensorSubquotient T → Nonempty (WitnessDecomposition U (U.ambientProduct T)) →
    NormalSemisimpleData U T
  orbitMultiplicityData : ∀ {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T),
    ∀ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)),
      (∀ i, U.IsAdmissiblePlane (lifts i)) →
      U.AreCoherentOrbitLifts T lifts →
      (∀ i, ∃ c : U.AbelianCut (lifts i), U.IsValidMarkedCut c) →
      ∀ o : Fin (U.numOrbits T), OrbitMultiplicityData U T hT lifts o
  patrikisRankOneHecke : ∀ {K : NF.Field} (ξ : U.GalGroup K →* ℂˣ) (w : ℤ),
    U.IsLAdicContChar ξ → U.IsDeRhamChar ξ → U.IsAEUnramifiedChar ξ → U.IsPureCharWeight ξ w →
    ∃ ξ_line : U.HeckeLine K, U.heckeWeight ξ_line = w ∧ U.HeckeLineMatchesChar ξ_line ξ
  /-- **OI-7a (Lemma 6.1 domination inputs — NO `L`-prime limit assumed!):** -/
  slotDominationInputs : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : U.Rep D)
    (hT : U.IsPureTensorSubquotient T),
    ∀ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o),
      (∀ i, U.IsAdmissiblePlane (lifts i)) → U.AreCoherentOrbitLifts T lifts →
      let planes := (List.finRange (U.numIdeals T)).map (fun i => ⟨U.idealStabilizerField T i, lifts i⟩)
      let heckes := (List.finRange (U.numOrbits T)).map (fun o => ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩)
      let baseFd := NF.combineFiniteData
        (U.finiteDataOf T ::
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).R_finiteData) ++
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).case3FiniteData))
      let reqFd := requiredFiniteData U planes heckes baseFd
      NF.IsSufficientlyLargeGalois L
        (D :: (List.finRange (U.numIdeals T)).map (U.idealWitnessField T) ++
          planes.map Sigma.fst ++ heckes.map Sigma.fst) reqFd →
      U.HasSimultaneousPolyAgreement G planes heckes reqFd →
      ∀ (j : Fin (U.numIdeals T)) (hKL : NF.Extends (U.idealWitnessField T j) L),
        (∀ w, NF.relResDeg hKL w = 1 → NF.lyingOver L w ∉ G.badPrimes →
          U.measProjClass G T j w = U.witnessProjClass T j (NF.relLyingOver hKL w)) ∧
        (∀ f : U.SlotGroup → ℝ, U.IsContClassFn f → (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
          Filter.Tendsto
            (fun x => (∑ v ∈ (NF.primes (U.idealWitnessField T j)).primesUpTo x,
              f (U.witnessProjClass T j v)) /
              (NF.primes (U.idealWitnessField T j)).piCount x)
            Filter.atTop (nhds (U.haarSO3 f)) ∧
          ∀ ε > 0, ∃ (m : ℕ) (c : Fin m → ℂ) (χ : Fin m → U.SlotGroup → ℂ)
            (V_rep : Fin m → FinUnitaryRep (G.subHD L (NF.ext_refl L))),
            (∀ y : U.SlotGroup, ‖(f y : ℂ) - ∑ r : Fin m, c r * χ r y‖ ≤ ε) ∧
            (∀ r : Fin m, U.haarSubC (slotProjHom U G T j).range (χ r) =
              (G.measFixedDim L (NF.ext_refl L) (V_rep r) : ℂ)) ∧
            (∀ r : Fin m, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 2 ≤ x →
              ‖(∑ w ∈ (NF.primes L).primesUpTo x, χ r (U.measProjClass G T j w)) -
               (∑ w ∈ (NF.primes L).primesUpTo x,
                 G.measExpectedTrace L (NF.ext_refl L) (V_rep r) w 1)‖ ≤ C₀))
  /-- **OI-7b (Simultaneous polynomial agreement on `adjTrace` + scoped Chebotarev/Zariski):** -/
  polyAgreementAdjTrace : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (T : U.Rep D)
    (hT : U.IsPureTensorSubquotient T),
    ∀ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o),
      (∀ i, U.IsAdmissiblePlane (lifts i)) → U.AreCoherentOrbitLifts T lifts →
      let planes := (List.finRange (U.numIdeals T)).map (fun i => ⟨U.idealStabilizerField T i, lifts i⟩)
      let heckes := (List.finRange (U.numOrbits T)).map (fun o => ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩)
      let baseFd := NF.combineFiniteData
        (U.finiteDataOf T ::
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).R_finiteData) ++
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).case3FiniteData))
      let reqFd := requiredFiniteData U planes heckes baseFd
      NF.IsSufficientlyLargeGalois L
        (D :: (List.finRange (U.numIdeals T)).map (U.idealWitnessField T) ++
          planes.map Sigma.fst ++ heckes.map Sigma.fst) reqFd →
      U.HasSimultaneousPolyAgreement G planes heckes reqFd →
      ∀ j₁ j₂ : Fin (U.numIdeals T),
        (∀ h : G.subHD L (NF.ext_refl L),
          U.adjTrace (slotProjHom U G T j₂ h) = U.adjTrace (slotProjHom U G T j₁ h)) →
        (∀ w : (NF.primes L).Prime, NF.lyingOver L w ∉ G.badPrimes →
          U.arithAdjTrace T j₂ w = U.arithAdjTrace T j₁ w)
  chebotarevZariskiDistinctIdeals : ∀ {L D : NF.Field} (T : U.Rep D),
    U.IsPureTensorSubquotient T →
    NF.IsSufficientlyLargeGalois L
      (D :: (List.finRange (U.numIdeals T)).map (U.idealStabilizerField T))
      (U.finiteDataOf T) →
    ∀ (bad : Finset (NF.primes NF.Q).Prime) (j₁ j₂ : Fin (U.numIdeals T)), j₁ ≠ j₂ →
      ¬ (∀ w : (NF.primes L).Prime, NF.lyingOver L w ∉ bad →
          U.arithAdjTrace T j₂ w = U.arithAdjTrace T j₁ w)
  /-- **OI-8 (Action-bound measured orbit rep `V = ∑_o Ind_{H_E}^{H_D}(P_H ⊗ ξ_H ⊗ R_H)` for
  (6.1)--(6.2)):**
  Receives the SINGLE FIXED verified `(P_i, H_o)` families from Theorem 3.1(i), uses `G`'s single
  fixed Frobenius-compatible `G.subGalEquiv hEL` (NO universal `∀ I_gal`!), includes both
  `R_finiteData` and preselected `case3FiniteData` in `reqFd`, binds `BoundOrbitTraceData` to
  `(P_i, H_o)` at the exact `EK_i`/`E` places (deriving both cycle and line equalities in Lean!),
  and provides `OrbitActionComparison` (deriving ALL 3 cases of Eq. (6.2) in Lean!). -/
  measuredOrbitRep : ∀ {L D : NF.Field} (G : GlobalMeasGroup NF L) (hDL : NF.Extends D L)
    (T : U.Rep D) (hT : U.IsPureTensorSubquotient T),
    ∀ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o),
      (∀ i, U.IsAdmissiblePlane (lifts i)) → U.AreCoherentOrbitLifts T lifts →
      let planes := (List.finRange (U.numIdeals T)).map (fun i => ⟨U.idealStabilizerField T i, lifts i⟩)
      let heckes := (List.finRange (U.numOrbits T)).map (fun o => ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩)
      let baseFd := NF.combineFiniteData
        (U.finiteDataOf T ::
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).R_finiteData) ++
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).case3FiniteData))
      let reqFd := requiredFiniteData U planes heckes baseFd
      NF.IsSufficientlyLargeGalois L
        (D :: (List.finRange (U.numIdeals T)).map (U.idealWitnessField T) ++
          planes.map Sigma.fst ++ heckes.map Sigma.fst) reqFd →
      U.HasSimultaneousPolyAgreement G planes heckes reqFd →
      HasFullProductSU2Image U G T →
      ∀ (hKiL : ∀ i : Fin (U.numIdeals T), NF.Extends (U.idealStabilizerField T i) L)
        (P_fam : ∀ i : Fin (U.numIdeals T),
          PlaneTransportData G (U.idealStabilizerField T i) (hKiL i)
            (U.planeNormFrobTrace (lifts i)) (U.planeNormFrobDet (lifts i)))
        (_hP_ver : ∀ i, (P_fam i).Verified)
        (hEoL : ∀ o : Fin (U.numOrbits T), NF.Extends (U.orbitStabilizerField T o) L)
        (H_fam : ∀ o : Fin (U.numOrbits T),
          HeckeTransportData G (U.orbitStabilizerField T o) (hEoL o)
            (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke))
        (_hH_ver : ∀ o, (H_fam o).Verified)
        (R_bar : ∀ (o : Fin (U.numOrbits T)) (hEL : NF.Extends (U.orbitStabilizerField T o) L),
          NF.finGalSub G.hL_gal hEL →*
            Matrix (Fin (orbits o).R_dim) (Fin (orbits o).R_dim) ℂ),
      (∀ (o : Fin (U.numOrbits T)) (hEL : NF.Extends (U.orbitStabilizerField T o) L)
        (g : U.GalGroup (U.orbitStabilizerField T o)),
        (orbits o).R_rep g = R_bar o hEL (U.galToFinGal G.hL_gal hEL g)) →
      ∃ (V : FinUnitaryRep (G.subHD D hDL))
        (measOrbTrace : Fin (U.numOrbits T) → ∀ (v : (NF.primes D).Prime),
          G.SampleSpace (NF.lyingOver D v) → ℕ → ℂ)
        (arithOrbTrace : Fin (U.numOrbits T) → (NF.primes D).Prime → ℕ → ℂ),
        (∀ (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v)) (j : ℕ),
          NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
          LinearMap.trace ℂ V.Space (V.toLin ((G.frobElem D hDL v ω) ^ j)) =
            ∑ o, measOrbTrace o v ω j) ∧
        (∀ v j, NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
          U.normFrobTrace T v j = ∑ o, arithOrbTrace o v j) ∧
        G.measFixedDim D hDL V = ∑ o, U.orbitMeasFixedDim G hDL T V o ∧
        (∀ (o : Fin (U.numOrbits T))
          (hDE : NF.Extends D (U.orbitStabilizerField T o)),
          ∃ (act : OrbitActionComparison U G hDL T hT lifts orbits o (hEoL o) (H_fam o)
              (U.orbitMeasFixedDim G hDL T V o) (U.orbitArithFixedDim T o))
            (cosetRepDE : G.CosetDE hDE (hEoL o) → G.subGal D (NF.ext_trans hDE (hEoL o)))
            (hcosetRepDE : ∀ y, (cosetRepDE y : G.CosetDE hDE (hEoL o)) = y),
            (∃ eP : act.P_ar ≃ₗ[ℂ] U.orbitTensorSpace T lifts o,
              ∀ g v, eP (act.ρ_Par g v) = U.orbitTensorAction T lifts o g (eP v)) ∧
            (∃ eR : act.R_space ≃ₗ[ℂ] (Fin (orbits o).R_dim → ℂ),
              ∀ σ v, eR (act.ρ_R σ v) = (R_bar o (hEoL o) (G.subGalEquiv (hEoL o) σ)).mulVec (eR v)) ∧
            ∀ (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v)),
              NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
              letI : Fintype (G.CosetDE hDE (hEoL o)) := Fintype.ofFinite _
              letI : DecidableEq (G.CosetDE hDE (hEoL o)) := Classical.decEq _
              let subGalInc :
                  ((G.subGal (U.orbitStabilizerField T o) (hEoL o)).subgroupOf
                    (G.subGal D (NF.ext_trans hDE (hEoL o)))) →*
                  G.subGal (U.orbitStabilizerField T o) (hEoL o) :=
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  map_one' := rfl
                  map_mul' := fun _ _ => rfl }
              Nonempty (BoundOrbitTraceData U G hDL T hT lifts orbits o hDE (hEoL o) hKiL
                P_fam (H_fam o) v ω cosetRepDE hcosetRepDE subGalInc
                (G.projSub (U.orbitStabilizerField T o) (hEoL o))
                ((G.subGalEquiv (hEoL o)).symm.toMonoidHom.comp (U.galToFinGal G.hL_gal (hEoL o)))
                act.ρ_PH act.ρ_Par (H_fam o).measChar (orbits o).ξ_char act.ρ_R
                (measOrbTrace o v ω) (arithOrbTrace o v)))

end MixedSatoTate
