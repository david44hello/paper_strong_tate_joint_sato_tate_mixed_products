-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import MixedSatoTate.Defs.ArithmeticModels

/-!
# Formalized statements of all main and numbered results (v13 — Route (a))

This module contains the locked public statements for:
- All **53 pure-Mathlib core theorems** (zero external inputs: 49 preserved from v9 + 4 new v10
  verification engines: `E × E` same-plane diagonal collapse `witness_same_plane_one_ideal`,
  unique coordinate kernel for normal subgroups of simple products
  `normal_subgroup_simple_product_coord_kernel_stmt`, finite-image Schur multiplicity & residual
  character construction `multiplicity_residual_char_hom_and_finite_image_stmt`, and concrete
  equivariant Schur evaluation + induction `schur_eval_and_induced_equiv_stmt`; plus all-degree
  upgrade of `witness_zero_slots_implies_abelian_cohom`),
- All **10 numbered results of the paper** (`lem_2_1`, `thm_3_1`, `prop_4_1`, `prop_4_2`, `lem_5_1`,
  `prop_5_2`, `lem_6_1`, `thm_1_2`, `thm_1_3`, `thm_1_1`) plus the standalone Theorem 3.1
  marked-family verification (`thm_3_1_marked_family_conditions`) and Proposition 4.2
  specialization-comparison deduction (`prop_4_2_specialization_comparison`, `53 + 12 + 2 = 67`
  locked declarations in total),
- Both **closed joint-consistency and non-vacuity witnesses** (with genuinely prime rational norms
  `Nat.Prime ((NF.primes NF.Q).norm p)`, normalized Haar `haarInt 1 = 1`, nonempty `J.B.Nonempty`,
  triple identical rank-2 K3 product `S³`, and split-prime non-identity Frobenius trace `0 ≠ 2`).
-/

@[expose] public section

namespace MixedSatoTate

open scoped TensorProduct

/-! ### Part I — Preserved Pure-Mathlib Core (23 Theorems) -/

theorem lem_2_1_simple_and_center (E : EndomorphismBlockData) :
    Fintype.card E.Factor = 1 ∧ E.dimB = E.d * E.degZ := by
  sorry

theorem rosati_no_quaternion_factor :
    ¬ ∃ u : Quaternion ℝ, u ≠ 0 ∧ IsPureQuat u ∧ IsPositiveQuatInv (quatOrthInv u) := by
  sorry

theorem central_scalar_invariance (c : ℝ) (hc : c ≠ 0) (κ : ℂ)
    (h sInv : Matrix (Fin 2) (Fin 2) ℂ) :
    (realSignC c * κ) • (realSignC c • h) = κ • h ∧
    (realSignC c * κ)⁻¹ • (realSignC c • sInv) = κ⁻¹ • sInv := by
  sorry

theorem crossing_identity {G I : Type} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I) (a b : G) (i : I) :
    A.kblock (a * b) i * A.Ublock a (b • i) = A.kblock' a b i := by
  sorry

theorem swap_tensor_trace_odd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    Matrix.trace ((swapTensorMatrix A B) ^ (2 * k + 1)) =
      Matrix.trace ((A * B) ^ (2 * k + 1)) := by
  sorry

theorem swap_tensor_trace_even {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    Matrix.trace ((swapTensorMatrix A B) ^ (2 * k)) =
      (Matrix.trace ((A * B) ^ k)) ^ 2 := by
  sorry

theorem cycle_tensor_trace {d b : ℕ} (A : Fin (b + 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (cycleTensorMatrix A) = Matrix.trace (cycleMatrixProd A) := by
  sorry

theorem orbit_induced_sum_reindex (PQ PD : PrimeData)
    [DecidableEq PQ.Prime] [DecidableEq PD.Prime]
    (lyingOver : PD.Prime → PQ.Prime)
    (fiberOf : PQ.Prime → Finset PD.Prime)
    (hfiber : ∀ p v, v ∈ fiberOf p ↔ lyingOver v = p)
    (resDeg : PD.Prime → ℕ)
    (hresDeg_pos : ∀ v, 1 ≤ resDeg v)
    (hnorm : ∀ v, PD.norm v = (PQ.norm (lyingOver v)) ^ (resDeg v))
    (b : PD.Prime → ℕ → ℂ) (x : ℝ) :
    weightedPowerSumOf PD b x =
      rationalInducedWeightedSum PQ
        (fun p m => ∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m),
          (resDeg v : ℂ) * b v (m / resDeg v)) x := by
  sorry

theorem weighted_power_sum_decomp (P : PrimeData) (b : P.Prime → ℕ → ℂ) (x : ℝ) (hx : 2 ≤ x) :
    weightedPowerSumOf P b x =
      (∑ v ∈ P.primesUpTo x, (Real.log (P.norm v : ℝ) : ℂ) * b v 1) +
      higherPowerTailOf P b x := by
  sorry

theorem abel_partial_summation_prime_bound (P : PrimeData) (b : P.Prime → ℂ)
    (W H : ℝ → ℂ)
    (hdecomp : ∀ x, W x = (∑ v ∈ P.primesUpTo x, (Real.log (P.norm v : ℝ) : ℂ) * b v) + H x)
    (hW : IsO_SqrtLogSq W) (hH : IsO_Sqrt H) :
    IsO_SqrtLog (fun x => ∑ v ∈ P.primesUpTo x, b v) := by
  sorry

theorem euler_log_partial_holomorphic (P : PrimeData) (b : P.Prime → ℕ → ℂ) (N : ℕ) :
    DifferentiableOn ℂ (eulerLogPartialOf P b N) halfPlaneHalf := by
  sorry

theorem dirichlet_log_locally_uniform_of_prime_bound
    (P : PrimeData) (b : P.Prime → ℕ → ℂ)
    (h1 : IsO_SqrtLog (fun x => ∑ v ∈ P.primesUpTo x, b v 1))
    (h2 : ∃ B : ℝ, 0 < B ∧ ∀ v (j : ℕ), 2 ≤ j → ‖b v j‖ ≤ B)
    (hcount : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → P.piCount x ≤ K * x) :
    ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (eulerLogPartialOf P b) F Filter.atTop halfPlaneHalf := by
  sorry

theorem quadratic_embedding_rank_le_4 (r : ℕ) (hr : r ≤ 4) (a : Fin r → ℚ)
    (hneg : r = 4 → ∃ i : Fin r, a i < 0) :
    ∃ (m : ℕ) (L : (Fin r → ℚ) →ₗ[ℚ] (Fin 7 → ℚ)),
      0 < m ∧ Function.Injective L ∧
      ∀ v : Fin r → ℚ, ambientHyperbolicQuad m (L v) = diagQuadVal a v := by
  sorry

theorem hodge_group_product_splitting (HS : HodgeGroupSystem) (h₁ h₂ : HS.H) :
    ∃ h : HS.H, HS.π_CM h = HS.π_CM h₁ ∧ HS.π_nc h = HS.π_nc h₂ := by
  sorry

theorem galois_averaging_descent {K : Type*} [Field K] [CharZero K]
    {CycleBase EtaleBase : Type*} [AddCommGroup CycleBase] [Module K CycleBase]
    [AddCommGroup EtaleBase] [Module K EtaleBase]
    {targetCycleMap : CycleBase →ₗ[K] EtaleBase} {c e : ℕ}
    (C : GaloisCycleComparison K targetCycleMap c e) :
    Function.Bijective targetCycleMap ∧ c = e := by
  sorry

theorem cocycle_kill_gives_hom (P : ProjectiveLiftData) :
    (P.c 1 • P.L 1 = 1) ∧
    (∀ g h, P.c (g * h) • P.L (g * h) = (P.c g • P.L g) * (P.c h • P.L h)) ∧
    (∀ g, IsUnit (P.c g • P.L g)) ∧
    Continuous (fun g => P.c g • P.L g) := by
  sorry

theorem ball_volume_domination_contradiction (B : BallDominationData) : False := by
  sorry

theorem so3_diagonal_graph_self_normalizing {G : Type*} [Group G]
    (hcenter : ∀ z : G, (∀ g : G, z * g = g * z) → z = 1)
    (φ : G ≃* G) (a b : G)
    (hnorm : ∀ g : G, b * φ g * b⁻¹ = φ (a * g * a⁻¹)) :
    b = φ a := by
  sorry

theorem holomorphic_nonvanishing_exp_of_locally_uniform
    (Fseq : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    (hholo : ∀ N, DifferentiableOn ℂ (Fseq N) halfPlaneHalf)
    (htend : TendstoLocallyUniformlyOn Fseq F Filter.atTop halfPlaneHalf) :
    DifferentiableOn ℂ (fun s => Complex.exp (F s)) halfPlaneHalf ∧
    ∀ s ∈ halfPlaneHalf, Complex.exp (F s) ≠ 0 := by
  sorry

theorem pole_order_of_holomorphic_unit_mul_zeta_pow
    (P : PrimeData) (L : ℂ → ℂ) (j e : ℕ)
    (hext : HasHolomorphicNonvanishingExtensionHalf
      (fun s => L (s + (j : ℂ)) / (P.zeta s) ^ e)) :
    HasPoleOrderAt L ((j : ℂ) + 1) e := by
  sorry

theorem odd_weight_fixed_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : ℤ) (hodd : ¬ Even w) (v : V) (hfix : ((-1 : ℂ) ^ w) • v = v) :
    v = 0 := by
  sorry

theorem conditional_haar_limit (H : ConditionalHaarInput) :
    Filter.Tendsto (fun x : ℝ => H.sumPsiB x / (H.sumOneB x : ℂ))
      Filter.atTop (nhds (H.haarPsiB / (H.haarOneB : ℂ))) := by
  sorry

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
  sorry

/-! ### Part II — Pure-Mathlib Application Engines (30 Theorems, Zero External Inputs) -/

theorem ind_compl_unitary_continuous {H S : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Group S] [TopologicalSpace S] [DiscreteTopology S]
    {proj : H →* S} (hproj_cont : Continuous proj) {S_D : Subgroup S} [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) :
    ∃ ρ : H →* (IndHilbertSpace V ≃ₗᵢ[ℂ] IndHilbertSpace V),
      (∀ f : IndHilbertSpace V, Continuous (fun h : H => ρ h f)) ∧
      (∀ (h : H) (f : IndHilbertSpace V), (ρ h) f = indComplAction R V h f) := by
  sorry

theorem ind_compl_fixed_free {H S : Type*} [Group H] [TopologicalSpace H] [Group S]
    {proj : H →* S} {S_D : Subgroup S} (R : CosetReps proj S_D)
    (V : FinUnitaryRep (subHD proj S_D))
    (f : IndHilbertSpace V) (hfix : ∀ h : H, indComplAction R V h f = f) : f = 0 := by
  sorry

theorem trace_ind_compl {H S : Type*} [Group H] [TopologicalSpace H] [Group S]
    {proj : H →* S} {S_D : Subgroup S} [DecidableEq (S ⧸ S_D)] [Fintype (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) (h : H) :
    LinearMap.trace ℂ (IndHilbertSpace V) (indComplAction R V h) =
      ∑ c ∈ Finset.univ.filter (fun c : S ⧸ S_D => proj h • c = c),
        LinearMap.trace ℂ V.complSub (V.complAction (cocycle R h c)) := by
  sorry

theorem orbit_sum_trace_compl_stmt {H S : Type*} [Group H] [TopologicalSpace H] [Group S]
    {proj : H →* S} {S_D : Subgroup S} [DecidableEq (S ⧸ S_D)]
    (R : CosetReps proj S_D) (V : FinUnitaryRep (subHD proj S_D)) (h : H) (m : ℕ)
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
  sorry

theorem unique_block_support {Factor : Type*} [DecidableEq Factor]
    (supp : Finset Factor) (hne : supp.Nonempty)
    (hcard_le_one : ∀ f₁ ∈ supp, ∀ f₂ ∈ supp, f₁ = f₂) :
    ∃! f₀ : Factor, f₀ ∈ supp := by
  sorry

theorem center_fixed_by_embedding {Z Ω : Type*} (ι : Z → Ω) (hι : Function.Injective ι)
    (σ : Z → Z) (hfix : ∀ z, ι (σ z) = ι z) : ∀ z, σ z = z := by
  sorry

theorem symmetric_pairing_of_alternating {M W Ω : Type*} [CommRing Ω] [IsDomain Ω]
    (B_M : M → M → Ω) (B_W : W → W → Ω)
    (hB_alt : ∀ m₁ m₂ w₁ w₂, B_M m₁ m₂ * B_W w₁ w₂ = -(B_M m₂ m₁ * B_W w₂ w₁))
    (hW_alt : ∀ w₁ w₂, B_W w₂ w₁ = -B_W w₁ w₂)
    (hW_nz : ∃ w₁ w₂, B_W w₁ w₂ ≠ 0) :
    ∀ m₁ m₂, B_M m₁ m₂ = B_M m₂ m₁ := by
  sorry

theorem kunneth_product_invariants {H G₁ G₂ K V₁ V₂ : Type*}
    [Group H] [Group G₁] [Group G₂] [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (π₁ : H →* G₁) (π₂ : H →* G₂)
    (hsurj : ∀ g₁ : G₁, ∀ g₂ : G₂, ∃ h : H, π₁ h = g₁ ∧ π₂ h = g₂)
    (ρ₁ : G₁ →* (V₁ →ₗ[K] V₁)) (ρ₂ : G₂ →* (V₂ →ₗ[K] V₂))
    (t : V₁ ⊗[K] V₂)
    (hfix : ∀ h : H, TensorProduct.map (ρ₁ (π₁ h)) (ρ₂ (π₂ h)) t = t) :
    t ∈ LinearMap.range
      (TensorProduct.map (fixedSubmodule (fun g => ρ₁ g)).subtype
        (fixedSubmodule (fun g => ρ₂ g)).subtype) := by
  sorry

theorem det_twist_hom {Γ Ω : Type*} {n : ℕ} [Group Γ] [TopologicalSpace Γ]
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
  sorry

theorem semisimple_finite_index_descent_stmt
    {Γ K V : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)]
    [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (ρ : Γ →* (V →ₗ[K] V)) (U : Submodule K V)
    (hU : ∀ g : Γ, ∀ u ∈ U, ρ g u ∈ U)
    (p : V →ₗ[K] V) (hp_mem : ∀ v, p v ∈ U) (hp_fix : ∀ u ∈ U, p u = u)
    (hp_N : ∀ n : N, ∀ v, p (ρ n.1 v) = ρ n.1 (p v)) :
    ∃ q : V →ₗ[K] V,
      (∀ v, q v ∈ U) ∧
      (∀ u ∈ U, q u = u) ∧
      (∀ g v, q (ρ g v) = ρ g (q v)) := by
  sorry

theorem goursat_product_simple_surjective_stmt
    {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (k : ℕ) (G : Subgroup (Fin k → S))
    (hsurj : ∀ j : Fin k, Function.Surjective (fun g : G => g.1 j))
    (hnograph : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ φ : S ≃* S, ¬ ∀ g : G, g.1 j₂ = φ (g.1 j₁)) :
    G = ⊤ := by
  sorry

theorem domination_from_prime_averages_stmt {X : Type*}
    (PK PL : PrimeData) [DecidableEq PK.Prime] [DecidableEq PL.Prime]
    (lyingOver : PL.Prime → PK.Prime)
    (relFiber : PK.Prime → Finset PL.Prime)
    (hfiber : ∀ v w, w ∈ relFiber v ↔ lyingOver w = v)
    (resDeg : PL.Prime → ℕ) (hresDeg_pos : ∀ w, 1 ≤ resDeg w)
    (hnorm : ∀ w, PL.norm w = (PK.norm (lyingOver w)) ^ (resDeg w))
    (deg : ℕ) (hdeg_pos : 0 < deg) (hcard : ∀ v, (relFiber v).card ≤ deg)
    (f : X → ℝ) (M_f : ℝ) (hf_nonneg : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M_f)
    (clK : PK.Prime → X) (clL : PL.Prime → X)
    (hdeg1_eq : ∀ w, resDeg w = 1 → clL w = clK (lyingOver w))
    (ν μ : ℝ)
    (hL_tend : Filter.Tendsto
      (fun x : ℝ => (∑ w ∈ PL.primesUpTo x, f (clL w)) / PL.piCount x) Filter.atTop (nhds ν))
    (hK_tend : Filter.Tendsto
      (fun x : ℝ => (∑ v ∈ PK.primesUpTo x, f (clK v)) / PK.piCount x) Filter.atTop (nhds μ))
    (hratio : Filter.Tendsto (fun x : ℝ => PK.piCount x / PL.piCount x) Filter.atTop (nhds 1)) :
    ν ≤ (deg : ℝ) * μ := by
  sorry

theorem finite_group_conj_indicator_char_expansion_stmt
    {Delta : Type} [Group Delta] [Fintype Delta] [DecidableEq Delta]
    (B : Finset Delta) (hB : ∀ g x : Delta, x ∈ B → g * x * g⁻¹ ∈ B) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (V : Fin n → FDRep ℂ Delta),
      (∀ k, CategoryTheory.Simple (V k)) ∧
      (∀ g : Delta, (if g ∈ B then (1 : ℂ) else 0) = ∑ k, c k * (V k).character g) ∧
      (∑ k, c k * (Module.finrank ℂ (Representation.invariants (V k).ρ) : ℂ) =
        (B.card : ℂ) / (Fintype.card Delta : ℂ)) := by
  sorry

/-- **Section 7 (Theorem 1.3 — even-weight compact fixed space equals twisted global fixed space):**
Uses ONLY the displayed scalar action `hd_act` and generation `hG_gen` (no unused centrality). -/
theorem even_weight_compact_fixed_eq_global_stmt
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (K_ker C : Subgroup G) (hCK : C ≤ K_ker)
    (d : ℂˣ →* G)
    (hG_gen : ∀ g : G, ∃ (z : ℂˣ) (k : K_ker), g = d z * k.1)
    (χ_cyc : G →* ℂˣ) (hχ_ker : ∀ k : K_ker, χ_cyc k.1 = 1)
    (hχ_d : ∀ z : ℂˣ, χ_cyc (d z) = z ^ (2 : ℕ))
    (ρ : G →* (V →ₗ[ℂ] V)) (m : ℤ)
    (hd_act : ∀ (z : ℂˣ) (v : V), ρ (d z) v = ((z : ℂ) ^ (2 * m)) • v)
    (hC_dense : ∀ v : V, (∀ c : C, ρ c.1 v = v) ↔ (∀ k : K_ker, ρ k.1 v = v)) :
    ∀ v : V,
      (∀ c : C, ρ c.1 v = v) ↔ (∀ g : G, ((χ_cyc g : ℂ) ^ (-m)) • ρ g v = v) := by
  sorry

/-- **Section 3 (Theorem 3.1(i) — `m`-step arrow path concatenation sign cancellation):** -/
theorem arrow_path_block_eq_stmt {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (h_one : ∀ i, A.h 1 i = 1) (hκ_one : ∀ i, A.κ 1 i = 1)
    (h_step_mul : ∀ a b i, A.h a (b • i) * A.h b i = realSignC (A.z a b i) • A.h (a * b) i)
    (a : G) (j : I) (m : ℕ) :
    arrowPathBlock A a j m = A.Ublock (a ^ m) j := by
  sorry

/-- **Section 4 (Proposition 4.1 — subdirect product of nonabelian simple groups decomposes into
diagonal equivalence blocks surjecting onto the full product over representatives):** -/
theorem subdirect_simple_diagonal_blocks_stmt {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (k : ℕ) (G : Subgroup (Fin k → S))
    (hsurj : ∀ j : Fin k, Function.Surjective (fun g : G => g.1 j)) :
    ∃ (m : ℕ) (blockOf : Fin k → Fin m) (rep : Fin m → Fin k) (iso : Fin k → (S ≃* S)),
      (∀ b : Fin m, blockOf (rep b) = b) ∧
      (∀ j : Fin k, ∀ g : G, g.1 j = iso j (g.1 (rep (blockOf j)))) ∧
      Function.Surjective (fun g : G => fun b : Fin m => g.1 (rep b)) := by
  sorry

/-- **Section 6 (Lemma 6.1 — passage from `SO(3)^m` surjectivity to full `SU(2)^m` surjectivity):** -/
theorem perfect_central_cover_product_surjective_stmt {SU2 SO3 : Type*} [Group SU2] [Group SO3]
    (π : SU2 →* SO3)
    (hker_central : ∀ z : SU2, π z = 1 → ∀ x : SU2, z * x = x * z)
    (hperfect : Subgroup.closure { c : SU2 | ∃ a b : SU2, c = a * b * a⁻¹ * b⁻¹ } = ⊤)
    (m : ℕ) (G : Subgroup (Fin m → SU2))
    (hproj_surj : Function.Surjective (fun g : G => fun j : Fin m => π (g.1 j))) :
    G = ⊤ := by
  sorry

/-- **Section 6 (Equation (6.2) Case 1 — `[H_L, H_L]` fixed-freeness kills `(P ⊗ ξ ⊗ R)^{H_E}`):** -/
theorem tensor_fixed_zero_of_left_fixed_free_stmt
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
  sorry

/-- **Section 6 (Equation (6.2) Case 2 — nontrivial scalar on `H_L` kills `(ξ ⊗ R)^{H_E}`):** -/
theorem scalar_nontriv_fixed_zero_stmt
    {H_E R : Type*} [Group H_E] [AddCommGroup R] [Module ℂ R]
    (H_L : Subgroup H_E)
    (ξ : H_E →* ℂˣ) (ρ_R : H_E →* (R →ₗ[ℂ] R))
    (hR_triv : ∀ h : H_L, ρ_R h.1 = LinearMap.id)
    (hξ_nontriv : ∃ h : H_L, (ξ h.1 : ℂ) ≠ 1)
    (v : R)
    (hfix : ∀ h : H_E, ((ξ h : ℂ) • ρ_R h) v = v) :
    v = 0 := by
  sorry

/-- **Section 7 (Theorem 1.3 — `C`-stable subspace of a weight-`w` word is `G`-invariant):** -/
theorem compact_subrep_extends_to_global_stmt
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
  sorry

/-- **Section 7 (Theorem 1.3 — odd-weight vanishing from actual kernel `K_ker = ker χ_cyc`):** -/
theorem compact_odd_weight_fixed_zero_stmt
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
  sorry

/-- **Section 5 (Proposition 5.2 — uniqueness of scalar twist from no self-twist):** -/
theorem schur_multiplicity_twist_unique_stmt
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
  sorry

/-- **Section 3 (Theorem 3.1(i) — power-indexed `m`-step sign cancellation):**
Separates Frobenius power `m : ℕ` from finite Galois label `a : G` so split primes (`a = 1`) and
returns at `m = ord(a)` preserve genuine non-identity `p^m`-Frobenius matrices. -/
theorem arrow_path_block_pow_eq_stmt {G I : Type*} [Group G] [MulAction G I]
    (A : ArrowCorrectionData G I)
    (hPow : ℕ → I → Matrix (Fin 2) (Fin 2) ℂ) (a : G)
    (hκ_one : ∀ i, A.κ 1 i = 1)
    (hPow_zero : ∀ i, hPow 0 i = 1)
    (hPow_step : ∀ (m : ℕ) (j : I),
      hPow 1 ((a ^ m) • j) * hPow m j = realSignC (A.z a (a ^ m) j) • hPow (m + 1) j)
    (j : I) (m : ℕ) :
    arrowPathBlockPow A hPow a j m = A.κ (a ^ m) j • hPow m j := by
  sorry

/-- **Section 3 (Theorem 3.1(i) — power-indexed `m`-step crossing identity):** -/
theorem crossing_identity_pow_stmt {G I : Type*} [Group G] [MulAction G I]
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
  sorry

/-- **Section 4 (Proposition 4.1 — all-degree cohomology binding rules out fake zero-slot decompositions):**
Any `WitnessDecomposition U X` with `numSlots = 0` forces commutator-trivial action of `W.N` on
EVERY cohomological degree `U.cohomDegRep X i` (`i : ℕ`, both odd and even, including `H^1(E)`!). -/
theorem witness_zero_slots_implies_abelian_cohom {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} {X : MixedProduct NF D} (W : WitnessDecomposition U X)
    (h0 : W.numSlots = 0) (i : ℕ) (a b : W.N) :
    U.repAction (U.cohomDegRep X i) (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = LinearMap.id := by
  sorry

/-- **Section 4 (Proposition 4.1 — `E × E` same-plane diagonal collapse):**
Whenever a `WitnessDecomposition U X` has 2 slots carrying the SAME witness plane (e.g. `E × E`),
the action-bound closure `hN_diag_closure` forces `W.numIdeals = 1` (ruling out a fake full
`SO(3) × SO(3)` product!). -/
theorem witness_same_plane_one_ideal {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} {X : MixedProduct NF D} (W : WitnessDecomposition U X)
    (h2 : W.numSlots = 2)
    (hsame : (⟨W.witnessField (Fin.cast h2.symm 0), W.witnessPlane (Fin.cast h2.symm 0)⟩ : Sigma U.Plane) =
      ⟨W.witnessField (Fin.cast h2.symm 1), W.witnessPlane (Fin.cast h2.symm 1)⟩) :
    W.numIdeals = 1 := by
  sorry

/-- **Section 5 (Proposition 5.2 — finite-image `R_o` and constructed residual character `ξ_res`):**
From coset-factored projective representatives `L`, finite-order root-of-unity cochain `c`, and
a nonzero isotypic multiplicity space `B`, constructs the finite-image homomorphism `R_o = c • L`
and the unique residual character homomorphism `ξ_res : Γ_E →* ℂˣ` directly in pure Mathlib. -/
theorem multiplicity_residual_char_hom_and_finite_image_stmt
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
  sorry

/-- **Section 5 (Proposition 5.2 — `Γ_E`-stability & evaluation equivariance of isotypic `Hom`):** -/
theorem isotypic_hom_equivariant_stmt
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
  sorry

/-- **Section 4 (Proposition 4.1 — unique coordinate kernel for any normal subgroup of `S^m`):** -/
theorem normal_subgroup_simple_product_coord_kernel_stmt {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (m : ℕ) (K : Subgroup (Fin m → S)) [K.Normal] :
    ∃! surv : Finset (Fin m), ∀ x : Fin m → S, x ∈ K ↔ ∀ b ∈ surv, x b = 1 := by
  sorry

/-- **Section 5 (Proposition 5.2 — concrete equivariant Schur evaluation and induction):** -/
theorem schur_eval_and_induced_equiv_stmt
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
  sorry

/-! ### Part III — All Ten Numbered Results of the Paper -/

theorem lem_2_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {K : NF.Field} (W : U.Plane K) (hW : U.IsAdmissiblePlane W) :
    ∃ c : U.AbelianCut W,
      U.IsValidMarkedCut c ∧
      U.cutDimB c = U.cutDegreeD c * U.cutDegZ c ∧
      U.cutDegE c = U.cutDimB c := by
  sorry

theorem thm_3_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine))
    (L : NF.Field) (fd : NF.FiniteData)
    (hP : ∀ p ∈ planes, U.IsAdmissiblePlane p.2)
    (hL : NF.IsSufficientlyLargeGalois L
      (planes.map Sigma.fst ++ heckes.map Sigma.fst)
      (requiredFiniteData U planes heckes fd)) :
    ∃ G : GlobalMeasGroup NF L,
      U.HasSimultaneousPolyAgreement G planes heckes (requiredFiniteData U planes heckes fd) ∧
      ∀ (D : NF.Field) (hDL : NF.Extends D L) (V : FinUnitaryRep (G.subHD D hDL)),
        IsO_SqrtLog (fun x => ∑ v ∈ (NF.primes D).primesUpTo x, measBTrace G D hDL V v 1) ∧
        IsO_SqrtLogSq (weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V)) ∧
        ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn
          (eulerLogPartialOf (NF.primes D) (measBTrace G D hDL V)) F Filter.atTop halfPlaneHalf := by
  sorry

/-- **Theorem 3.1 (family-specific verification step, TeX 588--598):**
Consumes a faithful ambient marked restriction family `A : AmbientMarkedFamilyData U G planes heckes`
(required even for empty lists!), proves all plane and Hecke-line crossings, and derives BOTH
`MarkedFamilyConditions U G planes heckes` AND `U.HasPolyReturnTransfer G planes heckes
(requiredFiniteData U planes heckes fd)`. -/
theorem thm_3_1_marked_family_conditions {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {L : NF.Field} (G : GlobalMeasGroup NF L)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)) (fd : NF.FiniteData)
    (hL : NF.IsSufficientlyLargeGalois L
      (planes.map Sigma.fst ++ heckes.map Sigma.fst)
      (requiredFiniteData U planes heckes fd))
    (A : AmbientMarkedFamilyData U G planes heckes) :
    Nonempty (MarkedFamilyConditions U G planes heckes) ∧
    U.HasPolyReturnTransfer G planes heckes (requiredFiniteData U planes heckes fd) := by
  sorry

theorem prop_4_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (X : MixedProduct NF D) :
    Nonempty (WitnessDecomposition U X) := by
  sorry

theorem prop_4_2 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) :
    Function.Bijective (U.cycleClassMap X j) ∧
    U.cycleRank X j = U.etaleFixedDim X j := by
  sorry

/-- **Proposition 4.2 (pure Mathlib specialization-comparison & descent deduction, TeX 813--840):**
From an injective equivariant geometric cycle map `S.cycleMapExtLin`, comparison images spanning
`S.EtaleSpaceExt`, spreading range membership for algebraic Hodge classes, and the proved Hodge
inclusion `U.HodgeClasses X j ≤ U.AlgHodgeClasses X j`, proves surjectivity of `S.cycleMapExtLin`
and descends to `U.cycleClassMap X j`. -/
theorem prop_4_2_specialization_comparison {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) (A : AbelianRetraction U X j)
    (S : SpecializedCycleComparisonData U X j A)
    (hHodge : U.HodgeClasses X j ≤ U.AlgHodgeClasses X j) :
    Function.Bijective (U.cycleClassMap X j) ∧
    U.cycleRank X j = U.etaleFixedDim X j := by
  sorry

theorem lem_5_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    ∃ lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i),
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧ U.AreCoherentOrbitLifts T lifts := by
  sorry

theorem prop_5_2 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    U.IsSemisimple T ∧
    ∃ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o),
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧
      U.AreCoherentOrbitLifts T lifts ∧
      ∀ o, U.heckeWeight (orbits o).hecke = U.weight T - (U.orbitHighestWeightSum T o : ℤ) ∧
        Set.Finite (Set.range (orbits o).R_rep) := by
  sorry

theorem lem_6_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    ∃ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o)
      (L : NF.Field) (hDL : NF.Extends D L)
      (G : GlobalMeasGroup NF L) (V : FinUnitaryRep (G.subHD D hDL)),
      let planes : List (Sigma U.Plane) :=
        (List.finRange (U.numIdeals T)).map (fun i => ⟨U.idealStabilizerField T i, lifts i⟩)
      let heckes : List (Sigma U.HeckeLine) :=
        (List.finRange (U.numOrbits T)).map (fun o => ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩)
      let baseFd := NF.combineFiniteData
        (U.finiteDataOf T ::
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).R_finiteData) ++
          (List.finRange (U.numOrbits T)).map (fun o => (orbits o).case3FiniteData))
      let reqFd := requiredFiniteData U planes heckes baseFd
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧
      U.AreCoherentOrbitLifts T lifts ∧
      NF.IsSufficientlyLargeGalois L
        (D :: (List.finRange (U.numIdeals T)).map (U.idealWitnessField T) ++
          planes.map Sigma.fst ++ heckes.map Sigma.fst) reqFd ∧
      U.HasSimultaneousPolyAgreement G planes heckes reqFd ∧
      HasFullProductSO3Image U G T ∧
      HasFullProductSU2Image U G T ∧
      G.measFixedDim D hDL V = eInv U T ∧
      (∀ (v : (NF.primes D).Prime) (ω : G.SampleSpace (NF.lyingOver D v)) (j : ℕ),
        NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
        LinearMap.trace ℂ V.Space (V.toLin ((G.frobElem D hDL v ω) ^ j)) =
          U.normFrobTrace T v j) ∧
      (∀ v j, NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
        G.measExpectedTrace D hDL V v j = U.normFrobTrace T v j) ∧
      IsO_SqrtLog (primeSum U T) ∧
      IsO_SqrtLogSq (repWeightedPowerSum U T) ∧
      ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (repEulerLogPartial U T) F Filter.atTop halfPlaneHalf := by
  sorry

theorem thm_1_2 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    U.IsSemisimple T ∧
    IsO_SqrtLog (primeSum U T) ∧
    IsO_SqrtLogSq (repWeightedPowerSum U T) ∧
    HasHolomorphicNonvanishingExtensionHalf
      (fun s => U.incompleteL T (s + (U.weight T : ℂ) / 2) /
        ((NF.primes D).zeta s) ^ (eInv U T)) := by
  sorry

/-- **Theorem 1.3 (Joint Sato--Tate over any number field):**
On ONE single ambient group `J.G = d(ℂˣ) · K_ker` with actual kernel `K_ker = ker χ_cyc`
(`J.hχ_ker_iff`), compact topological `J.C ≤ K_ker`, faithful defining list `(J.defRep i)` with
exact compact representation occurrence (`J.hexact_rep_decomp`) and Peter--Weyl density
(`J.hdefining_char_dense`), and normalized Haar (`J.hhaar_one : J.haarInt 1 = 1`):
`(i)` For **EVERY continuous finite-dimensional unitary representation** `W : FinUnitaryRep J.C`,
`∑_{q_v ≤ x, Frob_v ∈ B} Tr(W(k_v)) = π_D^S(x) ∫_C 1_B Tr(W) + O(√x log(2x))`,
`(ii)` whenever `B.Nonempty`, conditional Haar convergence for EVERY `W : FinUnitaryRep J.C`, AND
`(iii)` whenever `B.Nonempty`, for **EVERY continuous class function** `f : J.C → ℂ`
(`Continuous f` and `∀ g x : J.C, f (g * x * g⁻¹) = f x`), the filtered conditional average
converges to `∫_B f dk / (|B| / |Δ|)`! -/
theorem thm_1_3 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (J : JointSatoTateData U D) :
    (∀ W : FinUnitaryRep J.C,
      IsO_SqrtLog (fun x => J.sumRepB W x - ((NF.primes D).piCount x : ℂ) * J.haarIntegralRepB W)) ∧
    (J.B.Nonempty → ∀ W : FinUnitaryRep J.C,
      Filter.Tendsto (fun x : ℝ => J.sumRepB W x / (J.sumOneB x : ℂ))
        Filter.atTop (nhds (J.haarIntegralRepB W / (J.haarMeasureB : ℂ)))) ∧
    (J.B.Nonempty →
      ∀ (f : J.C → ℂ), Continuous f → (∀ g x : J.C, f (g * x * g⁻¹) = f x) →
        Filter.Tendsto
          (fun x =>
            (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
              f (J.kAt v)) / (J.sumOneB x : ℂ))
          Filter.atTop
          (nhds (J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * f y) /
            (J.haarMeasureB : ℂ)))) := by
  sorry

theorem thm_1_1 {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (X : MixedProduct NF D) (j : ℕ) (_hj : j ≤ X.dim) :
    HasPoleOrderAt (U.incompleteL (U.cohomRep X j)) ((j : ℂ) + 1)
      (U.galoisFixedDim (U.cohomRep X j) (j : ℤ)) ∧
    U.galoisFixedDim (U.cohomRep X j) (j : ℤ) = U.cycleRank X j := by
  sorry

/-! ### Part IV — Closed Joint-Consistency (Genuine Rational Primes, Normalized Haar & Nonempty `B`) and Mixed-Model Witnesses -/

theorem non_vacuity_joint_consistency :
    ∃ (NF : NumberFieldSystem) (U : ArithmeticUniverse NF)
      (_ : CitedAndRealizationInputs U) (J : JointSatoTateData U NF.Q),
      J.B.Nonempty ∧
      J.haarInt (fun _ => 1) = 1 ∧
      ∀ p : (NF.primes NF.Q).Prime, Nat.Prime ((NF.primes NF.Q).norm p) := by
  sorry

theorem non_vacuity_mixed_models (NF : NumberFieldSystem) (D K_ell K_rm : NF.Field)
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
  sorry

end MixedSatoTate
