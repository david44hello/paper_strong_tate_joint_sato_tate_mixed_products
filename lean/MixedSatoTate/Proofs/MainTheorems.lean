-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import MixedSatoTate.Defs.ArithmeticModels
public import MixedSatoTate.Proofs.AlgebraicCoreProofs
public import MixedSatoTate.Proofs.AlgebraicDeductions
public import MixedSatoTate.Proofs.AnalyticCoreProofs
public import MixedSatoTate.Proofs.AnalyticDeductions
public import MixedSatoTate.Proofs.CycleTraceProofs
public import MixedSatoTate.Proofs.InducedRepCore
public import MixedSatoTate.Proofs.V6AlgebraHelpers
public import MixedSatoTate.Proofs.V6MathlibHelpers
public import MixedSatoTate.Proofs.V7Helpers
public import MixedSatoTate.Proofs.V8Helpers
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Proofs of all ten numbered results of the paper

Composes all pure-Mathlib core deductions directly on the arithmetic-geometric objects with `OI-1..OI-8`.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

open MixedSatoTate
open MixedSatoTate.InducedRep
open MixedSatoTate.AlgebraHelpers
open scoped TensorProduct

/-! ### Lemma 2.1 -/

theorem lem_2_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {K : NF.Field} (W : U.Plane K) (hW : U.IsAdmissiblePlane W) :
    ∃ c : U.AbelianCut W,
      U.IsValidMarkedCut c ∧
      U.cutDimB c = U.cutDegreeD c * U.cutDegZ c ∧
      U.cutDegE c = U.cutDimB c := by
  let F := ext.faltingsEndoData W hW
  have hsplit := unique_block_of_sq_rank_sum_one F.splitSupp F.blockRank
    F.hblockRank_pos F.hcorner_sq_sum
  have hsupp_ne : F.idempSupp.Nonempty := by
    rw [F.hidempSupp_eq]
    exact F.hsplitSupp_ne.image F.rationalFactor
  have hsupp_dim_one : ∀ f₁ ∈ F.idempSupp, ∀ f₂ ∈ F.idempSupp, f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂
    rw [F.hidempSupp_eq] at hf₁ hf₂
    rcases Finset.mem_image.mp hf₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨b₂, hb₂, rfl⟩
    exact congrArg F.rationalFactor (hsplit.1 b₁ hb₁ b₂ hb₂)
  rcases unique_block_support_of_dim_one F.idempSupp hsupp_ne hsupp_dim_one with
    ⟨f₀, hf₀_mem, hf₀_uniq⟩
  have hf₀_fix : ∀ g : F.G, F.action g f₀ = f₀ :=
    fun g => hf₀_uniq _ (F.hsupp_fixed g f₀ hf₀_mem)
  have hdim_eq_F : 2 * F.dimB = 2 * F.d * F.degZ := by
    rw [F.hbetti_Q_dim, F.hbetti_isotypic_rank]
    ring
  let E : EndomorphismBlockData := {
    Factor := F.Factor, G := F.G, action := F.action,
    action_one := F.action_one, action_mul := F.action_mul,
    fixed_subset_trivial := F.fixed_subset_trivial,
    f₀ := f₀, hf₀_fixed := hf₀_fix,
    d := F.d, hd_pos := F.hd_pos, degZ := F.degZ, hdegZ_pos := F.hdegZ_pos,
    dimB := F.dimB, hdim_eq := hdim_eq_F
  }
  have hblk := lem_2_1_simple_and_center_proof E
  have hgalZ : ∀ g z, F.galZ g z = z :=
    fun g => center_fixed_of_embedding_fixed F.ι F.hι_inj (F.galZ g) (F.hgalZ_ι g)
  have hrosZ : ∀ z, F.rosatiZ z = z :=
    center_fixed_of_embedding_fixed F.ι F.hι_inj F.rosatiZ F.hrosatiZ_ι
  have hsymM : ∀ m₁ m₂, F.B_M m₁ m₂ = F.B_M m₂ m₁ :=
    symmetric_factor_of_alternating_tensor F.B_M F.B_W F.hB_alt F.hW_alt F.hW_nz
  rcases ext.oddPlaceSplittingField W hW hblk.1 hblk.2 hgalZ hrosZ hsymM
      rosati_no_quaternion_factor_proof with
    ⟨c, hval, hd, hz, hdim, hdegE⟩
  have hdim_eq : U.cutDimB c = U.cutDegreeD c * U.cutDegZ c := by
    rw [hdim, hd, hz]; exact hblk.2
  exact ⟨c, hval, hdim_eq, by rw [hdegE, hdim_eq]⟩

/-! ### Theorem 3.1 -/

private lemma verify_plane_transport {NF : NumberFieldSystem} {L K : NF.Field}
    {G : GlobalMeasGroup NF L} {hKL : NF.Extends K L}
    {planeNormTrace planeNormDet : (NF.primes K).Prime → ℕ → ℂ}
    (P : PlaneTransportData G K hKL planeNormTrace planeNormDet) : P.Verified := by
  have hpath : ∀ (p : (NF.primes NF.Q).Prime) (ω : G.SampleSpace p) (m : ℕ) (j : G.GalGrp ⧸ G.subGal K hKL),
      arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) (G.proj (G.hElem p ω)) j m =
        (P.arrow p ω).κ (G.proj (G.hElem p ω) ^ m) j • P.hPow p ω m j :=
    fun p ω m j => arrow_path_block_pow_eq (P.arrow p ω) (P.hPow p ω) (G.proj (G.hElem p ω))
      (P.hκ_one p ω) (P.hPow_zero p ω) (P.hPow_step p ω) j m
  have hret_match : ∀ (p : (NF.primes NF.Q).Prime) (ω : G.SampleSpace p) (m : ℕ)
      (j : G.GalGrp ⧸ G.subGal K hKL),
      (G.proj (G.hElem p ω) ^ m) • j = j →
      let normArith := (P.arrow p ω).κ (G.proj (G.hElem p ω) ^ m) j • P.arithReturnSL2 p ω m j
      Matrix.trace (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) (G.proj (G.hElem p ω)) j m) =
        Matrix.trace normArith ∧
      Matrix.det (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) (G.proj (G.hElem p ω)) j m) =
        Matrix.det normArith := by
    intro p ω m j hj
    rw [hpath p ω m j]
    constructor
    · rw [Matrix.trace_smul, Matrix.trace_smul, P.harith_trace_eq p ω m j hj]
    · rw [Matrix.det_smul, Matrix.det_smul, P.hPow_det_one p ω m j,
        P.harith_det_one p ω m j hj]
  have hK_match : ∀ (v : (NF.primes K).Prime) (j : ℕ) (ω : G.SampleSpace (NF.lyingOver K v)),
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
      Matrix.det (P.ρH ((G.frobElem K hKL v ω) ^ j)) = planeNormDet v j := by
    intro v j ω hv_good
    let p := NF.lyingOver K v
    let a := G.proj (G.hElem p ω)
    let m := NF.resDeg K v * j
    let base := G.orbitBase K hKL p ω v
    have hv_mem : v ∈ NF.fiberOf K p := (NF.hfiber K p v).mpr rfl
    have hfix : (a ^ m) • base = base := by
      have h1 := (G.horbit_fix K hKL p ω v hv_good hv_mem m base
        (G.horbit_base_mem K hKL p ω v hv_good hv_mem)).mpr
        (by rw [G.horbit_card K hKL p ω v hv_good hv_mem]; exact dvd_mul_right _ _)
      rwa [map_pow] at h1
    rcases P.hreturn_is_ρH v j ω hv_good with ⟨Umat, ⟨uU, huU⟩, hconj⟩
    have hU_eq : arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a base m =
        uU.1 * P.ρH ((G.frobElem K hKL v ω) ^ j) * uU.2 := by
      rw [hpath p ω m base]
      have hmul := congrArg (fun M => M * uU.2) hconj
      rw [Matrix.mul_assoc, ← huU, uU.3, Matrix.mul_one] at hmul
      exact hmul
    have htr_eq : Matrix.trace (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a base m) =
        Matrix.trace (P.ρH ((G.frobElem K hKL v ω) ^ j)) := by
      rw [hU_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, uU.4, Matrix.one_mul]
    have hdet_eq : Matrix.det (arrowPathBlockPow (P.arrow p ω) (P.hPow p ω) a base m) =
        Matrix.det (P.ρH ((G.frobElem K hKL v ω) ^ j)) := by
      rw [hU_eq, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det uU.1), mul_assoc,
        ← Matrix.det_mul, uU.3, Matrix.det_one, mul_one]
    have hm := hret_match p ω m base hfix
    have hb := P.hplane_return_bind v j ω hv_good
    exact ⟨htr_eq, hdet_eq, htr_eq.symm.trans (hm.1.trans hb.1), hdet_eq.symm.trans (hm.2.trans hb.2)⟩
  refine ⟨fun p ω m => ⟨fun b i =>
    crossing_identity_pow (P.arrow p ω) (P.hPow p ω) (P.rPow p ω) (P.γPow' p ω)
      (G.proj (G.hElem p ω)) (P.hκ_one p ω) (P.hPow_zero p ω) (P.hPow_step p ω)
      (P.hγ_cross_pow p ω) (P.h_comp_pow p ω) m b i,
    fun j hj => hret_match p ω m j hj⟩, hK_match, ?_⟩
  -- Simultaneous polynomial transfer (`trace` and `det`) to EVERY extension `K ⊆ D ⊆ L` outside `badPrimes`:
  intro D hKD hDL w j ω hw_good
  let v := NF.relLyingOver hKD w
  let f := NF.relResDeg hKD w
  let ωK : G.SampleSpace (NF.lyingOver K v) := Eq.ndrec ω (NF.hlyingOver_comp hKD w).symm
  let hD_in_K : G.subHD K hKL :=
    ⟨(G.frobElem D hDL w ω).1, G.hsubGal_anti hKD hDL (G.frobElem D hDL w ω).2⟩
  rcases G.hfrob_tower_conj hKD hDL w ω hw_good with ⟨u, hu_eq⟩
  have hconj : hD_in_K = u * ((G.frobElem K hKL v ωK) ^ f) * u⁻¹ :=
    Subtype.ext hu_eq
  have hconj_pow : hD_in_K ^ j = u * ((G.frobElem K hKL v ωK) ^ (f * j)) * u⁻¹ := by
    rw [hconj, conj_pow, ← pow_mul]
  have hmat_conj : P.ρH (hD_in_K ^ j) =
      P.ρH u * P.ρH ((G.frobElem K hKL v ωK) ^ (f * j)) * P.ρH u⁻¹ := by
    rw [hconj_pow, map_mul, map_mul]
  have hinv_cancel : P.ρH u⁻¹ * P.ρH u = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hinv_cancel_r : P.ρH u * P.ρH u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hv_good : NF.lyingOver K v ∉ G.badPrimes := by
    rwa [NF.hlyingOver_comp hKD w]
  have hK := hK_match v (f * j) ωK hv_good
  constructor
  · rw [hmat_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv_cancel, Matrix.one_mul]
    exact hK.2.2.1
  · rw [hmat_conj, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det (P.ρH u)), mul_assoc,
      ← Matrix.det_mul, hinv_cancel_r, Matrix.det_one, mul_one]
    exact hK.2.2.2

private lemma verify_hecke_transport {NF : NumberFieldSystem} {L K : NF.Field}
    {G : GlobalMeasGroup NF L} {hKL : NF.Extends K L}
    {w : ℤ} {heckeArithVal : (NF.primes K).Prime → ℕ → ℂ}
    (H : HeckeTransportData G K hKL w heckeArithVal) : H.Verified := by
  intro D hKD hDL wp j ω hwp_good
  dsimp only
  let v := NF.relLyingOver hKD wp
  let f := NF.relResDeg hKD wp
  let ωK : G.SampleSpace (NF.lyingOver K v) := Eq.ndrec ω (NF.hlyingOver_comp hKD wp).symm
  let hD_in_K : G.subHD K hKL :=
    ⟨(G.frobElem D hDL wp ω).1, G.hsubGal_anti hKD hDL (G.frobElem D hDL wp ω).2⟩
  rcases G.hfrob_tower_conj hKD hDL wp ω hwp_good with ⟨u, hu_eq⟩
  have hconj_pow : hD_in_K ^ j = u * ((G.frobElem K hKL v ωK) ^ (f * j)) * u⁻¹ := by
    have hconj : hD_in_K = u * ((G.frobElem K hKL v ωK) ^ f) * u⁻¹ := Subtype.ext hu_eq
    rw [hconj, conj_pow, ← pow_mul]
  have hchar_eq : H.measChar (hD_in_K ^ j) = H.measChar ((G.frobElem K hKL v ωK) ^ (f * j)) := by
    rw [hconj_pow, map_mul, map_mul, map_inv]
    apply Subtype.ext; apply Units.ext
    simp [mul_comm, mul_left_comm]
  have hv_good : NF.lyingOver K v ∉ G.badPrimes := by
    rwa [NF.hlyingOver_comp hKD wp]
  change (((H.measChar (hD_in_K ^ j)).1 : ℂˣ) : ℂ) = _
  rw [hchar_eq, H.hnorm_match v (f * j) ωK hv_good, NF.hrelNorm_pow hKD wp]
  congr 1
  have hqv_pos : (0 : ℝ) < ((NF.primes K).norm v : ℝ) := by
    have := (NF.primes K).hnorm_ge_two v; exact_mod_cast (show 0 < (NF.primes K).norm v by omega)
  have hqv_ne : (((NF.primes K).norm v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqv_pos)
  have hL : (((NF.primes K).norm v : ℕ) : ℂ) ^ (-((f * j : ℕ) : ℂ) * (w : ℂ) / 2) =
      Complex.exp (Complex.log (((NF.primes K).norm v : ℝ) : ℂ) * (-(f : ℂ) * (j : ℂ) * (w : ℂ) / 2)) := by
    rw [show (((NF.primes K).norm v : ℕ) : ℂ) = (((NF.primes K).norm v : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero hqv_ne]
    congr 1; push_cast; ring
  have hR : ((((NF.primes K).norm v) ^ f : ℕ) : ℂ) ^ (-(j : ℂ) * (w : ℂ) / 2) =
      Complex.exp (Complex.log (((NF.primes K).norm v : ℝ) : ℂ) * (-(f : ℂ) * (j : ℂ) * (w : ℂ) / 2)) := by
    have hpow_real : ((((NF.primes K).norm v) ^ f : ℕ) : ℂ) =
        ((((NF.primes K).norm v : ℝ) ^ f : ℝ) : ℂ) := by push_cast; rfl
    have hpow_ne : ((((NF.primes K).norm v : ℝ) ^ f : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero f (ne_of_gt hqv_pos))
    rw [hpow_real, Complex.cpow_def_of_ne_zero hpow_ne,
      ← Complex.ofReal_log (pow_nonneg hqv_pos.le f), Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log hqv_pos.le]
    congr 1; ring
  exact hL.trans hR.symm

private lemma unitary_trace_norm_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (U : E ≃ₗᵢ[ℂ] E) :
    ‖LinearMap.trace ℂ E U.toLinearMap‖ ≤ (Module.finrank ℂ E : ℝ) := by
  let b := stdOrthonormalBasis ℂ E
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  calc ‖∑ i, LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap i i‖
      ≤ ∑ i, ‖LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap i i‖ := norm_sum_le _ _
    _ = ∑ i, ‖inner ℂ (b i) (U (b i))‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
        rfl
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ‖inner ℂ (b i) (U (b i))‖ ≤ ‖b i‖ * ‖U (b i)‖ := norm_inner_le_norm _ _
          _ = 1 * 1 := by rw [U.norm_map, b.orthonormal.1 i]
          _ = 1 := one_mul 1
    _ = (Module.finrank ℂ E : ℝ) := by simp

private lemma rationalInducedWeightedSum_diff_finite_isO_SqrtLogSq (PQ : PrimeData)
    [DecidableEq PQ.Prime] (bad : Finset PQ.Prime) (f₁ f₂ : PQ.Prime → ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hgood : ∀ p ∉ bad, ∀ m, 1 ≤ m → f₁ p m = f₂ p m)
    (hbd : ∀ p ∈ bad, ∀ m, 1 ≤ m → ‖f₁ p m - f₂ p m‖ ≤ B)
    (hf₂ : IsO_SqrtLogSq (rationalInducedWeightedSum PQ f₂)) :
    IsO_SqrtLogSq (rationalInducedWeightedSum PQ f₁) := by
  rcases hf₂ with ⟨C₂, hC₂, hbd₂⟩
  let S_log : ℝ := ∑ p ∈ bad, Real.log (PQ.norm p : ℝ)
  have hS_nn : 0 ≤ S_log := Finset.sum_nonneg fun p _ => by
    apply Real.log_nonneg; exact_mod_cast (le_trans (by norm_num) (PQ.hnorm_ge_two p))
  let C_bad : ℝ := (S_log * B + 1) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_bad_pos : 0 < C_bad := by positivity
  refine ⟨C₂ + C_bad, by linarith, fun x hx => ?_⟩
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (2 * x) := by
    have hexp : Real.exp 1 ≤ 2 * x := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
  have hlog_le : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log (2 * x) / Real.log 2 := by
    have hpow_nat : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 2 (by
        have h1 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
        omega)
    have hpow_real : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ : ℕ) ≤ 2 * x := by
      have h1 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpow_nat
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      push_cast at h1; linarith
    have hlg := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow] at hlg
    exact (le_div_iff₀ hlog2_pos).mpr hlg
  have hdiff : ‖rationalInducedWeightedSum PQ f₁ x - rationalInducedWeightedSum PQ f₂ x‖ ≤
      C_bad * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
    unfold rationalInducedWeightedSum
    rw [← Finset.sum_sub_distrib]
    have hsub_eq : (∑ p ∈ PQ.primesUpTo x,
        ((∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
            (Real.log (PQ.norm p : ℝ) : ℂ) * f₁ p m) -
         (∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
            (Real.log (PQ.norm p : ℝ) : ℂ) * f₂ p m))) =
      ∑ p ∈ (PQ.primesUpTo x).filter (· ∈ bad),
        ∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
          (Real.log (PQ.norm p : ℝ) : ℂ) * (f₁ p m - f₂ p m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (PQ.primesUpTo x) (· ∈ bad)]
      have hzero : (∑ p ∈ (PQ.primesUpTo x).filter (fun p => ¬ p ∈ bad),
          ((∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
              (Real.log (PQ.norm p : ℝ) : ℂ) * f₁ p m) -
           (∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
              (Real.log (PQ.norm p : ℝ) : ℂ) * f₂ p m))) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnb : p ∉ bad := (Finset.mem_filter.mp hp).2
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hgood p hnb m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub_eq]
    calc ‖∑ p ∈ (PQ.primesUpTo x).filter (· ∈ bad),
            ∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
              (Real.log (PQ.norm p : ℝ) : ℂ) * (f₁ p m - f₂ p m)‖
        ≤ ∑ p ∈ (PQ.primesUpTo x).filter (· ∈ bad),
            ∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
              ‖(Real.log (PQ.norm p : ℝ) : ℂ) * (f₁ p m - f₂ p m)‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ p ∈ (PQ.primesUpTo x).filter (· ∈ bad),
            ∑ _m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊), Real.log (PQ.norm p : ℝ) * B := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlog_nn : 0 ≤ Real.log (PQ.norm p : ℝ) := by
            apply Real.log_nonneg; exact_mod_cast (le_trans (by norm_num) (PQ.hnorm_ge_two p))
          calc (∑ m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
                ‖(Real.log (PQ.norm p : ℝ) : ℂ) * (f₁ p m - f₂ p m)‖)
              ≤ ∑ _m ∈ (Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter (fun m => (PQ.norm p : ℝ) ^ m ≤ x),
                  Real.log (PQ.norm p : ℝ) * B := by
                refine Finset.sum_le_sum fun m hm => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
                exact mul_le_mul_of_nonneg_left
                  (hbd p (Finset.mem_filter.mp hp).2 m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) hlog_nn
            _ ≤ ∑ _m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊), Real.log (PQ.norm p : ℝ) * B :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ bad, (Nat.log 2 ⌊x⌋₊ : ℝ) * (Real.log (PQ.norm p : ℝ) * B) := by
          have hcard : ∀ p, (∑ _m ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊), Real.log (PQ.norm p : ℝ) * B) =
              (Nat.log 2 ⌊x⌋₊ : ℝ) * (Real.log (PQ.norm p : ℝ) * B) := fun p => by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          simp_rw [hcard]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
            (fun p _ _ => by
              have hlog_nn : 0 ≤ Real.log (PQ.norm p : ℝ) := by
                apply Real.log_nonneg; exact_mod_cast (le_trans (by norm_num) (PQ.hnorm_ge_two p))
              positivity)
      _ = (Nat.log 2 ⌊x⌋₊ : ℝ) * (S_log * B) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (Real.log (2 * x) / Real.log 2) * (S_log * B + 1) := by
          have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * (S_log * B) ≤
              (Real.log (2 * x) / Real.log 2) * (S_log * B) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
          have h2 : 0 ≤ Real.log (2 * x) / Real.log 2 := by positivity
          linarith
      _ = C_bad * Real.log (2 * x) := by dsimp only [C_bad]; ring
      _ ≤ C_bad * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
          have h1 : Real.log (2 * x) ≤ (Real.log (2 * x)) ^ 2 := by nlinarith
          have h2 : (Real.log (2 * x)) ^ 2 ≤ Real.sqrt x * (Real.log (2 * x)) ^ 2 := by nlinarith
          nlinarith
  calc ‖rationalInducedWeightedSum PQ f₁ x‖
      = ‖rationalInducedWeightedSum PQ f₂ x +
          (rationalInducedWeightedSum PQ f₁ x - rationalInducedWeightedSum PQ f₂ x)‖ := by ring_nf
    _ ≤ ‖rationalInducedWeightedSum PQ f₂ x‖ +
        ‖rationalInducedWeightedSum PQ f₁ x - rationalInducedWeightedSum PQ f₂ x‖ := norm_add_le _ _
    _ ≤ C₂ * Real.sqrt x * (Real.log (2 * x)) ^ 2 + C_bad * Real.sqrt x * (Real.log (2 * x)) ^ 2 :=
        add_le_add (hbd₂ x hx) hdiff
    _ = (C₂ + C_bad) * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by ring

/-- **Theorem 3.1 family-specific verification step (`TeX 588--598`):**
Consumes a faithful ambient marked restriction family `A : AmbientMarkedFamilyData U G planes heckes`
(required even for empty lists!), proves all plane and Hecke-line crossings (`verify_plane_transport`,
`verify_hecke_transport`), and derives BOTH `MarkedFamilyConditions U G planes heckes` AND
`U.HasPolyReturnTransfer G planes heckes (requiredFiniteData U planes heckes fd)`. -/
theorem thm_3_1_marked_family_conditions_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {L : NF.Field} (G : GlobalMeasGroup NF L)
    (planes : List (Sigma U.Plane)) (heckes : List (Sigma U.HeckeLine)) (fd : NF.FiniteData)
    (hL : NF.IsSufficientlyLargeGalois L
      (planes.map Sigma.fst ++ heckes.map Sigma.fst)
      (requiredFiniteData U planes heckes fd))
    (A : AmbientMarkedFamilyData U G planes heckes) :
    Nonempty (MarkedFamilyConditions U G planes heckes) ∧
    U.HasPolyReturnTransfer G planes heckes (requiredFiniteData U planes heckes fd) := by
  have hVerP_idx : ∀ i : Fin planes.length, (A.planeData i).Verified :=
    fun i => verify_plane_transport (A.planeData i)
  have hVerH_idx : ∀ j : Fin heckes.length, (A.heckeData j).Verified :=
    fun j => verify_hecke_transport (A.heckeData j)
  have hVerP : ∀ p ∈ planes, ∃ (hKL : NF.Extends p.1 L)
      (P : PlaneTransportData G p.1 hKL (U.planeNormFrobTrace p.2) (U.planeNormFrobDet p.2)), P.Verified := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    exact ⟨A.planeExt ⟨i, hi⟩, A.planeData ⟨i, hi⟩, hVerP_idx ⟨i, hi⟩⟩
  have hVerH : ∀ h ∈ heckes, ∃ (hKL : NF.Extends h.1 L)
      (H : HeckeTransportData G h.1 hKL (U.heckeWeight h.2) (U.heckeRawArithVal h.2)), H.Verified := by
    intro h hh
    rcases List.mem_iff_getElem.mp hh with ⟨j, hj, rfl⟩
    exact ⟨A.heckeExt ⟨j, hj⟩, A.heckeData ⟨j, hj⟩, hVerH_idx ⟨j, hj⟩⟩
  refine ⟨⟨{
    hell_bad := A.hell_bad
    hplane_bad := A.hplane_bad
    hhecke_bad := A.hhecke_bad
    hVerP := hVerP
    hVerH := hVerH
    hchenRM_def41 := ext.chenRM_ambient_to_def41 G planes heckes A hVerP_idx hVerH_idx
    hsupport_gen := ext.chenRM_prop42_support_algSpectra G planes heckes A hVerP_idx hVerH_idx
  }⟩, ext.polyReturnTransfer_of_verified_crossings G planes heckes fd hL A hVerP_idx hVerH_idx⟩

theorem thm_3_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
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
  let G := ext.markedFamilyGroup planes heckes L fd hP hL
  rcases ext.rawMarkedFamilyTransport planes heckes L fd hP hL with ⟨A⟩
  rcases thm_3_1_marked_family_conditions_proof U ext G planes heckes fd hL A with
    ⟨hMFC, htransfer⟩
  have hGoelRM := ext.goelRMOfMarkedFamilyConditions G planes heckes hMFC
  rcases hMFC with ⟨MFC⟩
  have hpoly : U.HasSimultaneousPolyAgreement G planes heckes (requiredFiniteData U planes heckes fd) :=
    ⟨MFC.hell_bad, MFC.hplane_bad, MFC.hhecke_bad, MFC.hVerP, MFC.hVerH, htransfer⟩
  refine ⟨G, hpoly, fun D hDL V => ?_⟩
  let R := G.cosetReps D hDL
  let W_ind : FinUnitaryRep G.H := indComplUnitaryRep G.hproj_cont R V
  have hfree : ∀ f : W_ind.Space, (∀ h : G.H, W_ind.toLin h f = f) → f = 0 :=
    indComplAction_fixed_free R V
  have hQ_raw := hGoelRM W_ind hfree
  -- Step 1: Pointwise orbit-length trace evaluation for every good prime `p ∉ G.badPrimes`:
  have hpointwise : ∀ (p : (NF.primes NF.Q).Prime) (_hp : p ∉ G.badPrimes) (m : ℕ) (ω : G.SampleSpace p),
      LinearMap.trace ℂ W_ind.Space (W_ind.toLin (G.hElem p ω ^ m)) =
        ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
          (NF.resDeg D v : ℂ) *
            (LinearMap.trace ℂ V.Space
                (V.toLin ((cocycle R (G.hElem p ω ^ NF.resDeg D v) (G.orbitBase D hDL p ω v)) ^
                  (m / NF.resDeg D v))) -
              (Module.finrank ℂ V.fixedSub : ℂ)) := by
    intro p hp m ω
    change LinearMap.trace ℂ (IndHilbertSpace V) (indComplAction R V (G.hElem p ω ^ m)) = _
    rw [trace_indComplAction R V (G.hElem p ω ^ m)]
    rw [← G.horbit_cover D hDL p ω hp, Finset.filter_biUnion]
    rw [Finset.sum_biUnion (by
      intro v₁ hv₁ v₂ hv₂ hne
      exact Finset.disjoint_filter_filter (G.horbit_disjoint D hDL p ω hp hv₁ hv₂ hne))]
    have horb_term : ∀ v ∈ NF.fiberOf D p,
        (∑ c ∈ (G.orbitOf D hDL p ω v).filter (fun c => G.proj (G.hElem p ω ^ m) • c = c),
          LinearMap.trace ℂ V.complSub (V.complAction (cocycle R (G.hElem p ω ^ m) c))) =
        if NF.resDeg D v ∣ m then
          (NF.resDeg D v : ℂ) *
            (LinearMap.trace ℂ V.Space
                (V.toLin ((cocycle R (G.hElem p ω ^ NF.resDeg D v) (G.orbitBase D hDL p ω v)) ^
                  (m / NF.resDeg D v))) -
              (Module.finrank ℂ V.fixedSub : ℂ))
        else 0 := by
      intro v hv
      have heval := orbit_sum_trace_compl R V (G.hElem p ω) m
        (G.orbitOf D hDL p ω v) (G.orbitBase D hDL p ω v)
        (G.horbit_base_mem D hDL p ω v hp hv)
        (G.horbit_gen D hDL p ω v hp hv)
        (fun c hc => G.horbit_fix D hDL p ω v hp hv m c hc)
        (G.horbit_period D hDL p ω v hp hv)
      rwa [G.horbit_card D hDL p ω v hp hv] at heval
    rw [Finset.sum_congr rfl horb_term, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  -- Step 2: Take normalized expectation `G.expect p` at every good prime `p ∉ G.badPrimes`:
  have hexpect_eq : ∀ (p : (NF.primes NF.Q).Prime) (_hp : p ∉ G.badPrimes) (m : ℕ),
      G.expect p (fun ω =>
        LinearMap.trace ℂ W_ind.Space (W_ind.toLin (G.hElem p ω ^ m))) =
      ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
        (NF.resDeg D v : ℂ) * measBTrace G D hDL V v (m / NF.resDeg D v) := by
    intro p hp m
    have hfun : (fun ω =>
        LinearMap.trace ℂ W_ind.Space (W_ind.toLin (G.hElem p ω ^ m))) =
        fun ω => ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
          (NF.resDeg D v : ℂ) *
            (LinearMap.trace ℂ V.Space
                (V.toLin ((cocycle R (G.hElem p ω ^ NF.resDeg D v) (G.orbitBase D hDL p ω v)) ^
                  (m / NF.resDeg D v))) -
              (Module.finrank ℂ V.fixedSub : ℂ)) :=
      funext (hpointwise p hp m)
    rw [hfun, G.hexpect_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter, NF.hfiber] at hv
    rw [G.hexpect_const_mul]
    congr 1
    rcases hv.1 with rfl
    have hsub_expect : ∀ (f : G.SampleSpace (NF.lyingOver D v) → ℂ) (c : ℂ),
        G.expect (NF.lyingOver D v) (fun ω => f ω - c) = G.expect (NF.lyingOver D v) f - c := by
      intro f c
      have hpair : (fun ω => f ω - c) =
          fun ω => ∑ i : Fin 2, (if i = 0 then f ω else (-c) * (1 : ℂ)) := by
        funext ω; simp [Fin.sum_univ_two, sub_eq_add_neg]
      rw [hpair, G.hexpect_sum (NF.lyingOver D v) Finset.univ (fun i ω => if i = 0 then f ω else (-c) * 1)]
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [G.hexpect_const_mul, G.hexpect_one, mul_one, ← sub_eq_add_neg]
    exact hsub_expect _ (Module.finrank ℂ V.fixedSub : ℂ)
  -- Step 3: Exact `ℚ → D` prime-power reindexing + finite `G.badPrimes` discrepancy (`O(log(2x))`):
  have hW : IsO_SqrtLogSq (weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V)) := by
    let f₁ : (NF.primes NF.Q).Prime → ℕ → ℂ := fun p m =>
      ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
        (NF.resDeg D v : ℂ) * measBTrace G D hDL V v (m / NF.resDeg D v)
    let f₂ : (NF.primes NF.Q).Prime → ℕ → ℂ := fun p m =>
      G.expect p (fun ω => LinearMap.trace ℂ W_ind.Space (W_ind.toLin (G.hElem p ω ^ m)))
    have hreindex : weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V) =
        rationalInducedWeightedSum (NF.primes NF.Q) f₁ := by
      funext x
      exact orbit_induced_sum_reindex (NF.primes NF.Q) (NF.primes D) (NF.lyingOver D) (NF.fiberOf D)
        (NF.hfiber D) (NF.resDeg D) (NF.hresDeg_pos D) (NF.hnorm_pow D) (measBTrace G D hDL V) x
    rw [hreindex]
    let B_V : ℝ := (Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.fixedSub : ℝ)
    let B_bad : ℝ :=
      (∑ p ∈ G.badPrimes, ∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_V) +
        (Module.finrank ℂ W_ind.Space : ℝ)
    refine rationalInducedWeightedSum_diff_finite_isO_SqrtLogSq (NF.primes NF.Q) G.badPrimes f₁ f₂
      B_bad (by positivity) (fun p hp m _ => (hexpect_eq p hp m).symm) ?_ hQ_raw
    intro p hp m _
    have hf₂_bd : ‖f₂ p m‖ ≤ (Module.finrank ℂ W_ind.Space : ℝ) :=
      G.hexpect_norm_le p _ _ (Nat.cast_nonneg _) fun ω =>
        unitary_trace_norm_le_finrank (W_ind.ρ (G.hElem p ω ^ m))
    have hf₁_bd : ‖f₁ p m‖ ≤ ∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_V := by
      calc ‖f₁ p m‖
          ≤ ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
              ‖(NF.resDeg D v : ℂ) * measBTrace G D hDL V v (m / NF.resDeg D v)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
              (NF.resDeg D v : ℝ) * B_V := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [norm_mul, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            unfold measBTrace GlobalMeasGroup.measExpectedTrace GlobalMeasGroup.measFixedDim
            calc ‖G.expect _ _ - (Module.finrank ℂ V.fixedSub : ℂ)‖
                ≤ ‖G.expect _ _‖ + ‖(Module.finrank ℂ V.fixedSub : ℂ)‖ := norm_sub_le _ _
              _ ≤ (Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.fixedSub : ℝ) := by
                  rw [Complex.norm_natCast]
                  exact add_le_add_left
                    (G.hexpect_norm_le _ _ _ (Nat.cast_nonneg _) fun ω =>
                      unitary_trace_norm_le_finrank (V.ρ ((G.frobElem D hDL v ω) ^ (m / NF.resDeg D v)))) _
        _ ≤ ∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_V :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hp_le : (∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_V) ≤
        ∑ q ∈ G.badPrimes, ∑ v ∈ NF.fiberOf D q, (NF.resDeg D v : ℝ) * B_V :=
      Finset.single_le_sum (f := fun q => ∑ v ∈ NF.fiberOf D q, (NF.resDeg D v : ℝ) * B_V)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hp
    calc ‖f₁ p m - f₂ p m‖ ≤ ‖f₁ p m‖ + ‖f₂ p m‖ := norm_sub_le _ _
      _ ≤ B_bad := by linarith
  -- Step 4: Abel summation by parts -> `O(√x log(2x))`:
  have hdecomp : ∀ x,
      (fun y => if 2 ≤ y then weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V) y else 0) x =
      (∑ v ∈ (NF.primes D).primesUpTo x,
        (Real.log ((NF.primes D).norm v : ℝ) : ℂ) * measBTrace G D hDL V v 1) +
      (fun y => if 2 ≤ y then higherPowerTailOf (NF.primes D) (measBTrace G D hDL V) y else 0) x := by
    intro x
    by_cases hx : 2 ≤ x
    · simp only [hx, ↓reduceIte]
      exact weighted_power_sum_decomp (NF.primes D) (measBTrace G D hDL V) x hx
    · simp only [hx, ↓reduceIte, add_zero]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have hle : ((NF.primes D).norm v : ℝ) ≤ x := ((NF.primes D).hprimes_mem x v).mp hv
      have h2 : (2 : ℝ) ≤ ((NF.primes D).norm v : ℝ) := by exact_mod_cast (NF.primes D).hnorm_ge_two v
      linarith
  have hW' : IsO_SqrtLogSq
      (fun y => if 2 ≤ y then weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V) y else 0) := by
    rcases hW with ⟨C, hC, hbd⟩
    exact ⟨C, hC, fun x hx => by simp only [hx, ↓reduceIte]; exact hbd x hx⟩
  have hH' : IsO_Sqrt
      (fun y => if 2 ≤ y then higherPowerTailOf (NF.primes D) (measBTrace G D hDL V) y else 0) := by
    rcases G.hmeas_higher_chebyshev D hDL V with ⟨C, hC, hbd⟩
    exact ⟨C, hC, fun x hx => by simp only [hx, ↓reduceIte]; exact hbd x hx⟩
  have hprime1 : IsO_SqrtLog (fun x => ∑ v ∈ (NF.primes D).primesUpTo x, measBTrace G D hDL V v 1) :=
    abel_partial_summation_prime_bound (NF.primes D) (fun v => measBTrace G D hDL V v 1)
      (fun y => if 2 ≤ y then weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V) y else 0)
      (fun y => if 2 ≤ y then higherPowerTailOf (NF.primes D) (measBTrace G D hDL V) y else 0)
      hdecomp hW' hH'
  -- Step 5: Local uniform convergence on `Re s > 1/2`:
  have hdir : ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn
      (eulerLogPartialOf (NF.primes D) (measBTrace G D hDL V)) F Filter.atTop halfPlaneHalf :=
    dirichlet_log_locally_uniform_of_prime_bound (NF.primes D) (measBTrace G D hDL V)
      hprime1 (G.hmeas_trace_bounded D hDL V) (NF.primes D).hpi_linear_bound
  exact ⟨hprime1, hW, hdir⟩

/-! ### Proposition 4.1 (Per-factor Künneth assembly over common finite-index normal subgroups) -/

/-- Pure-Mathlib normality of the intersection `N₁ ⊓ N₂` of two normal subgroups. -/
private lemma normalInf {G : Type*} [Group G] (N₁ N₂ : Subgroup G)
    [N₁.Normal] [N₂.Normal] : (N₁ ⊓ N₂).Normal :=
  ⟨fun n hn g => ⟨Subgroup.Normal.conj_mem ‹_› n hn.1 g, Subgroup.Normal.conj_mem ‹_› n hn.2 g⟩⟩

/-- Pure-Mathlib finite index of the intersection `N₁ ⊓ N₂` of two finite-index subgroups. -/
private noncomputable abbrev fintypeQuotInf {G : Type*} [Group G] (N₁ N₂ : Subgroup G)
    [Fintype (G ⧸ N₁)] [Fintype (G ⧸ N₂)] : Fintype (G ⧸ (N₁ ⊓ N₂)) := by
  classical
  let f : (G ⧸ (N₁ ⊓ N₂)) → (G ⧸ N₁) × (G ⧸ N₂) :=
    Quotient.lift (fun g : G => ((g : G ⧸ N₁), (g : G ⧸ N₂))) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ N₁ ⊓ N₂ := QuotientGroup.leftRel_apply.mp hab
      exact Prod.ext (QuotientGroup.eq.mpr hmem.1) (QuotientGroup.eq.mpr hmem.2))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        have h1 : (a : G ⧸ N₁) = (b : G ⧸ N₁) := congrArg Prod.fst hxy
        have h2 : (a : G ⧸ N₂) = (b : G ⧸ N₂) := congrArg Prod.snd hxy
        exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  exact Fintype.ofInjective f hf_inj

/-- Helper: reindex `IsWitnessTensorWord` from `s₁` into `s₁ ++ s₂` (left embedding). -/
private lemma wit_append_left {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {N : Subgroup (U.GalGroup D)}
    (s₁ s₂ : List (Sigma U.Plane))
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : N →* (W →ₗ[ℂ] W)}
    (h : U.IsWitnessTensorWord (fun s : Fin s₁.length => (s₁[s]).1)
      (fun s : Fin s₁.length => (s₁[s]).2) N W ρW) :
    U.IsWitnessTensorWord (fun s : Fin (s₁ ++ s₂).length => ((s₁ ++ s₂)[s]).1)
      (fun s : Fin (s₁ ++ s₂).length => ((s₁ ++ s₂)[s]).2) N W ρW := by
  let ι : Fin s₁.length → Fin (s₁ ++ s₂).length :=
    fun s => ⟨s.1, by simp [List.length_append]; omega⟩
  refine U.hwit_reindex ι (fun s => ?_) h
  change s₁[s.1] = (s₁ ++ s₂)[s.1]
  exact (List.getElem_append_left s.2).symm

/-- Helper: reindex `IsWitnessTensorWord` from `s₂` into `s₁ ++ s₂` (right embedding). -/
private lemma wit_append_right {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {N : Subgroup (U.GalGroup D)}
    (s₁ s₂ : List (Sigma U.Plane))
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : N →* (W →ₗ[ℂ] W)}
    (h : U.IsWitnessTensorWord (fun s : Fin s₂.length => (s₂[s]).1)
      (fun s : Fin s₂.length => (s₂[s]).2) N W ρW) :
    U.IsWitnessTensorWord (fun s : Fin (s₁ ++ s₂).length => ((s₁ ++ s₂)[s]).1)
      (fun s : Fin (s₁ ++ s₂).length => ((s₁ ++ s₂)[s]).2) N W ρW := by
  let ι : Fin s₂.length → Fin (s₁ ++ s₂).length :=
    fun s => ⟨s₁.length + s.1, by simp [List.length_append]⟩
  refine U.hwit_reindex ι (fun s => ?_) h
  change s₂[s.1] = (s₁ ++ s₂)[s₁.length + s.1]
  rw [List.getElem_append_right (Nat.le_add_right s₁.length s.1)]
  congr 1; omega

/-- Helper: reindex `IsWitnessTensorWord` from `Fin 0` into `Fin ([] : List _).length`. -/
private lemma wit_nil_list {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {N : Subgroup (U.GalGroup D)}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : N →* (W →ₗ[ℂ] W)}
    (h : U.IsWitnessTensorWord Fin.elim0 (fun s => Fin.elim0 s) N W ρW) :
    U.IsWitnessTensorWord (fun s : Fin ([] : List (Sigma U.Plane)).length => (([] : List (Sigma U.Plane))[s]).1)
      (fun s : Fin ([] : List (Sigma U.Plane)).length => (([] : List (Sigma U.Plane))[s]).2) N W ρW :=
  U.hwit_reindex (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) h

/-- Binary Künneth assembly of two `SubgroupWitnessPresentation`s over `N_iso` via `N₁ ⊓ N₂`,
tensor products, and finite direct sums! -/
private noncomputable def kunnethCombineSubgroup {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} {N_iso : Subgroup (U.GalGroup D)}
    {C₁ C₂ : GradedCohomRep N_iso}
    (P₁ : SubgroupWitnessPresentation U D N_iso C₁)
    (P₂ : SubgroupWitnessPresentation U D N_iso C₂) :
    SubgroupWitnessPresentation U D N_iso (C₁.kunnethMul C₂) :=
  let N_both : Subgroup (U.GalGroup D) := P₁.N ⊓ P₂.N
  haveI : N_both.Normal := normalInf P₁.N P₂.N
  letI : Fintype (U.GalGroup D ⧸ N_both) := fintypeQuotInf P₁.N P₂.N
  let W_comb : GradedCohomRep N_both :=
    (P₁.Word.restrict inf_le_left).kunnethMul (P₂.Word.restrict inf_le_right)
  { slots := P₁.slots ++ P₂.slots
    hwitness := fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact P₁.hwitness p h1
      · exact P₂.hwitness p h2
    N := N_both
    hN_le := le_trans inf_le_left P₁.hN_le
    Word := W_comb
    hWord_wit := fun i => U.hwit_pi fun p =>
      U.hwit_tensor
        (wit_append_left P₁.slots P₂.slots (U.hwit_restrict inf_le_left (P₁.hWord_wit p.1)))
        (wit_append_right P₁.slots P₂.slots (U.hwit_restrict inf_le_right (P₂.hWord_wit (i - p.1))))
    incl := fun i =>
      { toFun := fun f p => TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1)) (f p)
        map_add' := fun f₁ f₂ => funext fun p => by
          change TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1)) (f₁ p + f₂ p) = _
          exact map_add _ _ _
        map_smul' := fun c f => funext fun p => by
          change TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1)) (c • f p) = _
          exact map_smul _ _ _ }
    proj := fun i =>
      { toFun := fun w p => TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1)) (w p)
        map_add' := fun w₁ w₂ => funext fun p => by
          change TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1)) (w₁ p + w₂ p) = _
          exact map_add _ _ _
        map_smul' := fun c w => funext fun p => by
          change TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1)) (c • w p) = _
          exact map_smul _ _ _ }
    hproj_incl := fun i f => funext fun p => by
      change (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1)) ∘ₗ
          TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))) (f p) = f p
      rw [← TensorProduct.map_comp]
      have h1 : P₁.proj p.1 ∘ₗ P₁.incl p.1 = LinearMap.id := LinearMap.ext (P₁.hproj_incl p.1)
      have h2 : P₂.proj (i - p.1) ∘ₗ P₂.incl (i - p.1) = LinearMap.id :=
        LinearMap.ext (P₂.hproj_incl (i - p.1))
      rw [h1, h2, TensorProduct.map_id, LinearMap.id_apply]
    hincl_eqv := fun i n f => funext fun p => by
      let n₁ : P₁.N := ⟨n.1, (inf_le_left : N_both ≤ P₁.N) n.2⟩
      let n₂ : P₂.N := ⟨n.1, (inf_le_right : N_both ≤ P₂.N) n.2⟩
      have hcomp :
          (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))).comp
            (TensorProduct.map (C₁.ρ p.1 ⟨n.1, le_trans inf_le_left P₁.hN_le n.2⟩)
              (C₂.ρ (i - p.1) ⟨n.1, le_trans inf_le_left P₁.hN_le n.2⟩)) =
          (TensorProduct.map (P₁.Word.ρ p.1 n₁) (P₂.Word.ρ (i - p.1) n₂)).comp
            (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
        exact congrArg₂ TensorProduct.map
          (LinearMap.ext fun v => P₁.hincl_eqv p.1 n₁ v)
          (LinearMap.ext fun v => P₂.hincl_eqv (i - p.1) n₂ v)
      exact congrArg (fun φ => φ (f p)) hcomp
    hproj_eqv := fun i n w => funext fun p => by
      let n₁ : P₁.N := ⟨n.1, (inf_le_left : N_both ≤ P₁.N) n.2⟩
      let n₂ : P₂.N := ⟨n.1, (inf_le_right : N_both ≤ P₂.N) n.2⟩
      have hcomp :
          (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))).comp
            (TensorProduct.map (P₁.Word.ρ p.1 n₁) (P₂.Word.ρ (i - p.1) n₂)) =
          (TensorProduct.map (C₁.ρ p.1 ⟨n.1, le_trans inf_le_left P₁.hN_le n.2⟩)
            (C₂.ρ (i - p.1) ⟨n.1, le_trans inf_le_left P₁.hN_le n.2⟩)).comp
            (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
        exact congrArg₂ TensorProduct.map
          (LinearMap.ext fun v => P₁.hproj_eqv p.1 n₁ v)
          (LinearMap.ext fun v => P₂.hproj_eqv (i - p.1) n₂ v)
      exact congrArg (fun φ => φ (w p)) hcomp }

/-- Assemble an `abelianMixed` factor from its geometric isogeny splitting over `N_iso`. -/
private noncomputable def assembleAbelianMixed {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) (D : NF.Field) (objId : ℕ)
    (fs : List (AbelianFactorModel NF)) :
    FactorWitnessPresentation U D [.abelianMixed objId fs] := by
  let A := ext.abelianMixedIsogeny D objId fs
  let presOfIdx : ∀ k : Fin fs.length, SubgroupWitnessPresentation U D A.N_iso (A.factorCohom k) :=
    fun k =>
      match h : fs[k] with
      | .elliptic id' K => ext.ellipticFactorWitness D objId fs k id' K h
      | .cmAbelian id' K d hd =>
        { slots := []
          hwitness := fun _ hm => nomatch hm
          N := A.N_iso
          hN_le := le_refl A.N_iso
          Word := A.factorCohom k
          hWord_wit := fun i => wit_nil_list (A.hcm_zero_slot k id' K d hd h i)
          incl := fun _ => LinearMap.id
          proj := fun _ => LinearMap.id
          hproj_incl := fun _ _ => rfl
          hincl_eqv := fun _ _ _ => rfl
          hproj_eqv := fun _ _ _ => rfl }
      | .selfAdjointRM id' K hK d hd =>
        ext.selfAdjointRMFactorWitness D objId fs k id' K hK d hd h
  let rec assembleRange : (ks : List (Fin fs.length)) →
      SubgroupWitnessPresentation U D A.N_iso (GradedCohomRep.kunnethList (ks.map A.factorCohom))
    | [] =>
      { slots := []
        hwitness := fun _ h => nomatch h
        N := A.N_iso
        hN_le := le_refl A.N_iso
        Word := GradedCohomRep.point A.N_iso
        hWord_wit := fun i => wit_nil_list (U.hwit_triv _ fun _ => by cases i <;> rfl)
        incl := fun _ => LinearMap.id
        proj := fun _ => LinearMap.id
        hproj_incl := fun _ _ => rfl
        hincl_eqv := fun _ _ _ => rfl
        hproj_eqv := fun _ _ _ => rfl }
    | k :: rest => kunnethCombineSubgroup (presOfIdx k) (assembleRange rest)
  let P_list := assembleRange (List.finRange fs.length)
  exact
    { slots := P_list.slots
      hwitness := P_list.hwitness
      N := P_list.N
      hN_normal := P_list.hN_normal
      hN_finIdx := P_list.hN_finIdx
      Word := P_list.Word
      hWord_wit := P_list.hWord_wit
      incl := fun i => (P_list.incl i).comp (A.incl i)
      proj := fun i => (A.proj i).comp (P_list.proj i)
      hproj_incl := fun i v => by
        simp only [LinearMap.comp_apply, P_list.hproj_incl i, A.hproj_incl i]
      hincl_eqv := fun i n v => by
        simp only [LinearMap.comp_apply]
        rw [A.hincl_eqv i ⟨n.1, P_list.hN_le n.2⟩ v, P_list.hincl_eqv i n (A.incl i v)]
      hproj_eqv := fun i n w => by
        simp only [LinearMap.comp_apply]
        rw [P_list.hproj_eqv i n w, A.hproj_eqv i ⟨n.1, P_list.hN_le n.2⟩ (P_list.proj i w)] }

/-- Assemble a single `PermittedFactor NF D` into its all-degree `FactorWitnessPresentation`. -/
private noncomputable def assembleSingleFactor {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) (D : NF.Field) (f : PermittedFactor NF D) :
    FactorWitnessPresentation U D [f] :=
  match f with
  | .k3HilbForm objId n hn r hr => ext.k3HilbWitness D objId n hn r hr
  | .cubicFourfoldForm objId r hr => by
    let P_k3 := ext.k3HilbWitness D objId 2 (Nat.le_succ 1) r hr
    let hinc := ext.cubicToK3HilbIncidence D objId r hr
    let N_inc := hinc.choose
    have hspec := hinc.choose_spec
    haveI : N_inc.Normal := hspec.choose
    have hspec2 := hspec.choose_spec
    letI : Fintype (U.GalGroup D ⧸ N_inc) := hspec2.choose
    have hspec3 := hspec2.choose_spec
    let incl_inc := hspec3.choose
    have hspec4 := hspec3.choose_spec
    let proj_inc := hspec4.choose
    have hlaws := hspec4.choose_spec
    let N_both : Subgroup (U.GalGroup D) := N_inc ⊓ P_k3.N
    haveI : N_both.Normal := normalInf N_inc P_k3.N
    letI : Fintype (U.GalGroup D ⧸ N_both) := fintypeQuotInf N_inc P_k3.N
    exact
      { slots := P_k3.slots
        hwitness := P_k3.hwitness
        N := N_both
        Word :=
          { Space := P_k3.Word.Space
            addComm := P_k3.Word.addComm
            modC := P_k3.Word.modC
            finDim := P_k3.Word.finDim
            ρ := fun i => (P_k3.Word.ρ i).comp (Subgroup.inclusion inf_le_right) }
        hWord_wit := fun i => U.hwit_restrict inf_le_right (P_k3.hWord_wit i)
        incl := fun i => (P_k3.incl i).comp (incl_inc i)
        proj := fun i => (proj_inc i).comp (P_k3.proj i)
        hproj_incl := fun i v => by
          simp only [LinearMap.comp_apply, P_k3.hproj_incl i]
          exact hlaws.1 i v
        hincl_eqv := fun i n v => by
          simp only [LinearMap.comp_apply]
          rw [hlaws.2.1 i ⟨n.1, (inf_le_left : N_both ≤ N_inc) n.2⟩ v,
            P_k3.hincl_eqv i ⟨n.1, (inf_le_right : N_both ≤ P_k3.N) n.2⟩ (incl_inc i v)]
          rfl
        hproj_eqv := fun i n w => by
          simp only [LinearMap.comp_apply]
          change proj_inc i (P_k3.proj i (P_k3.Word.ρ i ⟨n.1, (inf_le_right : N_both ≤ P_k3.N) n.2⟩ w)) = _
          rw [P_k3.hproj_eqv i ⟨n.1, (inf_le_right : N_both ≤ P_k3.N) n.2⟩ w]
          exact hlaws.2.2 i ⟨n.1, (inf_le_left : N_both ≤ N_inc) n.2⟩ (P_k3.proj i w) }
  | .abelianMixed objId fs => assembleAbelianMixed U ext D objId fs

/-- Assemble ANY `MixedProduct NF D` into its all-degree `FactorWitnessPresentation` via
exact Künneth tensor/direct-sum assembly over the intersected finite-index normal subgroup! -/
private noncomputable def assembleProduct {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) (D : NF.Field) :
    (X : MixedProduct NF D) → FactorWitnessPresentation U D X
  | [] =>
    letI : Fintype (U.GalGroup D ⧸ (⊤ : Subgroup (U.GalGroup D))) := Fintype.ofFinite _
    { slots := []
      hwitness := fun _ h => nomatch h
      N := ⊤
      Word :=
        { Space := fun i => U.RepSpace (U.cohomDegRep [] i)
          ρ := fun i => (U.repAction (U.cohomDegRep [] i)).comp (⊤ : Subgroup (U.GalGroup D)).subtype }
      hWord_wit := fun i => by
        apply wit_nil_list
        apply U.hwit_triv
        intro n
        cases i with
        | zero => exact U.hcohomDeg_nil_zero n.1
        | succ k =>
          have hsub := U.hcohomDeg_nil_succ (D := D) k
          apply LinearMap.ext; intro v
          exact @Subsingleton.elim _ hsub _ _
      incl := fun _ => LinearMap.id
      proj := fun _ => LinearMap.id
      hproj_incl := fun _ _ => rfl
      hincl_eqv := fun _ _ _ => rfl
      hproj_eqv := fun _ _ _ => rfl }
  | f :: rest =>
    let P₁ := assembleSingleFactor U ext D f
    let P₂ := assembleProduct U ext D rest
    let N_both : Subgroup (U.GalGroup D) := P₁.N ⊓ P₂.N
    haveI : N_both.Normal := normalInf P₁.N P₂.N
    letI : Fintype (U.GalGroup D ⧸ N_both) := fintypeQuotInf P₁.N P₂.N
    { slots := P₁.slots ++ P₂.slots
      hwitness := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact P₁.hwitness p h1
        · exact P₂.hwitness p h2
      N := N_both
      Word :=
        { Space := fun i => ∀ p : Fin (i + 1), P₁.Word.Space p.1 ⊗[ℂ] P₂.Word.Space (i - p.1)
          ρ := fun i => piRepMonoid fun p : Fin (i + 1) =>
            tensorRepMonoid
              ((P₁.Word.ρ p.1).comp (Subgroup.inclusion (inf_le_left : N_both ≤ P₁.N)))
              ((P₂.Word.ρ (i - p.1)).comp (Subgroup.inclusion (inf_le_right : N_both ≤ P₂.N))) }
      hWord_wit := fun i => U.hwit_pi fun p =>
        U.hwit_tensor
          (wit_append_left P₁.slots P₂.slots (U.hwit_restrict inf_le_left (P₁.hWord_wit p.1)))
          (wit_append_right P₁.slots P₂.slots (U.hwit_restrict inf_le_right (P₂.hWord_wit (i - p.1))))
      incl := fun i =>
        { toFun := fun v p =>
            TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1)) (U.kunnethEquiv f rest i v p)
          map_add' := fun v₁ v₂ => funext fun p => by
            rw [map_add, Pi.add_apply, map_add]; rfl
          map_smul' := fun c v => funext fun p => by
            rw [map_smul, Pi.smul_apply, map_smul]; rfl }
      proj := fun i =>
        let proj_inner :
            (∀ p : Fin (i + 1), P₁.Word.Space p.1 ⊗[ℂ] P₂.Word.Space (i - p.1)) →ₗ[ℂ]
            (∀ p : Fin (i + 1), U.RepSpace (U.cohomDegRep [f] p.1) ⊗[ℂ]
              U.RepSpace (U.cohomDegRep rest (i - p.1))) :=
          { toFun := fun w p => TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1)) (w p)
            map_add' := fun w₁ w₂ => funext fun p => by
              exact (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))).map_add (w₁ p) (w₂ p)
            map_smul' := fun c w => funext fun p => by
              simp only [RingHom.id_apply, Pi.smul_apply]
              exact (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))).map_smul c (w p) }
        (U.kunnethEquiv f rest i).symm.toLinearMap.comp proj_inner
      hproj_incl := fun i v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hinner : (fun p : Fin (i + 1) =>
            TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))
              (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))
                (U.kunnethEquiv f rest i v p))) = U.kunnethEquiv f rest i v := by
          funext p
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
          have h1 : P₁.proj p.1 ∘ₗ P₁.incl p.1 = LinearMap.id := LinearMap.ext (P₁.hproj_incl p.1)
          have h2 : P₂.proj (i - p.1) ∘ₗ P₂.incl (i - p.1) = LinearMap.id :=
            LinearMap.ext (P₂.hproj_incl (i - p.1))
          rw [h1, h2, TensorProduct.map_id, LinearMap.id_apply]
        change (U.kunnethEquiv f rest i).symm (fun p =>
          TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))
            (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))
              (U.kunnethEquiv f rest i v p))) = v
        rw [hinner, LinearEquiv.symm_apply_apply]
      hincl_eqv := fun i n v => funext fun p => by
        let n₁ : P₁.N := ⟨n.1, (inf_le_left : N_both ≤ P₁.N) n.2⟩
        let n₂ : P₂.N := ⟨n.1, (inf_le_right : N_both ≤ P₂.N) n.2⟩
        change TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))
            (U.kunnethEquiv f rest i (U.repAction (U.cohomDegRep (f :: rest) i) n.1 v) p) =
          TensorProduct.map (P₁.Word.ρ p.1 n₁) (P₂.Word.ρ (i - p.1) n₂)
            (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1)) (U.kunnethEquiv f rest i v p))
        rw [U.hkunneth_eqv f rest i n.1 v p]
        have hcomp :
            (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))).comp
              (TensorProduct.map (U.repAction (U.cohomDegRep [f] p.1) n.1)
                (U.repAction (U.cohomDegRep rest (i - p.1)) n.1)) =
            (TensorProduct.map (P₁.Word.ρ p.1 n₁) (P₂.Word.ρ (i - p.1) n₂)).comp
              (TensorProduct.map (P₁.incl p.1) (P₂.incl (i - p.1))) := by
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
          exact congrArg₂ TensorProduct.map
            (LinearMap.ext fun u => P₁.hincl_eqv p.1 n₁ u)
            (LinearMap.ext fun u => P₂.hincl_eqv (i - p.1) n₂ u)
        exact congrArg (fun φ => φ (U.kunnethEquiv f rest i v p)) hcomp
      hproj_eqv := fun i n w => by
        apply (U.kunnethEquiv f rest i).injective
        funext p
        let n₁ : P₁.N := ⟨n.1, (inf_le_left : N_both ≤ P₁.N) n.2⟩
        let n₂ : P₂.N := ⟨n.1, (inf_le_right : N_both ≤ P₂.N) n.2⟩
        change U.kunnethEquiv f rest i ((U.kunnethEquiv f rest i).symm (fun q =>
            TensorProduct.map (P₁.proj q.1) (P₂.proj (i - q.1))
              (TensorProduct.map (P₁.Word.ρ q.1 n₁)
                (P₂.Word.ρ (i - q.1) n₂) (w q)))) p =
          U.kunnethEquiv f rest i (U.repAction (U.cohomDegRep (f :: rest) i) n.1
            ((U.kunnethEquiv f rest i).symm (fun q =>
              TensorProduct.map (P₁.proj q.1) (P₂.proj (i - q.1)) (w q)))) p
        rw [LinearEquiv.apply_symm_apply, U.hkunneth_eqv f rest i n.1 _ p,
          LinearEquiv.apply_symm_apply]
        have hcomp :
            (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))).comp
              (TensorProduct.map (P₁.Word.ρ p.1 n₁) (P₂.Word.ρ (i - p.1) n₂)) =
            (TensorProduct.map (U.repAction (U.cohomDegRep [f] p.1) n.1)
              (U.repAction (U.cohomDegRep rest (i - p.1)) n.1)).comp
              (TensorProduct.map (P₁.proj p.1) (P₂.proj (i - p.1))) := by
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
          exact congrArg₂ TensorProduct.map
            (LinearMap.ext fun u => P₁.hproj_eqv p.1 n₁ u)
            (LinearMap.ext fun u => P₂.hproj_eqv (i - p.1) n₂ u)
        exact congrArg (fun φ => φ (w p)) hcomp }

theorem witness_zero_slots_implies_abelian_cohom_proof {NF : NumberFieldSystem}
    (U : ArithmeticUniverse NF) {D : NF.Field} {X : MixedProduct NF D}
    (W : WitnessDecomposition U X) (h0 : W.numSlots = 0) (i : ℕ) (a b : W.N) :
    U.repAction (U.cohomDegRep X i) (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = LinearMap.id := by
  rcases W with ⟨numSlots, witnessField, witnessPlane, hwitness, N, WordSpace, ρWord, hWord_witness,
    incl, proj, hproj_incl, hincl_eqv, hproj_eqv, G_der, hplane_splits, jointProjAction,
    hjointProj_coord, hN_diag_closure, hslot_surj, numIdeals, blockOf, rep, iso, hrep_sect, hdiag,
    hjoint_surj, CohomAdjointTarget, cohomDerivedHom, cohomGalProj, hcohomDerived_comm,
    hcohomGalProj_trivial_of_scalar, hcohomGalProj_central, survivingIdeals, hsurviving_ker,
    hsurviving_surj, hsurviving_empty_abelian⟩
  dsimp only at h0 a b ⊢
  subst h0
  have hab := U.hzero_slots_abelian witnessField witnessPlane N (WordSpace i) (ρWord i)
    (hWord_witness i) a b
  apply LinearMap.ext
  intro v
  have hcomm_mem : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = (a * b * a⁻¹ * b⁻¹ : N).1 := rfl
  rw [hcomm_mem, ← hproj_incl i (U.repAction (U.cohomDegRep X i) (a * b * a⁻¹ * b⁻¹ : N).1 v),
    hincl_eqv i (a * b * a⁻¹ * b⁻¹) v, hab, LinearMap.id_apply, hproj_incl i v, LinearMap.id_apply]

theorem witness_same_plane_one_ideal_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {D : NF.Field} {X : MixedProduct NF D} (W : WitnessDecomposition U X)
    (h2 : W.numSlots = 2)
    (hsame : (⟨W.witnessField (Fin.cast h2.symm 0), W.witnessPlane (Fin.cast h2.symm 0)⟩ : Sigma U.Plane) =
      ⟨W.witnessField (Fin.cast h2.symm 1), W.witnessPlane (Fin.cast h2.symm 1)⟩) :
    W.numIdeals = 1 := by
  have heq_hom : ∀ (p q : Sigma U.Plane) (hp : U.PlaneSplitsOn W.N p) (hq : U.PlaneSplitsOn W.N q),
      p = q → U.planeProjHom p hp = U.planeProjHom q hq := by
    rintro p _ hp hq rfl; rfl
  have hdiag_eq : ∀ g : W.G_der, g.1 (Fin.cast h2.symm 1) = g.1 (Fin.cast h2.symm 0) := fun g => by
    have h1 := W.hN_diag_closure (Fin.cast h2.symm 0) (Fin.cast h2.symm 1) (1 : U.AlgSlotGroup)
      (fun n => by
        rw [one_mul, inv_one, mul_one]
        exact congrArg (fun φ => φ n) (heq_hom _ _ _ _ hsame.symm)) g
    simpa using h1
  have hpos : 0 < W.numIdeals :=
    Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ W.blockOf (Fin.cast h2.symm 0))
  by_contra hne1
  have hge2 : 2 ≤ W.numIdeals := by omega
  let b₀ : Fin W.numIdeals := ⟨0, by omega⟩
  let b₁ : Fin W.numIdeals := ⟨1, by omega⟩
  have hb_ne : b₀ ≠ b₁ := fun h => by
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  rcases U.hAlgSlot_nonab with ⟨u, v, huv⟩
  have ha_ne : u * v * u⁻¹ * v⁻¹ ≠ 1 := by
    intro h1; apply huv
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = 1 * (v * u) := by rw [h1]
      _ = v * u := one_mul _
  let target : Fin W.numIdeals → U.AlgSlotGroup := fun b => if b = b₀ then 1 else u * v * u⁻¹ * v⁻¹
  rcases W.hjoint_surj target with ⟨g, hg⟩
  have hg0 : g.1 (W.rep b₀) = 1 := by
    have := congrFun hg b₀; simpa [target] using this
  have hg1 : g.1 (W.rep b₁) = u * v * u⁻¹ * v⁻¹ := by
    have := congrFun hg b₁; simpa [target, hb_ne.symm] using this
  have hall_eq : ∀ s : Fin W.numSlots, g.1 s = g.1 (Fin.cast h2.symm 0) := by
    intro s
    have hs_lt : s.1 < 2 := by omega
    have hcases : s.1 = 0 ∨ s.1 = 1 := by omega
    rcases hcases with h0 | h1
    · have : s = Fin.cast h2.symm 0 := Fin.ext h0
      rw [this]
    · have : s = Fin.cast h2.symm 1 := Fin.ext h1
      rw [this, hdiag_eq g]
  have hsame_val : g.1 (W.rep b₀) = g.1 (W.rep b₁) := by
    rw [hall_eq (W.rep b₀), hall_eq (W.rep b₁)]
  rw [hg0, hg1] at hsame_val
  exact ha_ne hsame_val.symm

theorem prop_4_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (X : MixedProduct NF D) :
    Nonempty (WitnessDecomposition U X) := by
  let P := assembleProduct U ext D X
  rcases ext.jointDerivedProjectiveMonodromy D X P with
    ⟨N_conn, hN_conn_norm, hN_conn_fin, hN_conn_le, hsplit, G_der, jointProjAction,
      CohomAdjointTarget, hCohomAdjGrp, cohomDerivedHom, cohomGalProj,
      hjointProj_coord, hN_diag_closure, hslot_surj,
      hcohomDerived_comm, hcohomGalProj_trivial_of_scalar, hcohomGalProj_central⟩
  rcases subdirect_simple_diagonal_blocks U.hAlgSlot_simple U.hAlgSlot_nonab
      P.slots.length G_der hslot_surj with
    ⟨m, blockOf, rep, iso, hrep_sect, hdiag, hjoint_surj⟩
  have hWord_conn : ∀ i : ℕ,
      U.IsWitnessTensorWord (fun s : Fin P.slots.length => (P.slots[s]).1)
        (fun s : Fin P.slots.length => (P.slots[s]).2) N_conn (P.Word.Space i)
        ((P.Word.ρ i).comp (Subgroup.inclusion hN_conn_le)) :=
    fun i => U.hwit_restrict hN_conn_le (P.hWord_wit i)
  -- Build the canonical isomorphism `eG : G_der ≃* (Fin m → U.AlgSlotGroup)` and uniquely derive
  -- `survivingIdeals` from `ker(cohomDerivedHom)` via `normal_subgroup_simple_product_coord_kernel`!
  let eG : G_der ≃* (Fin m → U.AlgSlotGroup) :=
    { toFun := fun g b => g.1 (rep b)
      invFun := fun y => ⟨fun s => iso s (y (blockOf s)), by
        rcases hjoint_surj y with ⟨g, hg⟩
        have hEq : (fun s => iso s (y (blockOf s))) = g.1 := by
          funext s
          rw [← hg]
          exact (hdiag s g).symm
        rw [hEq]; exact g.2⟩
      left_inv := fun g => Subtype.ext (funext fun s => (hdiag s g).symm)
      right_inv := fun y => funext fun b => by
        rcases hjoint_surj y with ⟨g, hg⟩
        have hrep_iso : iso (rep b) (y b) = y b := by
          have hg1 := hdiag (rep b) g
          have hgb : g.1 (rep b) = y b := congrFun hg b
          rw [hrep_sect b, hgb] at hg1
          exact hg1.symm
        change iso (rep b) (y (blockOf (rep b))) = y b
        rw [hrep_sect b, hrep_iso]
      map_mul' := fun _ _ => rfl }
  let K_ker : Subgroup (Fin m → U.AlgSlotGroup) := (cohomDerivedHom.comp eG.symm.toMonoidHom).ker
  have : K_ker.Normal := MonoidHom.normal_ker _
  have hsurv_ex := normal_subgroup_simple_product_coord_kernel U.hAlgSlot_simple U.hAlgSlot_nonab m K_ker
  let survivingIdeals : Finset (Fin m) := hsurv_ex.choose
  have hsurv_spec : ∀ y : Fin m → U.AlgSlotGroup,
      y ∈ K_ker ↔ ∀ b ∈ survivingIdeals, y b = 1 := hsurv_ex.choose_spec.1
  have hsurv_ker : ∀ g : G_der,
      cohomDerivedHom g = 1 ↔ ∀ b ∈ survivingIdeals, g.1 (rep b) = 1 := by
    intro g
    have hmem : eG g ∈ K_ker ↔ cohomDerivedHom g = 1 := by
      simp [K_ker, MonoidHom.mem_ker]
    exact hmem.symm.trans (hsurv_spec (eG g))
  refine ⟨{
    numSlots := P.slots.length
    witnessField := fun s => (P.slots[s]).1
    witnessPlane := fun s => (P.slots[s]).2
    hwitness := fun s => P.hwitness (P.slots[s]) (List.getElem_mem s.2)
    N := N_conn
    hN_normal := hN_conn_norm
    hN_finIdx := hN_conn_fin
    WordSpace := P.Word.Space
    addCommWord := P.Word.addComm
    modWord := P.Word.modC
    finDimWord := P.Word.finDim
    ρWord := fun i => (P.Word.ρ i).comp (Subgroup.inclusion hN_conn_le)
    hWord_witness := hWord_conn
    incl := P.incl
    proj := P.proj
    hproj_incl := P.hproj_incl
    hincl_eqv := fun i n v => P.hincl_eqv i ⟨n.1, hN_conn_le n.2⟩ v
    hproj_eqv := fun i n w => P.hproj_eqv i ⟨n.1, hN_conn_le n.2⟩ w
    G_der := G_der
    hplane_splits := hsplit
    jointProjAction := jointProjAction
    hjointProj_coord := hjointProj_coord
    hN_diag_closure := hN_diag_closure
    hslot_surj := hslot_surj
    numIdeals := m
    blockOf := blockOf
    rep := rep
    iso := iso
    hrep_sect := hrep_sect
    hdiag := hdiag
    hjoint_surj := hjoint_surj
    CohomAdjointTarget := CohomAdjointTarget
    groupCohomAdj := hCohomAdjGrp
    cohomDerivedHom := cohomDerivedHom
    cohomGalProj := cohomGalProj
    hcohomDerived_comm := hcohomDerived_comm
    hcohomGalProj_trivial_of_scalar := hcohomGalProj_trivial_of_scalar
    hcohomGalProj_central := hcohomGalProj_central
    survivingIdeals := survivingIdeals
    hsurviving_ker := hsurv_ker
    hsurviving_surj := fun y => by
      classical
      let yFull : Fin m → U.AlgSlotGroup := fun b =>
        if hb : b ∈ survivingIdeals then y ⟨b, hb⟩ else 1
      rcases hjoint_surj yFull with ⟨g, hg⟩
      exact ⟨g, funext fun ⟨b, hb⟩ => by
        have := congrFun hg b
        simpa [yFull, hb] using this⟩
    hsurviving_empty_abelian := fun hempty i a b => by
      have ha1 : cohomDerivedHom (jointProjAction a) = 1 :=
        (hsurv_ker (jointProjAction a)).mpr fun c hc => by
          rw [hempty] at hc
          exact absurd hc (Finset.notMem_empty c)
      rw [hcohomDerived_comm a] at ha1
      have hcomm := hcohomGalProj_central a ha1 i b
      let ρ := U.repAction (U.cohomDegRep X i)
      calc ρ (a.1 * b.1 * a.1⁻¹ * b.1⁻¹)
          = ρ a.1 * ρ b.1 * ρ a.1⁻¹ * ρ b.1⁻¹ := by simp only [map_mul]
        _ = (ρ a.1 ∘ₗ ρ b.1) * ρ a.1⁻¹ * ρ b.1⁻¹ := rfl
        _ = (ρ b.1 ∘ₗ ρ a.1) * ρ a.1⁻¹ * ρ b.1⁻¹ := by rw [hcomm]
        _ = ρ b.1 * (ρ a.1 * ρ a.1⁻¹) * ρ b.1⁻¹ := by
            change ρ b.1 * ρ a.1 * ρ a.1⁻¹ * ρ b.1⁻¹ = _; rw [mul_assoc (ρ b.1)]
        _ = ρ b.1 * 1 * ρ b.1⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
        _ = ρ b.1 * ρ b.1⁻¹ := by rw [mul_one]
        _ = LinearMap.id := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
  }⟩

/-! ### Proposition 4.2 -/

/-- **Pure Mathlib specialization-comparison + descent deduction (Proposition 4.2, TeX 813--840):**
From an injective equivariant geometric cycle map `S.cycleMapExtLin`, comparison images `S.compImg`
spanning `S.EtaleSpaceExt`, spreading range membership for algebraic Hodge classes, and the proved
Hodge inclusion `U.HodgeClasses X j ≤ U.AlgHodgeClasses X j`, proves surjectivity of
`S.cycleMapExtLin` via `Submodule.span_le`, builds the equivariant isomorphism `LinearEquiv.ofBijective`,
and applies `galois_averaging_descent_proof`. -/
theorem prop_4_2_specialization_comparison_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) (A : AbelianRetraction U X j)
    (S : SpecializedCycleComparisonData U X j A)
    (hHodge : U.HodgeClasses X j ≤ U.AlgHodgeClasses X j) :
    Function.Bijective (U.cycleClassMap X j) ∧
    U.cycleRank X j = U.etaleFixedDim X j := by
  have hrange_le : Set.range S.compImg ⊆ (LinearMap.range S.cycleMapExtLin : Set S.EtaleSpaceExt) := by
    rintro _ ⟨h, rfl⟩
    exact S.halg_mem_range h (hHodge h.2)
  have hrange_top : LinearMap.range S.cycleMapExtLin = ⊤ :=
    top_unique (S.hcomp_span ▸ Submodule.span_le.mpr hrange_le)
  have hsurj : Function.Surjective S.cycleMapExtLin := LinearMap.range_eq_top.mp hrange_top
  let e : S.CycleSpaceExt ≃ₗ[U.CoeffField] S.EtaleSpaceExt :=
    LinearEquiv.ofBijective S.cycleMapExtLin ⟨S.hcycleMap_inj, hsurj⟩
  exact galois_averaging_descent_proof
    { Gal := S.Gal
      CycleSpaceExt := S.CycleSpaceExt
      EtaleSpaceExt := S.EtaleSpaceExt
      ρCycle := S.ρCycle
      hρCycle_one := S.hρCycle_one
      hρCycle_mul := S.hρCycle_mul
      ρEtale := S.ρEtale
      hρEtale_one := S.hρEtale_one
      hρEtale_mul := S.hρEtale_mul
      cycleMapExt := e
      hcycleMap_equiv := S.hcycleMap_equiv
      baseCycleEquiv := S.baseCycleEquiv
      baseEtaleEquiv := S.baseEtaleEquiv
      htarget_comm := S.htarget_comm
      hcycleRank_eq := S.hcycleRank_eq
      hetaleFixed_eq := S.hetaleFixed_eq }

theorem prop_4_2_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {F : NF.Field} (X : MixedProduct NF F) (j : ℕ) :
    Function.Bijective (U.cycleClassMap X j) ∧
    U.cycleRank X j = U.etaleFixedDim X j := by
  have hembeds : ∀ (idx : Fin X.transSummandRanks.length),
      ∃ (m : ℕ) (L : (Fin (X.transSummandRanks[idx]).1 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ)),
        0 < m ∧ Function.Injective L ∧
        ∀ v, ambientHyperbolicQuad m (L v) = diagQuadVal (ext.factorTransForm X idx) v :=
    fun idx => quadratic_embedding_rank_le_4_proof (X.transSummandRanks[idx]).1
      (X.transSummandRanks[idx]).2 (ext.factorTransForm X idx) (ext.hfactorTransForm_neg X idx)
  let K_fam : ∀ idx : Fin X.transSummandRanks.length, K3SurfaceKSData U X idx :=
    fun idx => ext.floccariK3SurfaceKS X idx (hembeds idx)
  let A := ext.assembleJointAbelianRetraction X j K_fam
    (fun idx => (K_fam idx).leftInv)
    (fun idx => (K_fam idx).leftInv_mem_alg)
    (fun idx => (K_fam idx).leftInv_comp)
  have hsurj : ∀ (g₁ : A.HS.π_CM.range) (g₂ : A.HS.π_nc.range),
      ∃ h : A.HS.H, A.HS.π_CM.rangeRestrict h = g₁ ∧ A.HS.π_nc.rangeRestrict h = g₂ := by
    rintro ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
    rcases hodge_group_product_splitting A.HS.π_CM A.HS.π_nc A.HS.Z A.HS.D
      A.HS.hD_triv A.HS.hZ_triv A.HS.hZ_surj A.HS.hD_surj h₁ h₂ with ⟨h, hcm, hnc⟩
    exact ⟨h, Subtype.ext hcm, Subtype.ext hnc⟩
  have hHodge : U.HodgeClasses X j ≤ U.AlgHodgeClasses X j := by
    intro x hx
    let ρ₁ : A.HS.π_CM.range →* (A.V_CM →ₗ[ℚ] A.V_CM) :=
      A.ρ_CM.comp (Subgroup.subtype A.HS.π_CM.range)
    let ρ₂ : A.HS.π_nc.range →* (A.V_nc →ₗ[ℚ] A.V_nc) :=
      A.ρ_nc.comp (Subgroup.subtype A.HS.π_nc.range)
    have hmem := kunneth_product_invariants_eq_tensor A.HS.π_CM.rangeRestrict A.HS.π_nc.rangeRestrict
      hsurj ρ₁ ρ₂ (A.incl x) (A.hincl_hodge x hx)
    have hmem_alg : A.incl x ∈ LinearMap.range
        (TensorProduct.map A.CMAlgClasses.subtype A.NCAlgClasses.subtype) := by
      rcases hmem with ⟨u, hu⟩
      refine ⟨TensorProduct.map (Submodule.inclusion A.hCM_alg) (Submodule.inclusion A.hNC_alg) u, ?_⟩
      rw [← hu]
      change (TensorProduct.map A.CMAlgClasses.subtype A.NCAlgClasses.subtype ∘ₗ
          TensorProduct.map (Submodule.inclusion A.hCM_alg) (Submodule.inclusion A.hNC_alg)) u = _
      rw [← TensorProduct.map_comp]
      rfl
    have halg := A.hretr_alg (A.incl x) hmem_alg
    rwa [A.hretr_incl x] at halg
  exact prop_4_2_specialization_comparison_proof U X j A (ext.specializationAndMTComparison X j A) hHodge

/-! ### Lemma 5.1 & Proposition 5.2 -/

theorem lem_5_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    ∃ lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i),
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧ U.AreCoherentOrbitLifts T lifts := by
  have hW := prop_4_1_proof U ext (U.ambientProduct T)
  rcases ext.liftsFromVerifiedTwist T hT hW (fun i => by
    let I := ext.idealLiftData T hT hW i
    let K_i := U.idealStabilizerField T i
    have hcob := cocycle_kill_gives_hom I.lift.L I.lift.ω I.lift.c I.lift.hL_unit I.lift.hc_unit
      I.lift.hL_cont I.lift.hc_cont I.lift.h1 I.lift.hdefect I.lift.hcobound
    have htw := det_twist_hom_and_det (fun g => I.lift.c g • I.lift.L g) I.ψ
      hcob.1 hcob.2.1 hcob.2.2.1 hcob.2.2.2 I.hψ₁ I.hψ_mul I.hψ_unit I.hψ_cont
    have hdet_eq : ∀ g : U.GalGroup K_i,
        I.embedΩ (Matrix.det (I.ψ (I.isoΓ g) • (I.lift.c (I.isoΓ g) • I.lift.L (I.isoΓ g)))) =
          (U.chiCycTF K_i g : ℂ) * I.embedΩ ((I.lift.c (I.isoΓ g)) ^ 2) := by
      intro g
      have h1 := htw.2.2.2.2 (I.isoΓ g)
      have h2 : Matrix.det (I.lift.c (I.isoΓ g) • I.lift.L (I.isoΓ g)) = (I.lift.c (I.isoΓ g)) ^ 2 := by
        rw [Matrix.det_smul, Fintype.card_fin, I.hL_det (I.isoΓ g), mul_one, I.hn]
      have hpow2 : I.ψ (I.isoΓ g) ^ I.lift.n = I.ψ (I.isoΓ g) ^ 2 := congrArg (I.ψ (I.isoΓ g) ^ ·) I.hn
      rw [h2, hpow2] at h1
      rw [h1, map_mul, I.hψ_sq_eq_chiCycTF g]
    -- Derive finite order of `I.η²` and `I.η` directly from taking `Matrix.det` of `I.hη_witness_ratio`!
    rcases U.hplaneRep_det_cyc I.witnessPlane (U.hwitness_admissible _ I.hwitness) with
      ⟨m₁, hm₁_pos, hm₁⟩
    rcases U.hchiCyc_tf_ratio_fin K_i with ⟨m₂, hm₂_pos, hm₂⟩
    let N_sq : ℕ := m₁ * m₂ * I.cOrder
    have hN_sq_pos : 0 < N_sq := Nat.mul_pos (Nat.mul_pos hm₁_pos hm₂_pos) I.hcOrder_pos
    have hη_sq_ord : ∀ g : U.GalGroup I.M_i, ((I.η g : ℂ) ^ 2) ^ N_sq = 1 := by
      intro g
      have hrat := congrArg Matrix.det (I.hη_witness_ratio g)
      have hmap_det : Matrix.det
          ((I.ψ (I.isoΓ (U.galIncl I.hKi_Mi g)) •
            (I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g)) •
              I.lift.L (I.isoΓ (U.galIncl I.hKi_Mi g)))).map I.embedΩ) =
          I.embedΩ (Matrix.det
            (I.ψ (I.isoΓ (U.galIncl I.hKi_Mi g)) •
              (I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g)) •
                I.lift.L (I.isoΓ (U.galIncl I.hKi_Mi g))))) :=
        (RingHom.map_det I.embedΩ _).symm
      rw [Matrix.det_mul, Matrix.det_reindex_self, hmap_det,
        hdet_eq (U.galIncl I.hKi_Mi g), Matrix.det_smul, Fintype.card_fin,
        Matrix.det_mul] at hrat
      have hC_det_ne : Matrix.det I.C ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det I.C).mp I.hC_unit).ne_zero
      have hcancel : (U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂ) *
          I.embedΩ ((I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g))) ^ 2) =
          (I.η g : ℂ) ^ 2 * Matrix.det (U.planeRep I.witnessPlane (U.galIncl I.hW_Mi g)) := by
        apply mul_right_cancel₀ hC_det_ne
        linear_combination hrat
      have hcyc_eq : U.chiCyc I.witnessField (U.galIncl I.hW_Mi g) =
          U.chiCyc K_i (U.galIncl I.hKi_Mi g) := by
        rw [U.hchiCyc_comp_galIncl I.hW_Mi g, U.hchiCyc_comp_galIncl I.hKi_Mi g]
      let u : ℂ := ((U.chiCyc K_i (U.galIncl I.hKi_Mi g) : ℂˣ) : ℂ) *
        ((U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂˣ) : ℂ)⁻¹
      let v : ℂ := Matrix.det (U.planeRep I.witnessPlane (U.galIncl I.hW_Mi g)) *
        ((U.chiCyc I.witnessField (U.galIncl I.hW_Mi g) : ℂˣ) : ℂ)⁻¹
      have hu_pow : u ^ m₂ = 1 := by
        have h := congrArg Units.val (hm₂ (U.galIncl I.hKi_Mi g))
        simpa [u, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val] using h
      have hv_pow : v ^ m₁ = 1 := hm₁ (U.galIncl I.hW_Mi g)
      have hc_pow : (I.embedΩ ((I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g))) ^ 2)) ^ I.cOrder = 1 := by
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, I.hc_fin_order, one_pow, map_one]
      have htf_ne : ((U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hcyc_ne : ((U.chiCyc K_i (U.galIncl I.hKi_Mi g) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      have hrel : (I.η g : ℂ) ^ 2 * (u * v) =
          I.embedΩ ((I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g))) ^ 2) := by
        have hmul_tf : (U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂ) * (u * v) =
            Matrix.det (U.planeRep I.witnessPlane (U.galIncl I.hW_Mi g)) := by
          dsimp only [u, v]
          rw [hcyc_eq]
          field_simp [htf_ne, hcyc_ne]
        apply mul_left_cancel₀ htf_ne
        calc (U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂ) * ((I.η g : ℂ) ^ 2 * (u * v))
            = (I.η g : ℂ) ^ 2 * ((U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂ) * (u * v)) := by ring
          _ = (I.η g : ℂ) ^ 2 * Matrix.det (U.planeRep I.witnessPlane (U.galIncl I.hW_Mi g)) := by
              rw [hmul_tf]
          _ = (U.chiCycTF K_i (U.galIncl I.hKi_Mi g) : ℂ) *
                I.embedΩ ((I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g))) ^ 2) := hcancel.symm
      have hpow_uv : (u * v) ^ N_sq = 1 := by
        rw [mul_pow]
        have huN : u ^ N_sq = 1 := by
          rw [show N_sq = m₂ * (m₁ * I.cOrder) by dsimp only [N_sq]; ring, pow_mul, hu_pow, one_pow]
        have hvN : v ^ N_sq = 1 := by
          rw [show N_sq = m₁ * (m₂ * I.cOrder) by dsimp only [N_sq]; ring, pow_mul, hv_pow, one_pow]
        rw [huN, hvN, one_mul]
      have hpow_c : (I.embedΩ ((I.lift.c (I.isoΓ (U.galIncl I.hKi_Mi g))) ^ 2)) ^ N_sq = 1 := by
        rw [show N_sq = I.cOrder * (m₁ * m₂) by dsimp only [N_sq]; ring, pow_mul, hc_pow, one_pow]
      have hpow_rel := congrArg (· ^ N_sq) hrel
      rw [mul_pow, hpow_uv, mul_one, hpow_c] at hpow_rel
      exact hpow_rel
    have hη_ord : ∀ g : U.GalGroup I.M_i, (I.η g) ^ (2 * N_sq) = 1 := by
      intro g
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul]
      exact hη_sq_ord g
    have hη_fin : Set.Finite (Set.range (fun g : U.GalGroup I.M_i => (I.η g : ℂ))) := by
      let poly : Polynomial ℂ := Polynomial.X ^ (2 * N_sq) - 1
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (2 * N_sq)) h0
        simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
          Polynomial.coeff_one, Polynomial.coeff_zero] at hcoeff
        have hne0 : 2 * N_sq ≠ 0 := by omega
        simp [hne0] at hcoeff
      refine (poly.roots.toFinset.finite_toSet).subset ?_
      rintro z ⟨g, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
        Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      have h1 := congrArg Units.val (hη_ord g)
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h1
      rw [h1, sub_self]
    have hη_range_fin : Set.Finite (Set.range I.η) := by
      have hinj : Function.Injective (Units.val : ℂˣ → ℂ) := Units.val_injective
      refine Set.Finite.of_finite_image (f := (Units.val : ℂˣ → ℂ)) ?_ (hinj.injOn)
      refine hη_fin.subset ?_
      rintro z ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    have hquot_fin : Finite (U.GalGroup I.M_i ⧸ I.η.ker) := by
      have hsub : Set.Finite (Set.range (QuotientGroup.kerLift I.η)) :=
        hη_range_fin.subset (by rintro _ ⟨q, rfl⟩; induction q using Quotient.inductionOn with | h g => exact ⟨g, rfl⟩)
      exact (Set.finite_univ_iff.mp
        (Set.Finite.of_finite_image (f := QuotientGroup.kerLift I.η)
          (hsub.subset (Set.image_subset_range _ _))
          ((QuotientGroup.kerLift_injective I.η).injOn)))
    have : Fintype (U.GalGroup I.M_i ⧸ I.η.ker) := Fintype.ofFinite _
    have hη_open : IsOpen (I.η.ker : Set (U.GalGroup I.M_i)) :=
      isOpen_of_isClosed_finiteIndex I.η.ker (U.hLAdic_closed_ker I.hη_ladic)
    exact ⟨htw.1, htw.2.1, htw.2.2.1, htw.2.2.2.1, hdet_eq, ⟨2 * N_sq, by omega, hη_ord⟩, hη_open⟩) with
    ⟨lifts, hadm, hcoh, _⟩
  exact ⟨lifts, hadm, hcoh⟩

/-- Shared Schur-multiplicity descent builder (Proposition 5.2 & Lemma 6.1):
proves `θ`-invariance, `B_o`-equivariance, finite-image `R_o = c • L`, constructs the residual
character `ξ_res : Γ_E →* ℂˣ`, derives the concrete `Γ_D`-equivariant induction isomorphism
`T_o ≃ Ind_{Γ_E}^{Γ_D}(P_o(lifts) ⊗ ξ_res ⊗ R_o)` via `schur_eval_and_induced_equiv`, invokes
`Patrikis` ONLY to produce the `HeckeLine`, and assembles `OrbitDecomp U T hT lifts o` in Lean! -/
private noncomputable def buildOrbitDecomp {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) {D : NF.Field} (T : U.Rep D)
    (hT : U.IsPureTensorSubquotient T)
    (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
    (hadm : ∀ i, U.IsAdmissiblePlane (lifts i))
    (hcoh : U.AreCoherentOrbitLifts T lifts)
    (hcuts : ∀ i, ∃ c : U.AbelianCut (lifts i), U.IsValidMarkedCut c)
    (o : Fin (U.numOrbits T)) : OrbitDecomp U T hT lifts o := by
  let M := ext.orbitMultiplicityData T hT lifts hadm hcoh hcuts o
  let P := M.multLift
  let ρ_P := U.orbitTensorAction T lifts o
  have hθ_inv : ∀ (g : U.GalGroup (U.orbitStabilizerField T o)) (n : M.N_E),
      M.θ ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem M.hNE_normal n.1 n.2 g⟩ = M.θ n := by
    intro g
    let θg : M.N_E →* ℂˣ :=
      { toFun := fun n => M.θ ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem M.hNE_normal n.1 n.2 g⟩
        map_one' := by
          have h1 : (⟨g * (1 : M.N_E).1 * g⁻¹,
            Subgroup.Normal.conj_mem M.hNE_normal (1 : M.N_E).1 (1 : M.N_E).2 g⟩ : M.N_E) = 1 := by
            apply Subtype.ext; simp
          rw [h1, map_one]
        map_mul' := fun n₁ n₂ => by
          have hm : (⟨g * (n₁ * n₂).1 * g⁻¹,
            Subgroup.Normal.conj_mem M.hNE_normal (n₁ * n₂).1 (n₁ * n₂).2 g⟩ : M.N_E) =
            ⟨g * n₁.1 * g⁻¹, Subgroup.Normal.conj_mem M.hNE_normal n₁.1 n₁.2 g⟩ *
            ⟨g * n₂.1 * g⁻¹, Subgroup.Normal.conj_mem M.hNE_normal n₂.1 n₂.2 g⟩ := by
            apply Subtype.ext; change g * (n₁.1 * n₂.1) * g⁻¹ = (g * n₁.1 * g⁻¹) * (g * n₂.1 * g⁻¹)
            group
          rw [hm, map_mul] }
    rcases M.he_conj g with ⟨e_g, he_g⟩
    have huniq : θg = M.θ :=
      schur_multiplicity_twist_unique (ρ_P.comp M.N_E.subtype) M.ρ_S M.hno_selftwist
        θg M.θ e_g he_g M.e_base M.he_base
    intro n
    exact congrArg (fun φ : M.N_E →* ℂˣ => φ n) huniq
  have hB_stab := (isotypic_hom_equivariant M.N_E ρ_P M.ρ_M M.θ hθ_inv).1
  let ρB : U.GalGroup (U.orbitStabilizerField T o) →*
      (isotypicHomSubmodule M.N_E ρ_P M.ρ_M M.θ →ₗ[ℂ]
       isotypicHomSubmodule M.N_E ρ_P M.ρ_M M.θ) :=
    { toFun := fun g =>
        { toFun := fun f => ⟨M.ρ_M g ∘ₗ f.1 ∘ₗ ρ_P g⁻¹, hB_stab g f.1 f.2⟩
          map_add' := fun f₁ f₂ => by apply Subtype.ext; apply LinearMap.ext; intro p; simp
          map_smul' := fun c f => by apply Subtype.ext; apply LinearMap.ext; intro p; simp }
      map_one' := by
        apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro p; simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro p
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.comp_apply,
          mul_inv_rev, map_mul] }
  have hres := multiplicity_residual_char_hom_and_finite_image M.N_E M.hNE_open P M.isoΓ M.embedΩ
    M.hc_cont_ℂ M.hL_factors M.cOrder M.hcOrder_pos M.hc_fin_order ρB M.basisB M.hB_nontriv
    M.projScalar (fun g f => M.hB_proj_action g f (hB_stab g f.1 f.2))
  let ξ_res : U.GalGroup (U.orbitStabilizerField T o) →* ℂˣ := hres.2.2.2.choose
  have hξ_spec := hres.2.2.2.choose_spec
  let R_hom : U.GalGroup (U.orbitStabilizerField T o) →* Matrix (Fin P.n) (Fin P.n) ℂ :=
    { toFun := fun g => (P.c (M.isoΓ g) • P.L (M.isoΓ g)).map M.embedΩ
      map_one' := hres.1.1
      map_mul' := hres.1.2 }
  -- Prove `0 < P.n` from `M.hB_nontriv`, construct the explicit `Γ_E`-equivariant split summand
  -- `ξ_res ↪ B_o ⊗ R_o^∨` via `trace_split_line_in_tensor_dual`, derive local eligibility, and
  -- apply pure `Patrikis` Thm 2.3.13!
  have hPn_pos : 0 < P.n := by
    by_contra h0
    have hPn0 : P.n = 0 := Nat.eq_zero_of_not_pos h0
    rcases M.hB_nontriv with ⟨f₀, hf₀⟩
    apply hf₀
    apply M.basisB.injective
    rw [map_zero]
    ext k
    exact Fin.elim0 (hPn0 ▸ k)
  have hsplit := trace_split_line_in_tensor_dual hPn_pos ρB M.basisB R_hom ξ_res
    (fun g f => hξ_spec.2 g f)
  have hξ_elig := U.hresLine_eligible T hT lifts hadm o M.N_E M.M_S M.ρ_M M.indEquiv
    M.hindEquiv_eqv M.θ hB_stab R_hom hres.2.1 hres.2.2.1 ξ_res hsplit
  have hpat := ext.patrikisRankOneHecke ξ_res (U.weight T - (U.orbitHighestWeightSum T o : ℤ))
    hξ_elig.1 hξ_elig.2.1 hξ_elig.2.2.1 hξ_elig.2.2.2
  let ξ_line := hpat.choose
  have hξ_line := hpat.choose_spec
  have hInd := schur_eval_and_induced_equiv (U.orbitGalIncl T o) M.N_E ρ_P M.ρ_M
    (U.orbitSummandAction T o) M.θ hθ_inv M.heval_bij M.basisB R_hom ξ_res
    (fun g f _ => hξ_spec.2 g f) M.indEquiv M.hindEquiv_eqv
  exact
    { hecke := ξ_line
      hweight := hξ_line.1
      P_dim := Module.finrank ℂ (U.orbitTensorSpace T lifts o)
      R_dim := P.n
      R_rep := R_hom
      hR_finite_image := hres.2.1
      hR_open_ker := hres.2.2.1
      ξ_char := ξ_res
      hξ_ladic := hξ_elig.1
      hhecke_match := hξ_line.2
      hP_dim_eq := rfl
      summandEquiv := hInd.choose
      hsummandEquiv_eqv := hInd.choose_spec
      horbit_summand_dim := M.horbit_summand_dim }

theorem prop_5_2_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    U.IsSemisimple T ∧
    ∃ (lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i))
      (orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o),
      (∀ i, U.IsAdmissiblePlane (lifts i)) ∧
      U.AreCoherentOrbitLifts T lifts ∧
      ∀ o, U.heckeWeight (orbits o).hecke = U.weight T - (U.orbitHighestWeightSum T o : ℤ) ∧
        Set.Finite (Set.range (orbits o).R_rep) := by
  have hW := prop_4_1_proof U ext (U.ambientProduct T)
  -- Step 1: PROVE `U.IsSemisimple T` over `D` from finite-index normal subgroup `N ⊴ Γ_D` via averaging!
  have hss : U.IsSemisimple T := by
    let NS := ext.normalSemisimpleSubgroup T hT hW
    intro W hW_inv
    rcases NS.hN_semisimple W (fun n v hv => hW_inv n.1 v hv) with ⟨p, hp_mem, hp_fix, hp_N⟩
    exact semisimple_finite_index_descent NS.N (U.repAction T) W hW_inv p hp_mem hp_fix hp_N
  -- Step 2: Coherent lifts, abelian cuts, and concrete Schur multiplicity descent per orbit:
  rcases lem_5_1_proof U ext T hT with ⟨lifts, hadm, hcoh⟩
  have hcuts : ∀ i, ∃ c : U.AbelianCut (lifts i), U.IsValidMarkedCut c := fun i => by
    rcases lem_2_1_proof U ext (lifts i) (hadm i) with ⟨c, hval, _, _⟩
    exact ⟨c, hval⟩
  let orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o :=
    fun o => buildOrbitDecomp U ext T hT lifts hadm hcoh hcuts o
  exact ⟨hss, lifts, orbits, hadm, hcoh, fun o => ⟨(orbits o).hweight, (orbits o).hR_finite_image⟩⟩

/-! ### Common `IsO_SqrtLog` Algebra & Prime-Average Limit Helpers -/

private lemma isO_SqrtLog_of_bounded {f : ℝ → ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ x : ℝ, 2 ≤ x → ‖f x‖ ≤ C₀) : IsO_SqrtLog f := by
  refine ⟨C₀ + 1, by linarith, fun x hx => ?_⟩
  have hsqrt : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : 1 ≤ Real.log (2 * x) := by
    have hexp : Real.exp 1 ≤ 2 * x := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  calc ‖f x‖ ≤ C₀ := hbd x hx
    _ ≤ C₀ + 1 := by linarith
    _ = (C₀ + 1) * 1 * 1 := by ring
    _ ≤ (C₀ + 1) * Real.sqrt x * Real.log (2 * x) := by
        have h1 : (C₀ + 1) * 1 ≤ (C₀ + 1) * Real.sqrt x := by nlinarith
        nlinarith

private lemma isO_SqrtLog_add {f g : ℝ → ℂ} (hf : IsO_SqrtLog f) (hg : IsO_SqrtLog g) :
    IsO_SqrtLog (fun x => f x + g x) := by
  rcases hf with ⟨Cf, hCf, hbf⟩
  rcases hg with ⟨Cg, hCg, hbg⟩
  refine ⟨Cf + Cg, by linarith, fun x hx => ?_⟩
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ Cf * Real.sqrt x * Real.log (2 * x) + Cg * Real.sqrt x * Real.log (2 * x) :=
        add_le_add (hbf x hx) (hbg x hx)
    _ = (Cf + Cg) * Real.sqrt x * Real.log (2 * x) := by ring

private lemma isO_SqrtLog_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : IsO_SqrtLog f) :
    IsO_SqrtLog (fun x => c * f x) := by
  rcases hf with ⟨Cf, hCf, hbf⟩
  refine ⟨(‖c‖ + 1) * Cf, by positivity, fun x hx => ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hsr_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc ‖c * f x‖ = ‖c‖ * ‖f x‖ := norm_mul c (f x)
    _ ≤ ‖c‖ * (Cf * Real.sqrt x * Real.log (2 * x)) :=
        mul_le_mul_of_nonneg_left (hbf x hx) (norm_nonneg c)
    _ ≤ (‖c‖ + 1) * (Cf * Real.sqrt x * Real.log (2 * x)) := by
        have : 0 ≤ Cf * Real.sqrt x * Real.log (2 * x) := by positivity
        nlinarith
    _ = (‖c‖ + 1) * Cf * Real.sqrt x * Real.log (2 * x) := by ring

private lemma isO_SqrtLog_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IsO_SqrtLog (f i)) :
    IsO_SqrtLog (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isO_SqrtLog_of_bounded (le_refl 0) fun _ _ => by simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact isO_SqrtLog_add h1 h2

private lemma prime_avg_tendsto_of_isO_SqrtLog (P : PrimeData) (g : P.Prime → ℂ) (μ : ℂ)
    (hO : IsO_SqrtLog (fun x => (∑ w ∈ P.primesUpTo x, g w) - (P.piCount x : ℂ) * μ)) :
    Filter.Tendsto (fun x : ℝ => (∑ w ∈ P.primesUpTo x, g w) / (P.piCount x : ℂ))
      Filter.atTop (nhds μ) := by
  rcases hO with ⟨C, hC, hbd⟩
  rcases P.hpi_pos_eventually with ⟨X₀, hX₀, hpi_pos⟩
  have hdiff_lim : Filter.Tendsto
      (fun x : ℝ => ((∑ w ∈ P.primesUpTo x, g w) - (P.piCount x : ℂ) * μ) / (P.piCount x : ℂ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have := P.hpi_growth.const_mul C
      simpa [PrimeData.piCount] using this)
    filter_upwards [Filter.eventually_ge_atTop (max 2 X₀)] with x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxX : X₀ ≤ x := le_trans (le_max_right _ _) hx
    have hpos : 0 < P.piCount x := hpi_pos x hxX
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc ‖(∑ w ∈ P.primesUpTo x, g w) - (P.piCount x : ℂ) * μ‖ / P.piCount x
        ≤ (C * Real.sqrt x * Real.log (2 * x)) / P.piCount x :=
          div_le_div_of_nonneg_right (hbd x hx2) hpos.le
      _ = C * (Real.sqrt x * Real.log (2 * x) / P.piCount x) := by ring
  have hadd := hdiff_lim.add_const μ
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hne : (P.piCount x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hpi_pos x hx))
  field_simp [hne]
  ring

/-! ### Lemma 6.1 & Equations (6.1)--(6.2) -/

/-- **Derives Equation (6.1) directly from Theorem 3.1(i)'s verified `(P_i, H_o)` family and
`symPow2Mat_trace` (ZERO assumed `hcycle_return_eq` and ZERO assumed `hhecke_norm_eq`!):**
- Hecke line normalization derived from `H.hnorm_match` at `(B.primeE y, j / orbLen y, ωE)` using
  `q_{primeE y} = q_v^{orbLen y}` and `(orbits o).hweight = w - d`,
- Per-cycle trace equality derived from `(hP_ver i).2.2` over `F = NF.compositum E K_i` at
  `(B.cyclePrime j y c, k / gcd(r, k), ωF)` and the general `2 × 2` trace identity `symPow2Mat_trace`! -/
private lemma bound_orbit_trace_eq {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {L D : NF.Field} {G : GlobalMeasGroup NF L} {hDL : NF.Extends D L}
    {T : U.Rep D} {hT : U.IsPureTensorSubquotient T}
    {lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)}
    {orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o}
    {o : Fin (U.numOrbits T)}
    {hDE : NF.Extends D (U.orbitStabilizerField T o)}
    {hEL : NF.Extends (U.orbitStabilizerField T o) L}
    {hKiL : ∀ i : Fin (U.numIdeals T), NF.Extends (U.idealStabilizerField T i) L}
    {P : ∀ i : Fin (U.numIdeals T),
      PlaneTransportData G (U.idealStabilizerField T i) (hKiL i)
        (U.planeNormFrobTrace (lifts i)) (U.planeNormFrobDet (lifts i))}
    {H : HeckeTransportData G (U.orbitStabilizerField T o) hEL
      (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke)}
    {v : (NF.primes D).Prime} {ω : G.SampleSpace (NF.lyingOver D v)}
    [Fintype (G.CosetDE hDE hEL)] [DecidableEq (G.CosetDE hDE hEL)]
    {cosetRepDE : G.CosetDE hDE hEL → G.subGal D (NF.ext_trans hDE hEL)}
    {hcosetRepDE : ∀ y, (cosetRepDE y : G.CosetDE hDE hEL) = y}
    {subGalInc : ((G.subGal (U.orbitStabilizerField T o) hEL).subgroupOf
      (G.subGal D (NF.ext_trans hDE hEL))) →* G.subGal (U.orbitStabilizerField T o) hEL}
    {projH : G.subHD (U.orbitStabilizerField T o) hEL →* G.subGal (U.orbitStabilizerField T o) hEL}
    {projΓ : U.GalGroup (U.orbitStabilizerField T o) →* G.subGal (U.orbitStabilizerField T o) hEL}
    {P_H P_ar R_space : Type}
    [AddCommGroup P_H] [Module ℂ P_H] [FiniteDimensional ℂ P_H]
    [AddCommGroup P_ar] [Module ℂ P_ar] [FiniteDimensional ℂ P_ar]
    [AddCommGroup R_space] [Module ℂ R_space] [FiniteDimensional ℂ R_space]
    {ρ_PH : G.subHD (U.orbitStabilizerField T o) hEL →* (P_H →ₗ[ℂ] P_H)}
    {ρ_Par : U.GalGroup (U.orbitStabilizerField T o) →* (P_ar →ₗ[ℂ] P_ar)}
    {ξ_H : G.subHD (U.orbitStabilizerField T o) hEL →* unitCircle}
    {ξ_ar : U.GalGroup (U.orbitStabilizerField T o) →* ℂˣ}
    {ρ_R : G.subGal (U.orbitStabilizerField T o) hEL →* (R_space →ₗ[ℂ] R_space)}
    {mVal aVal : ℕ → ℂ}
    (hP_ver : ∀ i, (P i).Verified) (hv_good : NF.lyingOver D v ∉ G.badPrimes)
    (B : BoundOrbitTraceData U G hDL T hT lifts orbits o hDE hEL hKiL P H v ω
      cosetRepDE hcosetRepDE subGalInc projH projΓ ρ_PH ρ_Par ξ_H ξ_ar ρ_R mVal aVal) (j : ℕ) :
    mVal j = aVal j := by
  refine (B.hmeas_eq j).trans (Eq.trans ?_ (B.harith_eq j).symm)
  refine Finset.sum_congr rfl fun y _ => ?_
  have hq : 2 ≤ (NF.primes D).norm v := (NF.primes D).hnorm_ge_two v
  have hq_pos : (0 : ℝ) < ((NF.primes D).norm v : ℝ) := by exact_mod_cast (show 0 < (NF.primes D).norm v by omega)
  have hq_ne : ((NF.primes D).norm v : ℂ) ≠ 0 := by exact_mod_cast (show (NF.primes D).norm v ≠ 0 by omega)
  -- Step 1: Derive `hcycle_return_eq` from `(hP_ver i).2.2` over `F = NF.compositum E K_i` + `symPow2Mat_trace`!
  have hprod : (∏ c : Fin (B.cycleCount j y), Matrix.trace (cycleTensorMatrix (B.measSlotMats j y c))) =
      ∏ c : Fin (B.cycleCount j y), Matrix.trace (cycleMatrixProd (B.arithSlotMats j y c)) := by
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [cycle_tensor_trace (B.measSlotMats j y c), B.hmeas_cycle_symPow j y c,
      B.harith_cycle_symPow j y c, symPow2Mat_trace, symPow2Mat_trace]
    let i := B.cycleIdeal j y c
    let F := NF.compositum (U.orbitStabilizerField T o) (U.idealStabilizerField T i)
    let hKiF : NF.Extends (U.idealStabilizerField T i) F := NF.hcomp_right _ _
    let hFL : NF.Extends F L := NF.hcomp_le hEL (hKiL i)
    let z := B.cyclePrime j y c
    let r := NF.relResDeg (NF.hcomp_left (U.orbitStabilizerField T o) (U.idealStabilizerField T i)) z
    let k := j / B.orbLen y.1
    let n := k / Nat.gcd r k
    have hz_ly : NF.lyingOver F z = NF.lyingOver D v := by
      have h1 := NF.hlyingOver_comp (NF.hcomp_left (U.orbitStabilizerField T o)
        (U.idealStabilizerField T i)) z
      rw [B.hcyclePrime_over j y c] at h1
      have h2 := NF.hlyingOver_comp hDE (B.primeE y.1)
      rw [B.hprimeE_over y.1] at h2
      exact (h2.trans h1).symm
    have hz_good : NF.lyingOver F z ∉ G.badPrimes := hz_ly.symm ▸ hv_good
    let ωF : G.SampleSpace (NF.lyingOver F z) := Eq.ndrec ω hz_ly.symm
    have hP_F := (hP_ver i).2.2 F hKiF hFL z n ωF hz_good
    have hm_pl := B.hmeas_plane_eq_P j y c
    have ha_pl := B.harith_plane_eq_lift j y c
    have htr_eq : Matrix.trace (B.measPlaneMat j y c) = Matrix.trace (B.arithPlaneMat j y c) :=
      hm_pl.1.trans (hP_F.1.trans ha_pl.1.symm)
    have hdet_eq : Matrix.det (B.measPlaneMat j y c) = Matrix.det (B.arithPlaneMat j y c) :=
      hm_pl.2.trans (hP_F.2.trans ha_pl.2.symm)
    rw [htr_eq, hdet_eq]
  -- Step 2: Derive `hhecke_norm_eq` from `H.hnorm_match` at `(B.primeE y.1, j / B.orbLen y.1, ωE)`!
  have hhecke : (((ξ_H ((B.baseRetH y.1) ^ (j / B.orbLen y.1))).1 : ℂˣ) : ℂ) =
      (((NF.primes D).norm v : ℂ) ^ (-(j : ℂ) * ((U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ)) / 2)) *
        ((ξ_ar ((B.baseRetArith y.1) ^ (j / B.orbLen y.1)) : ℂ)) := by
    let u := B.primeE y.1
    let k := j / B.orbLen y.1
    have hu_ly : NF.lyingOver (U.orbitStabilizerField T o) u = NF.lyingOver D v := by
      have h2 := NF.hlyingOver_comp hDE u
      rw [B.hprimeE_over y.1] at h2
      exact h2.symm
    have hu_good : NF.lyingOver (U.orbitStabilizerField T o) u ∉ G.badPrimes := hu_ly.symm ▸ hv_good
    let ωE : G.SampleSpace (NF.lyingOver (U.orbitStabilizerField T o) u) := Eq.ndrec ω hu_ly.symm
    rcases B.hbaseRetH_conj y.1 with ⟨t, ht⟩
    have hpow_conj : (B.baseRetH y.1) ^ k = t * (G.frobElem (U.orbitStabilizerField T o) hEL u ωE) ^ k * t⁻¹ := by
      rw [ht, conj_pow]
    have hchar_eq : H.measChar ((B.baseRetH y.1) ^ k) =
        H.measChar ((G.frobElem (U.orbitStabilizerField T o) hEL u ωE) ^ k) := by
      rw [hpow_conj, map_mul, map_mul, map_inv, mul_comm (H.measChar t), mul_assoc,
        mul_inv_cancel, mul_one]
    have hξH_val : ξ_H ((B.baseRetH y.1) ^ k) = H.measChar ((B.baseRetH y.1) ^ k) :=
      congrArg (fun f : G.subHD (U.orbitStabilizerField T o) hEL →* unitCircle => f ((B.baseRetH y.1) ^ k)) B.hξH_eq_H
    rw [hξH_val, hchar_eq, H.hnorm_match u k ωE hu_good, ← B.hξar_eq_val y.1 k]
    congr 1
    have hnorm_u : (NF.primes (U.orbitStabilizerField T o)).norm u =
        ((NF.primes D).norm v) ^ (B.orbLen y.1) := by
      have hn := NF.hrelNorm_pow hDE u
      rw [B.hprimeE_over y.1, B.hprimeE_deg y.1] at hn
      exact hn
    have hdvd : B.orbLen y.1 ∣ j := (B.horbLen_fix j y.1).mp y.2
    have hjk : (B.orbLen y.1 : ℂ) * (k : ℂ) = (j : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hwt : (U.heckeWeight (orbits o).hecke : ℂ) = (U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ) := by
      exact_mod_cast (orbits o).hweight
    have hcpow_pow : ∀ (z : ℂ),
        (((NF.primes D).norm v : ℂ) ^ B.orbLen y.1) ^ z =
          ((NF.primes D).norm v : ℂ) ^ ((B.orbLen y.1 : ℂ) * z) := by
      intro z
      have hqR_pow_pos : (0 : ℝ) < ((NF.primes D).norm v : ℝ) ^ B.orbLen y.1 := pow_pos hq_pos _
      have hqR_pow_ne : (((NF.primes D).norm v : ℂ) ^ B.orbLen y.1) ≠ 0 := pow_ne_zero _ hq_ne
      rw [Complex.cpow_def_of_ne_zero hqR_pow_ne, Complex.cpow_def_of_ne_zero hq_ne]
      congr 1
      have hlog1 : Complex.log (((NF.primes D).norm v : ℂ) ^ B.orbLen y.1) =
          (Real.log (((NF.primes D).norm v : ℝ) ^ B.orbLen y.1) : ℂ) := by
        rw [show (((NF.primes D).norm v : ℂ) ^ B.orbLen y.1) =
            ((((NF.primes D).norm v : ℝ) ^ B.orbLen y.1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hqR_pow_pos.le]
      have hlog2 : Complex.log ((NF.primes D).norm v : ℂ) =
          (Real.log ((NF.primes D).norm v : ℝ) : ℂ) := by
        rw [show ((NF.primes D).norm v : ℂ) = (((NF.primes D).norm v : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hq_pos.le]
      rw [hlog1, hlog2, Real.log_pow]
      push_cast
      ring
    rw [hnorm_u, Nat.cast_pow, hcpow_pow, hwt]
    congr 1
    calc (B.orbLen y.1 : ℂ) * (-(k : ℂ) * ((U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ)) / 2)
        = -((B.orbLen y.1 : ℂ) * (k : ℂ)) * ((U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ)) / 2 := by ring
      _ = -(j : ℂ) * ((U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ)) / 2 := by rw [hjk]
  have hpow : (((NF.primes D).norm v : ℂ) ^
      (-(j : ℂ) * ((U.weight T : ℂ) - (U.orbitHighestWeightSum T o : ℂ)) / 2)) =
      (((NF.primes D).norm v : ℂ) ^ (-(j : ℂ) * (U.weight T : ℂ) / 2)) *
      (((NF.primes D).norm v : ℂ) ^ ((j : ℂ) * (U.orbitHighestWeightSum T o : ℂ) / 2)) := by
    rw [← Complex.cpow_add _ _ hq_ne]
    congr 1
    ring
  rw [hprod, hhecke, hpow]
  ring

/-- Helper: transport `fixedSubmodule` along an equivariant linear equivalence `P ≃ₗ[ℂ] ℂ`. -/
private lemma fixed_tensor_triv_equiv {G P R : Type*} [Group G]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (ρ_P : G →* (P →ₗ[ℂ] P)) (ρ_R : G →* (R →ₗ[ℂ] R)) (ξ : G →* ℂˣ)
    (eP : P ≃ₗ[ℂ] ℂ) (heP : ∀ g p, eP (ρ_P g p) = eP p) :
    Nonempty (fixedSubmodule (fun g : G => (ξ g : ℂ) • TensorProduct.map (ρ_P g) (ρ_R g)) ≃ₗ[ℂ]
      fixedSubmodule (fun g : G => (ξ g : ℂ) • ρ_R g)) := by
  let Φ : (P ⊗[ℂ] R) ≃ₗ[ℂ] R :=
    (TensorProduct.congr eP (LinearEquiv.refl ℂ R)).trans (TensorProduct.lid ℂ R)
  have hΦ_eq : ∀ (g : G) (t : P ⊗[ℂ] R),
      Φ (((ξ g : ℂ) • TensorProduct.map (ρ_P g) (ρ_R g)) t) = ((ξ g : ℂ) • ρ_R g) (Φ t) := by
    intro g t
    simp only [LinearMap.smul_apply, map_smul]
    congr 1
    induction t using TensorProduct.inductionOn with
    | tmul p r =>
      simp [Φ, TensorProduct.map_tmul, heP g p, map_smul]
    | add x y ihx ihy =>
      simp [map_add, ihx, ihy]
  refine ⟨{
    toFun := fun x => ⟨Φ x.1, fun g => by rw [← hΦ_eq g x.1, x.2 g]⟩
    invFun := fun y => ⟨Φ.symm y.1, fun g => by
      apply Φ.injective
      rw [hΦ_eq g (Φ.symm y.1), Φ.apply_symm_apply, y.2 g]⟩
    left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
    map_add' := fun x y => Subtype.ext (Φ.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (Φ.map_smul c x.1)
  }⟩

/-- **Derives measured character equality in Case 3 directly from Theorem 3.1(ii) (ZERO new
Frobenius-density hypothesis!):**
If two continuous `unitCircle` characters `χ₁, χ₂` on `H_E` agree on every good sample
`G.frobElem E hEL v ω` (`NF.lyingOver E v ∉ G.badPrimes`), then forming their 1-dimensional
unitary quotient `V_diff` gives prime sum `π_E(x) + O(1)`, which contradicts Theorem 3.1(ii)'s
`O(√x log(2x))` estimate and `(NF.primes E).hpi_growth` unless `χ₁ = χ₂`! -/
private lemma unitary_char_eq_of_thm31_bound {NF : NumberFieldSystem} {L E : NF.Field}
    (G : GlobalMeasGroup NF L) (hEL : NF.Extends E L)
    (χ₁ χ₂ : G.subHD E hEL →* unitCircle)
    (hχ₁_cont : Continuous (fun h : G.subHD E hEL => ((χ₁ h).1 : ℂˣ)))
    (hχ₂_cont : Continuous (fun h : G.subHD E hEL => ((χ₂ h).1 : ℂˣ)))
    (hgood : ∀ (v : (NF.primes E).Prime) (ω : G.SampleSpace (NF.lyingOver E v)),
      NF.lyingOver E v ∉ G.badPrimes →
      χ₁ (G.frobElem E hEL v ω) = χ₂ (G.frobElem E hEL v ω))
    (h31E : ∀ V : FinUnitaryRep (G.subHD E hEL),
      IsO_SqrtLog (fun x => ∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V v 1)) :
    ∀ h : G.subHD E hEL, χ₁ h = χ₂ h := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨h₀, hh₀⟩
  let qChar : G.subHD E hEL →* unitCircle := χ₁ * χ₂⁻¹
  have hq₀ : (((qChar h₀).1 : ℂˣ) : ℂ) ≠ 1 := by
    intro h1
    apply hh₀
    have hq1 : qChar h₀ = 1 := Subtype.ext (Units.ext h1)
    have hm : χ₁ h₀ * (χ₂ h₀)⁻¹ = 1 := hq1
    calc χ₁ h₀ = (χ₁ h₀ * (χ₂ h₀)⁻¹) * χ₂ h₀ := by group
      _ = 1 * χ₂ h₀ := by rw [hm]
      _ = χ₂ h₀ := one_mul _
  have hq_cont : Continuous (fun h : G.subHD E hEL => (((qChar h).1 : ℂˣ) : ℂ)) := by
    have hc1 : Continuous (fun h : G.subHD E hEL => (((χ₁ h).1 : ℂˣ) : ℂ)) :=
      Units.continuous_val.comp hχ₁_cont
    have hc2 : Continuous (fun h : G.subHD E hEL => (((χ₂ h).1 : ℂˣ) : ℂ)) :=
      Units.continuous_val.comp hχ₂_cont
    have heq : (fun h : G.subHD E hEL => (((qChar h).1 : ℂˣ) : ℂ)) =
        fun h => (((χ₁ h).1 : ℂˣ) : ℂ) * ((((χ₂ h).1 : ℂˣ) : ℂ))⁻¹ := by
      funext h; simp [qChar]
    rw [heq]
    exact hc1.mul (hc2.inv₀ fun h => Units.ne_zero _)
  let V_diff : FinUnitaryRep (G.subHD E hEL) :=
    { Space := EuclideanSpace ℂ (Fin 1)
      ρ :=
        { toFun := fun h =>
            { toFun := fun x => (((qChar h).1 : ℂˣ) : ℂ) • x
              invFun := fun x => (((qChar h⁻¹).1 : ℂˣ) : ℂ) • x
              left_inv := fun x => by
                dsimp only
                rw [smul_smul, ← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, inv_mul_cancel,
                  map_one, OneMemClass.coe_one, Units.val_one, one_smul]
              right_inv := fun x => by
                dsimp only
                rw [smul_smul, ← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel,
                  map_one, OneMemClass.coe_one, Units.val_one, one_smul]
              map_add' := fun x y => smul_add _ x y
              map_smul' := fun c x => smul_comm _ c x
              norm_map' := fun x => by
                change ‖(((qChar h).1 : ℂˣ) : ℂ) • x‖ = ‖x‖
                rw [norm_smul, (qChar h).2, one_mul] }
          map_one' := by ext x i; simp
          map_mul' := fun a b => by
            ext x i
            change ((((qChar (a * b)).1 : ℂˣ) : ℂ) • x) i =
              ((((qChar a).1 : ℂˣ) : ℂ) • ((((qChar b).1 : ℂˣ) : ℂ) • x)) i
            simp [map_mul, mul_smul] }
      hρ_cont := by
        intro x
        exact hq_cont.smul continuous_const }
  have hfix0 : G.measFixedDim E hEL V_diff = 0 := by
    have hbot : V_diff.fixedSub = ⊥ := by
      ext x
      simp only [FinUnitaryRep.fixedSub, fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
      refine ⟨fun hfix => ?_, fun hx => by subst hx; intro h; simp⟩
      have h0 := hfix h₀
      change (((qChar h₀).1 : ℂˣ) : ℂ) • x = x at h0
      have hsub : ((((qChar h₀).1 : ℂˣ) : ℂ) - 1) • x = 0 := by
        rw [sub_smul, one_smul, h0, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq₀)
    change Module.finrank ℂ V_diff.fixedSub = 0
    rw [hbot, finrank_bot]
  have htr_val : ∀ h : G.subHD E hEL,
      LinearMap.trace ℂ V_diff.Space (V_diff.toLin h) = (((qChar h).1 : ℂˣ) : ℂ) := by
    intro h
    have hlin : V_diff.toLin h = (((qChar h).1 : ℂˣ) : ℂ) • LinearMap.id := by
      ext x i; rfl
    rw [hlin, map_smul, LinearMap.trace_id]
    have hdim1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by
      simp
    change (((qChar h).1 : ℂˣ) : ℂ) * (Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) : ℂ) = _
    rw [hdim1]; simp
  have hgood_trace : ∀ v : (NF.primes E).Prime, NF.lyingOver E v ∉ G.badPrimes →
      measBTrace G E hEL V_diff v 1 = 1 := by
    intro v hv_good
    unfold measBTrace GlobalMeasGroup.measExpectedTrace
    rw [hfix0, Nat.cast_zero, sub_zero]
    have h1 : (fun ω : G.SampleSpace (NF.lyingOver E v) =>
        LinearMap.trace ℂ V_diff.Space (V_diff.toLin ((G.frobElem E hEL v ω) ^ 1))) =
        fun _ => (1 : ℂ) := by
      funext ω
      rw [pow_one, htr_val]
      have hq1 : qChar (G.frobElem E hEL v ω) = 1 := by
        change χ₁ (G.frobElem E hEL v ω) * (χ₂ (G.frobElem E hEL v ω))⁻¹ = 1
        rw [hgood v ω hv_good, mul_inv_cancel]
      rw [hq1]; rfl
    rw [h1, G.hexpect_one]
  let badFiberE : Finset (NF.primes E).Prime := G.badPrimes.biUnion (NF.fiberOf E)
  have hbad_mem : ∀ v : (NF.primes E).Prime, v ∈ badFiberE ↔ NF.lyingOver E v ∈ G.badPrimes := by
    intro v; simp only [badFiberE, Finset.mem_biUnion, NF.hfiber]
    exact ⟨fun ⟨p, hp, hlv⟩ => hlv ▸ hp, fun hv => ⟨NF.lyingOver E v, hv, rfl⟩⟩
  have hdiff_bd : ∀ x : ℝ,
      ‖(∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V_diff v 1) -
       ((NF.primes E).piCount x : ℂ)‖ ≤ 2 * (badFiberE.card : ℝ) := by
    intro x
    have hpi_eq : ((NF.primes E).piCount x : ℂ) = ∑ _v ∈ (NF.primes E).primesUpTo x, (1 : ℂ) := by
      simp [PrimeData.piCount]
    rw [hpi_eq, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not ((NF.primes E).primesUpTo x) (· ∈ badFiberE)]
    have hzero : (∑ v ∈ ((NF.primes E).primesUpTo x).filter (fun v => ¬ v ∈ badFiberE),
        (measBTrace G E hEL V_diff v 1 - 1)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hg : NF.lyingOver E v ∉ G.badPrimes := fun h =>
        (Finset.mem_filter.mp hv).2 ((hbad_mem v).mpr h)
      rw [hgood_trace v hg, sub_self]
    rw [hzero, add_zero]
    calc ‖∑ v ∈ ((NF.primes E).primesUpTo x).filter (· ∈ badFiberE),
            (measBTrace G E hEL V_diff v 1 - 1)‖
        ≤ ∑ v ∈ ((NF.primes E).primesUpTo x).filter (· ∈ badFiberE),
            ‖measBTrace G E hEL V_diff v 1 - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _v ∈ ((NF.primes E).primesUpTo x).filter (· ∈ badFiberE), (2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hmb : ‖measBTrace G E hEL V_diff v 1‖ ≤ 1 := by
            unfold measBTrace GlobalMeasGroup.measExpectedTrace
            rw [hfix0, Nat.cast_zero, sub_zero]
            exact G.hexpect_norm_le _ _ 1 zero_le_one fun ω => by
              rw [pow_one, htr_val]; exact le_of_eq (qChar _).2
          calc ‖measBTrace G E hEL V_diff v 1 - 1‖
              ≤ ‖measBTrace G E hEL V_diff v 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
      _ ≤ ∑ _v ∈ badFiberE, (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun _ _ _ => by norm_num)
      _ = 2 * (badFiberE.card : ℝ) := by simp [mul_comm]
  rcases h31E V_diff with ⟨C, hC_pos, hC_bd⟩
  have hpi_le : ∀ x : ℝ, 2 ≤ x →
      (NF.primes E).piCount x ≤ C * Real.sqrt x * Real.log (2 * x) + 2 * (badFiberE.card : ℝ) := by
    intro x hx
    have h1 := hdiff_bd x
    have h2 := hC_bd x hx
    have hpi_nn : 0 ≤ (NF.primes E).piCount x := Nat.cast_nonneg _
    have htri : ‖((NF.primes E).piCount x : ℂ)‖ ≤
        ‖∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V_diff v 1‖ +
        ‖(∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V_diff v 1) -
          ((NF.primes E).piCount x : ℂ)‖ := by
      have heq : ((NF.primes E).piCount x : ℂ) =
          (∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V_diff v 1) -
          ((∑ v ∈ (NF.primes E).primesUpTo x, measBTrace G E hEL V_diff v 1) -
            ((NF.primes E).piCount x : ℂ)) := by ring
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi_nn] at htri
    linarith
  have hratio0 := (NF.primes E).hpi_growth
  rcases (NF.primes E).hpi_pos_eventually with ⟨X₀, hX₀_ge2, hpi_pos⟩
  have hinv0 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / (NF.primes E).piCount x) Filter.atTop (nhds 0) := by
    have hge : ∀ᶠ x in Filter.atTop,
        0 ≤ (1 : ℝ) / (NF.primes E).piCount x ∧
        (1 : ℝ) / (NF.primes E).piCount x ≤ Real.sqrt x * Real.log (2 * x) / (NF.primes E).piCount x := by
      filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
      have hp := hpi_pos x hx
      have hsqrt : 1 ≤ Real.sqrt x := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have hlog : 1 ≤ Real.log (2 * x) := by
        have hexp : Real.exp 1 ≤ 2 * x := by have := Real.exp_one_lt_d9; linarith
        have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
      exact ⟨div_nonneg zero_le_one hp.le, div_le_div_of_nonneg_right (by nlinarith) hp.le⟩
    exact squeeze_zero' (hge.mono fun _ h => h.1) (hge.mono fun _ h => h.2) hratio0
  have hsum0 : Filter.Tendsto
      (fun x : ℝ => C * (Real.sqrt x * Real.log (2 * x) / (NF.primes E).piCount x) +
        (2 * (badFiberE.card : ℝ)) * ((1 : ℝ) / (NF.primes E).piCount x))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => C * (Real.sqrt x * Real.log (2 * x) / (NF.primes E).piCount x))
        Filter.atTop (nhds (C * 0)) := hratio0.const_mul C
    have h2 : Filter.Tendsto (fun x : ℝ => (2 * (badFiberE.card : ℝ)) * ((1 : ℝ) / (NF.primes E).piCount x))
        Filter.atTop (nhds ((2 * (badFiberE.card : ℝ)) * 0)) := hinv0.const_mul (2 * (badFiberE.card : ℝ))
    have hadd := h1.add h2
    simpa only [mul_zero, add_zero] using hadd
  have hlt1 := (tendsto_order.mp hsum0).2 (1 : ℝ) one_pos
  have hev : ∀ᶠ x in Filter.atTop,
      (1 : ℝ) ≤ C * (Real.sqrt x * Real.log (2 * x) / (NF.primes E).piCount x) +
        (2 * (badFiberE.card : ℝ)) * ((1 : ℝ) / (NF.primes E).piCount x) := by
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    have hp := hpi_pos x hx
    have hle := hpi_le x (le_trans hX₀_ge2 hx)
    have hdiv := div_le_div_of_nonneg_right hle hp.le
    change (((NF.primes E).primesUpTo x).card : ℝ) / (((NF.primes E).primesUpTo x).card : ℝ) ≤ _ at hdiv
    rw [div_self (ne_of_gt hp)] at hdiv
    calc (1 : ℝ) ≤ (C * Real.sqrt x * Real.log (2 * x) + 2 * (badFiberE.card : ℝ)) /
            (NF.primes E).piCount x := hdiv
      _ = C * (Real.sqrt x * Real.log (2 * x) / (NF.primes E).piCount x) +
            (2 * (badFiberE.card : ℝ)) * ((1 : ℝ) / (NF.primes E).piCount x) := by ring
  rcases (hev.and hlt1).exists with ⟨x, hge1, hlt⟩
  linarith

/-- **Derives Equation (6.2) (`measFixed = arithFixed`) across ALL 3 cases directly from the
actual orbit tensor actions (ZERO fixed-space answers and ZERO case shortcuts assumed!):**
- Case 1 (`0 < d`): derived from `HasFullProductSU2Image`, `U.hSU2_perfect`, and
  `commutator_fixed_zero_of_irred_ge_two` + `tensor_fixed_zero_of_left_fixed_free`.
- Case 2 (`d = 0`, `δ` infinite): derived by squaring `hH_ver` over `L` + closed-kernel cofinite
  Chebotarev `U.chebotarevCharTrivial` + `scalar_nontriv_fixed_zero`.
- Case 3 (`d = 0`, `δ` finite): derived from Hodge--Tate parity `Even w`, preselected
  `(orbits o).case3FiniteData`, `U.hfiniteDataOfOpenFinRep_factors`, and Theorem 3.1(ii) via
  `unitary_char_eq_of_thm31_bound`! -/
private lemma orbit_action_fixed_dim_eq {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {L D : NF.Field} {G : GlobalMeasGroup NF L} {hDL : NF.Extends D L}
    {T : U.Rep D} {hT : U.IsPureTensorSubquotient T}
    {lifts : ∀ i : Fin (U.numIdeals T), U.Plane (U.idealStabilizerField T i)}
    {orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o}
    {o : Fin (U.numOrbits T)}
    {hEL : NF.Extends (U.orbitStabilizerField T o) L}
    {H : HeckeTransportData G (U.orbitStabilizerField T o) hEL
      (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke)}
    {measFixed arithFixed : ℕ}
    (hfullSU2 : HasFullProductSU2Image U G T)
    (hell_bad : U.ellPrime ∈ G.badPrimes)
    (hhecke_bad : U.heckeBadPrimes (orbits o).hecke ⊆ G.badPrimes)
    (hH_ver : H.Verified)
    (hcase3_split : NF.SplitsFiniteData L (orbits o).case3FiniteData)
    (h31E : ∀ V : FinUnitaryRep (G.subHD (U.orbitStabilizerField T o) hEL),
      IsO_SqrtLog (fun x => ∑ v ∈ (NF.primes (U.orbitStabilizerField T o)).primesUpTo x,
        measBTrace G (U.orbitStabilizerField T o) hEL V v 1))
    (act : OrbitActionComparison U G hDL T hT lifts orbits o hEL H measFixed arithFixed) :
    measFixed = arithFixed := by
  let E := U.orbitStabilizerField T o
  let H_E := G.subHD E hEL
  let H_L : Subgroup H_E := (G.subHD L (NF.ext_refl L)).subgroupOf H_E
  let Γ_E := U.GalGroup E
  let Γ_L : Subgroup Γ_E := (U.galIncl hEL).range
  let projH := G.projSub E hEL
  let projΓ : Γ_E →* G.subGal E hEL :=
    (G.subGalEquiv hEL).symm.toMonoidHom.comp (U.galToFinGal G.hL_gal hEL)
  have hprojH_HL : ∀ h : H_L, projH h.1 = 1 := by
    intro h
    apply Subtype.ext
    have hmem : G.proj h.1.1 ∈ G.subGal L (NF.ext_refl L) := h.2
    have hbot : G.galIso (G.proj h.1.1) ∈ (⊥ : Subgroup (NF.FinGal L G.hL_gal)) := by
      rw [← NF.hfinGalSub_refl L G.hL_gal]
      exact (G.hsubGal_ident L (NF.ext_refl L) (G.proj h.1.1)).mp hmem
    have h1 : G.galIso (G.proj h.1.1) = 1 := Subgroup.mem_bot.mp hbot
    exact G.galIso.injective (h1.trans (map_one G.galIso).symm)
  have hprojΓ_ΓL : ∀ g : Γ_L, projΓ g.1 = 1 := by
    intro g
    have hmem : g.1 ∈ (U.galToFinGal G.hL_gal hEL).ker := by
      rw [← U.hgalIncl_ker_finGal G.hL_gal hEL]
      exact g.2
    change (G.subGalEquiv hEL).symm (U.galToFinGal G.hL_gal hEL g.1) = 1
    rw [MonoidHom.mem_ker.mp hmem, map_one]
  have hprojΓ_surj : Function.Surjective projΓ :=
    (G.subGalEquiv hEL).symm.surjective.comp (U.hgalToFinGal_surj G.hL_gal hEL)
  by_cases hd : 0 < U.orbitHighestWeightSum T o
  · -- Case 1: `0 < d`, DERIVE commutator fixed-freeness from `HasFullProductSU2Image` +
    -- `U.hSU2_perfect` + `commutator_fixed_zero_of_irred_ge_two`, then apply
    -- `tensor_fixed_zero_of_left_fixed_free`!
    rcases act.hcase1_PH_su2 hd with ⟨hdimPH, ρ_su2, hρ_su2_eq, hρ_su2_irred⟩
    have hPH_free : ∀ v : act.P_H,
        (∀ a b : H_L, act.ρ_PH (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) v = v) → v = 0 := by
      -- Product of perfect `SU(2)` is perfect:
      have hprod_perf : ∀ x : Fin (U.numIdeals T) → U.SU2Group,
          x ∈ Subgroup.closure { c : Fin (U.numIdeals T) → U.SU2Group |
            ∃ a b, c = a * b * a⁻¹ * b⁻¹ } := by
        let K := Subgroup.closure { c : Fin (U.numIdeals T) → U.SU2Group |
          ∃ a b, c = a * b * a⁻¹ * b⁻¹ }
        have hsingle : ∀ (j : Fin (U.numIdeals T)) (s : U.SU2Group),
            Pi.mulSingle (M := fun _ => U.SU2Group) j s ∈ K := by
          intro j s
          have hs : s ∈ Subgroup.closure { c : U.SU2Group | ∃ a b, c = a * b * a⁻¹ * b⁻¹ } := by
            rw [U.hSU2_perfect]; trivial
          refine Subgroup.closure_induction (p := fun s _ =>
              Pi.mulSingle (M := fun _ => U.SU2Group) j s ∈ K) ?_ ?_ ?_ ?_ hs
          · rintro c ⟨a, b, rfl⟩
            refine Subgroup.subset_closure ⟨Pi.mulSingle j a, Pi.mulSingle j b, ?_⟩
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [Pi.mulSingle_eq_of_ne hij]
          · simp [K.one_mem]
          · intro x y _ _ hx hy
            have hmul : Pi.mulSingle (M := fun _ => U.SU2Group) j (x * y) =
                Pi.mulSingle j x * Pi.mulSingle j y := by
              funext i; by_cases hij : i = j <;> simp [hij, Pi.mulSingle_eq_of_ne]
            rw [hmul]; exact K.mul_mem hx hy
          · intro x _ hx
            have hinv : Pi.mulSingle (M := fun _ => U.SU2Group) j x⁻¹ =
                (Pi.mulSingle j x)⁻¹ := by
              funext i; by_cases hij : i = j <;> simp [hij, Pi.mulSingle_eq_of_ne]
            rw [hinv]; exact K.inv_mem hx
        intro x
        have hx_prod : (Finset.univ.toList.map fun j =>
            Pi.mulSingle (M := fun _ => U.SU2Group) j (x j)).prod = x := by
          have hlp : ∀ (L : List (Fin (U.numIdeals T))), L.Nodup → ∀ i,
              ((L.map fun j => Pi.mulSingle (M := fun _ => U.SU2Group) j (x j)).prod) i =
              if i ∈ L then x i else 1 := by
            intro L; induction L with
            | nil => intro _ _; simp
            | cons a tl ih =>
              intro hnd i; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons]
              rw [ih hnd.2 i]
              by_cases hia : i = a
              · subst hia; simp [hnd.1]
              · simp [hia]
          funext i
          rw [hlp Finset.univ.toList (Finset.nodup_toList _)]
          simp [Finset.mem_toList]
        rw [← hx_prod]
        refine K.list_prod_mem fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
        exact hsingle j (x j)
      intro v hv
      refine commutator_fixed_zero_of_irred_ge_two ρ_su2 hdimPH hρ_su2_irred (fun w hw => ?_) v ?_
      · intro x
        let St := Subgroup.closure { c : Fin (U.numIdeals T) → U.SU2Group |
          ∃ a b, c = a * b * a⁻¹ * b⁻¹ }
        refine Subgroup.closure_induction (p := fun y _ => ρ_su2 y w = w) ?_ ?_ ?_ ?_ (hprod_perf x)
        · rintro c ⟨a, b, rfl⟩; exact hw a b
        · simp
        · intro x₁ x₂ _ _ h₁ h₂; rw [map_mul, Module.End.mul_apply, h₂, h₁]
        · intro x₁ _ h₁
          have h2 := congrArg (ρ_su2 x₁⁻¹) h₁
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h2
          exact h2.symm
      · intro a b
        rcases hfullSU2 a with ⟨ha, rfl⟩
        rcases hfullSU2 b with ⟨hb, rfl⟩
        let haE : H_L := ⟨⟨ha.1, G.hsubGal_anti hEL (NF.ext_refl L) ha.2⟩, ha.2⟩
        let hbE : H_L := ⟨⟨hb.1, G.hsubGal_anti hEL (NF.ext_refl L) hb.2⟩, hb.2⟩
        have hcomm_eq : U.su2SlotHom G T ha * U.su2SlotHom G T hb *
            (U.su2SlotHom G T ha)⁻¹ * (U.su2SlotHom G T hb)⁻¹ =
            U.su2SlotHom G T (ha * hb * ha⁻¹ * hb⁻¹) := by simp [map_mul, map_inv]
        rw [hcomm_eq, ← hρ_su2_eq (ha * hb * ha⁻¹ * hb⁻¹)]
        exact hv haE hbE
    have hm0 : measFixed = 0 := by
      have hbot : fixedSubmodule
          (fun h : H_E => (((H.measChar h).1 : ℂˣ) : ℂ) •
            TensorProduct.map (act.ρ_PH h) (act.ρ_R (projH h))) = ⊥ := by
        ext t
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
        refine ⟨fun hfix => tensor_fixed_zero_of_left_fixed_free H_L act.ρ_PH
          (unitCircle.subtype.comp H.measChar) (act.ρ_R.comp projH)
          (fun h => by simp [hprojH_HL h]; rfl) hPH_free t (fun h => hfix h),
          fun ht => by subst ht; intro h; simp⟩
      exact act.hmeas_frob.trans (by rw [hbot, finrank_bot])
    rcases act.hcase1_Par_irred hd with ⟨hdimPar, hPar_irred⟩
    -- Direct 1-dimensional `ℂ · v` invariance on `Γ_L` (no commutator premise needed on `Γ_L`!):
    have ha0 : arithFixed = 0 := by
      by_cases he : Even (U.weight T)
      · rcases he with ⟨m, hm⟩
        have hw : U.weight T = 2 * m := by omega
        let ξm : Γ_E →* ℂˣ :=
          { toFun := fun g => (orbits o).ξ_char g * (U.chiCyc E g) ^ (-m)
            map_one' := by simp
            map_mul' := fun g₁ g₂ => by simp only [map_mul, mul_zpow]; ac_rfl }
        have hbot : fixedSubmodule
            (fun g : Γ_E => ((ξm g : ℂˣ) : ℂ) •
              TensorProduct.map (act.ρ_Par g) (act.ρ_R (projΓ g))) = ⊥ := by
          ext t
          simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
            Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
          refine ⟨fun hfix => ?_, fun ht => by subst ht; intro g; simp⟩
          let bR := Module.Basis.ofVectorSpace ℂ act.R_space
          let projCoord : Module.Basis.ofVectorSpaceIndex ℂ act.R_space →
              (act.P_ar ⊗[ℂ] act.R_space) →ₗ[ℂ] act.P_ar :=
            fun i => (TensorProduct.rid ℂ act.P_ar).toLinearMap.comp
              (TensorProduct.map LinearMap.id (bR.coord i))
          have hcoord_zero : ∀ i, projCoord i t = 0 := by
            intro i
            let v : act.P_ar := projCoord i t
            have hv_line : ∀ g : U.GalGroup L,
                act.ρ_Par (U.galIncl hEL g) v = ((ξm (U.galIncl hEL g))⁻¹ : ℂˣ) • v := by
              intro g
              have hgL : U.galIncl hEL g ∈ Γ_L := ⟨g, rfl⟩
              have hR1 : act.ρ_R (projΓ (U.galIncl hEL g)) = LinearMap.id := by
                rw [hprojΓ_ΓL ⟨U.galIncl hEL g, hgL⟩, map_one]; rfl
              have hfixg := hfix (U.galIncl hEL g)
              rw [hR1] at hfixg
              have hproj_map : ∀ u : act.P_ar ⊗[ℂ] act.R_space,
                  projCoord i (TensorProduct.map (act.ρ_Par (U.galIncl hEL g)) LinearMap.id u) =
                    act.ρ_Par (U.galIncl hEL g) (projCoord i u) := by
                intro u
                induction u using TensorProduct.inductionOn with
                | tmul p r =>
                  simp [projCoord, LinearMap.id_apply, TensorProduct.map_tmul, map_smul]
                | add x y ihx ihy =>
                  simp [map_add, ihx, ihy]
              have h1 := congrArg (projCoord i) hfixg
              rw [LinearMap.smul_apply, map_smul, hproj_map t] at h1
              have h2 := congrArg (fun x => (((ξm (U.galIncl hEL g))⁻¹ : ℂˣ) : ℂ) • x) h1
              rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
              exact h2
            let W : Submodule ℂ act.P_ar := Submodule.span ℂ {v}
            have hW_inv : ∀ g : U.GalGroup L, ∀ w ∈ W, act.ρ_Par (U.galIncl hEL g) w ∈ W := by
              intro g w hw
              rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
              rw [map_smul, hv_line g, Units.smul_def, smul_smul]
              exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
            rcases hPar_irred W hW_inv with hbotW | htopW
            · have hvW : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
              rw [hbotW] at hvW
              exact (Submodule.mem_bot ℂ).mp hvW
            · exfalso
              have hle1 : Module.finrank ℂ W ≤ 1 := by
                have hcard := finrank_span_le_card (R := ℂ) ({v} : Set act.P_ar)
                simpa [W] using hcard
              rw [htopW, finrank_top] at hle1
              omega
          -- Reconstruct `t = 0` from `∀ i, projCoord i t = 0`:
          have hbasis_recon : ∀ u : act.P_ar ⊗[ℂ] act.R_space,
              ∃ S : Finset (Module.Basis.ofVectorSpaceIndex ℂ act.R_space),
                u = ∑ i ∈ S, projCoord i u ⊗ₜ[ℂ] bR i := by
            intro u
            induction u using TensorProduct.inductionOn with
            | tmul p r =>
              refine ⟨Finset.univ, ?_⟩
              conv_lhs => rw [← bR.sum_repr r, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [projCoord, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                Module.Basis.coord_apply]
            | add x y ihx ihy =>
              classical
              rcases ihx with ⟨Sx, hx⟩
              rcases ihy with ⟨Sy, hy⟩
              refine ⟨Sx ∪ Sy, ?_⟩
              have hzero_x : ∀ i ∈ (Sx ∪ Sy) \ Sx, projCoord i x = 0 := by
                intro i hi
                have hnot : i ∉ Sx := (Finset.mem_sdiff.mp hi).2
                rw [hx, map_sum]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hne : j ≠ i := fun h => hnot (h ▸ hj)
                simp [projCoord, Module.Basis.coord_apply, bR.repr_self, hne]
              have hzero_y : ∀ i ∈ (Sx ∪ Sy) \ Sy, projCoord i y = 0 := by
                intro i hi
                have hnot : i ∉ Sy := (Finset.mem_sdiff.mp hi).2
                rw [hy, map_sum]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hne : j ≠ i := fun h => hnot (h ▸ hj)
                simp [projCoord, Module.Basis.coord_apply, bR.repr_self, hne]
              have hx_ext : ∑ i ∈ Sx ∪ Sy, projCoord i x ⊗ₜ[ℂ] bR i = x := by
                rw [← Finset.sum_sdiff Finset.subset_union_left,
                  Finset.sum_eq_zero (fun i hi => by rw [hzero_x i hi, TensorProduct.zero_tmul]),
                  zero_add, ← hx]
              have hy_ext : ∑ i ∈ Sx ∪ Sy, projCoord i y ⊗ₜ[ℂ] bR i = y := by
                rw [← Finset.sum_sdiff Finset.subset_union_right,
                  Finset.sum_eq_zero (fun i hi => by rw [hzero_y i hi, TensorProduct.zero_tmul]),
                  zero_add, ← hy]
              conv_lhs => rw [← hx_ext, ← hy_ext, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [map_add, TensorProduct.add_tmul]
          rcases hbasis_recon t with ⟨S, hS⟩
          rw [hS]
          exact Finset.sum_eq_zero fun i _ => by rw [hcoord_zero i, TensorProduct.zero_tmul]
        exact (act.harith_frob_even m hw).trans (by
          change Module.finrank ℂ (fixedSubmodule
              (fun g : Γ_E => ((ξm g : ℂˣ) : ℂ) •
                TensorProduct.map (act.ρ_Par g) (act.ρ_R (projΓ g)))) = 0
          rw [hbot, finrank_bot])
      · exact act.harith_frob_odd he
    exact hm0.trans ha0.symm
  · -- `d = 0`:
    have hd0 : U.orbitHighestWeightSum T o = 0 := Nat.eq_zero_of_not_pos hd
    rcases act.hcase0_PH_triv hd0 with ⟨eH, heH⟩
    rcases act.hcase0_Par_triv hd0 with ⟨eA, heA⟩
    let δ : U.GalGroup L →* ℂˣ :=
      { toFun := fun g =>
          ((orbits o).ξ_char (U.galIncl hEL g)) ^ 2 *
            (U.chiCyc E (U.galIncl hEL g)) ^ (-U.weight T)
        map_one' := by simp
        map_mul' := fun a b => by simp only [map_mul, mul_pow, mul_zpow]; ac_rfl }
    have hδ_ladic : U.IsLAdicContChar δ := by
      have h1 : U.IsLAdicContChar ((orbits o).ξ_char.comp (U.galIncl hEL)) :=
        U.hLAdic_comp_galIncl hEL (orbits o).hξ_ladic
      have h1sq : U.IsLAdicContChar
          ({ toFun := fun g => ((orbits o).ξ_char (U.galIncl hEL g)) ^ (2 : ℤ)
             map_one' := by simp
             map_mul' := fun a b => by simp only [map_mul, mul_zpow] } : U.GalGroup L →* ℂˣ) :=
        U.hLAdic_zpow 2 h1
      have h2 : U.IsLAdicContChar ((U.chiCyc E).comp (U.galIncl hEL)) :=
        U.hLAdic_comp_galIncl hEL (U.hchiCyc_ladic E)
      have h2w : U.IsLAdicContChar
          ({ toFun := fun g => (U.chiCyc E (U.galIncl hEL g)) ^ (-U.weight T)
             map_one' := by simp
             map_mul' := fun a b => by simp only [map_mul, mul_zpow] } : U.GalGroup L →* ℂˣ) :=
        U.hLAdic_zpow (-U.weight T) h2
      have hmul := U.hLAdic_mul h1sq h2w
      have hδ_eq : δ =
          ({ toFun := fun g => ((orbits o).ξ_char (U.galIncl hEL g)) ^ (2 : ℤ)
             map_one' := by simp
             map_mul' := fun a b => by simp only [map_mul, mul_zpow] } : U.GalGroup L →* ℂˣ) *
          ({ toFun := fun g => (U.chiCyc E (U.galIncl hEL g)) ^ (-U.weight T)
             map_one' := by simp
             map_mul' := fun a b => by simp only [map_mul, mul_zpow] } : U.GalGroup L →* ℂˣ) := by
        ext g; simp [δ, sq]
      rw [hδ_eq]
      exact hmul
    by_cases hfin : ∀ g : U.GalGroup L, δ g = 1
    · -- Case 3: `d = 0`, `δ` trivial on `Γ_L` -> DERIVE `Even w`, activate preselected
      -- `case3FiniteData`, factor through `Gal(L/E)`, and DERIVE `H.measChar = η ∘ projH`
      -- from Theorem 3.1(ii) via `unitary_char_eq_of_thm31_bound`!
      have hht0 : act.htWeight_δ = 0 := act.hht_fin_zero hd0 hfin
      have hht_add : act.htWeight_δ = 2 * act.htWeight_ξ - U.weight T := act.hht_add hd0
      have hw_even : U.weight T = 2 * act.htWeight_ξ := by omega
      have hEvenW : Even (U.weight T) := ⟨act.htWeight_ξ, by omega⟩
      have hw_half : U.weight T / 2 = act.htWeight_ξ := by omega
      let η_o := (orbits o).case3Char
      let Mη := charToMat1 η_o
      have hη_sq_one_L : ∀ g : Γ_E, g ∈ (U.galToFinGal G.hL_gal hEL).ker → (η_o g) ^ 2 = 1 := by
        intro g hg
        rw [← U.hgalIncl_ker_finGal G.hL_gal hEL] at hg
        rcases hg with ⟨gL, rfl⟩
        have h1 := hfin gL
        change ((orbits o).ξ_char (U.galIncl hEL gL)) ^ 2 *
          (U.chiCyc E (U.galIncl hEL gL)) ^ (-U.weight T) = 1 at h1
        change ((orbits o).ξ_char (U.galIncl hEL gL) *
          (U.chiCyc E (U.galIncl hEL gL)) ^ (-(U.weight T / 2))) ^ 2 = 1
        rw [mul_pow, ← zpow_natCast ((U.chiCyc E (U.galIncl hEL gL)) ^ (-(U.weight T / 2))) 2,
          ← zpow_mul, show -(U.weight T / 2) * (2 : ℕ) = -U.weight T by omega]
        exact h1
      -- Finite image of `η_o` on `Γ_E` (cosets of `ker (galToFinGal)` times `{±1}`):
      have hMη_fin : Set.Finite (Set.range Mη) := by
        let qmap : NF.finGalSub G.hL_gal hEL → Γ_E := fun σ => (U.hgalToFinGal_surj G.hL_gal hEL σ).choose
        have hqmap : ∀ σ, U.galToFinGal G.hL_gal hEL (qmap σ) = σ :=
          fun σ => (U.hgalToFinGal_surj G.hL_gal hEL σ).choose_spec
        let S_fin : Set (Matrix (Fin 1) (Fin 1) ℂ) :=
          (fun p : NF.finGalSub G.hL_gal hEL × Bool =>
            (if p.2 then (1 : ℂ) else (-1 : ℂ)) • Mη (qmap p.1)) '' Set.univ
        have hS_fin : S_fin.Finite := Set.finite_univ.image _
        refine hS_fin.subset ?_
        rintro _ ⟨g, rfl⟩
        let σ := U.galToFinGal G.hL_gal hEL g
        let k : Γ_E := (qmap σ)⁻¹ * g
        have hk_ker : k ∈ (U.galToFinGal G.hL_gal hEL).ker := by
          simp only [MonoidHom.mem_ker, k, map_mul, map_inv, hqmap σ]
          exact inv_mul_cancel σ
        have hk_sq : (η_o k : ℂ) ^ 2 = 1 := by
          have := congrArg Units.val (hη_sq_one_L k hk_ker)
          simpa [Units.val_pow_eq_pow_val] using this
        have hcases : (η_o k : ℂ) = 1 ∨ (η_o k : ℂ) = -1 := by
          have hfac : ((η_o k : ℂ) - 1) * ((η_o k : ℂ) + 1) = 0 := by linear_combination hk_sq
          rcases mul_eq_zero.mp hfac with h1 | hm1
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
        have hg_eq : g = qmap σ * k := by simp [k]
        rcases hcases with h1 | hm1
        · refine ⟨(σ, true), Set.mem_univ _, ?_⟩
          ext i j; fin_cases i; fin_cases j
          simp [Mη, charToMat1, hg_eq, map_mul, Matrix.mul_apply, h1]
        · refine ⟨(σ, false), Set.mem_univ _, ?_⟩
          ext i j; fin_cases i; fin_cases j
          simp [Mη, charToMat1, hg_eq, map_mul, Matrix.mul_apply, hm1]
      -- `η_o` is `ℓ`-adically continuous -> `Mη.ker` is CLOSED and finite-index -> OPEN!
      have hη_ladic : U.IsLAdicContChar η_o := by
        have h2 := U.hLAdic_zpow (-(U.weight T / 2)) (U.hchiCyc_ladic E)
        have hmul := U.hLAdic_mul (orbits o).hξ_ladic h2
        have heq : η_o = (orbits o).ξ_char *
            ({ toFun := fun g => (U.chiCyc E g) ^ (-(U.weight T / 2))
               map_one' := by simp
               map_mul' := fun a b => by simp only [map_mul, mul_zpow] } : Γ_E →* ℂˣ) := by
          ext g; rfl
        rw [heq]; exact hmul
      have hMη_ker_eq : Mη.ker = η_o.ker := by
        ext g
        simp only [MonoidHom.mem_ker, Mη, charToMat1]
        constructor
        · intro h
          have h00 := congrFun (congrFun h 0) 0
          exact Units.ext h00
        · intro h
          ext i j; fin_cases i; fin_cases j; simp [h]
      have hMη_closed : IsClosed (Mη.ker : Set Γ_E) := by
        rw [hMη_ker_eq]; exact U.hLAdic_closed_ker hη_ladic
      have hη_range_fin : Set.Finite (Set.range η_o) := by
        have hinj : Function.Injective (fun u : ℂˣ => (Matrix.of fun (_ _ : Fin 1) => (u : ℂ))) := by
          intro u₁ u₂ h
          exact Units.ext (congrFun (congrFun h 0) 0)
        refine Set.Finite.of_finite_image (f := fun u : ℂˣ => (Matrix.of fun (_ _ : Fin 1) => (u : ℂ)))
          ?_ hinj.injOn
        refine hMη_fin.subset ?_
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, rfl⟩
      have hMη_quot_fin : Finite (Γ_E ⧸ Mη.ker) := by
        rw [hMη_ker_eq]
        have hsub : Set.Finite (Set.range (QuotientGroup.kerLift η_o)) :=
          hη_range_fin.subset (by rintro _ ⟨q, rfl⟩; induction q using Quotient.inductionOn with | h g => exact ⟨g, rfl⟩)
        exact Set.finite_univ_iff.mp
          (Set.Finite.of_finite_image (f := QuotientGroup.kerLift η_o)
            (hsub.subset (Set.image_subset_range _ _))
            ((QuotientGroup.kerLift_injective η_o).injOn))
      have : Fintype (Γ_E ⧸ Mη.ker) := Fintype.ofFinite _
      have hMη_open : IsOpen (Mη.ker : Set Γ_E) :=
        isOpen_of_isClosed_finiteIndex Mη.ker hMη_closed
      -- Activate the preselected `case3FiniteData` and factor `Mη` through `Gal(L/E)`!
      have hsplit_Mη : NF.SplitsFiniteData L (U.finiteDataOfOpenFinRep Mη hMη_fin hMη_open) := by
        have hcond : U.orbitHighestWeightSum T o = 0 ∧ Even (U.weight T) ∧
            Set.Finite (Set.range Mη) ∧ IsOpen (Mη.ker : Set Γ_E) :=
          ⟨hd0, hEvenW, hMη_fin, hMη_open⟩
        simpa [OrbitDecomp.case3FiniteData, Mη, η_o, hcond] using hcase3_split
      rcases U.hfiniteDataOfOpenFinRep_factors G.hL_gal hEL Mη hMη_fin hMη_open hsplit_Mη with
        ⟨M_bar, hM_bar⟩
      -- Extract `unitCircle`-valued finite character `η_fin : NF.finGalSub G.hL_gal hEL →* unitCircle`:
      have : Fintype (NF.finGalSub G.hL_gal hEL) := Fintype.ofFinite _
      have hM_bar_unit : ∀ σ : NF.finGalSub G.hL_gal hEL, ‖M_bar σ 0 0‖ = 1 := by
        intro σ
        have hord_pos : 0 < Fintype.card (NF.finGalSub G.hL_gal hEL) := Fintype.card_pos
        have hpow1 : σ ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) = 1 := pow_card_eq_one
        have hMp : (M_bar σ) ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) = 1 := by
          rw [← map_pow, hpow1, map_one]
        have hmat_pow : ∀ (A : Matrix (Fin 1) (Fin 1) ℂ) (k : ℕ), (A ^ k) 0 0 = (A 0 0) ^ k := by
          intro A k; induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
        have h00 : (M_bar σ 0 0) ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) = 1 := by
          rw [← hmat_pow, hMp]; rfl
        have hnorm_pow : ‖M_bar σ 0 0‖ ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) = 1 := by
          rw [← norm_pow, h00, norm_one]
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have : ‖M_bar σ 0 0‖ ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) < 1 ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) (Nat.ne_of_gt hord_pos)
          rw [one_pow] at this; linarith
        · have : 1 ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) < ‖M_bar σ 0 0‖ ^ (Fintype.card (NF.finGalSub G.hL_gal hEL)) :=
            pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hord_pos)
          rw [one_pow] at this; linarith
      let η_fin : NF.finGalSub G.hL_gal hEL →* unitCircle :=
        { toFun := fun σ =>
            ⟨Units.mk0 (M_bar σ 0 0) (fun h0 => by have := hM_bar_unit σ; rw [h0, norm_zero] at this; norm_num at this),
             hM_bar_unit σ⟩
          map_one' := by apply Subtype.ext; apply Units.ext; simp
          map_mul' := fun a b => by
            apply Subtype.ext; apply Units.ext
            change M_bar (a * b) 0 0 = M_bar a 0 0 * M_bar b 0 0
            rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one] }
      let η : G.subGal E hEL →* unitCircle := η_fin.comp (G.subGalEquiv hEL).toMonoidHom
      have hηA : ∀ g : Γ_E,
          (((orbits o).ξ_char g * (U.chiCyc E g) ^ (-act.htWeight_ξ) : ℂˣ) : ℂ) =
            ((η (projΓ g)).1 : ℂ) := by
        intro g
        have h1 := congrFun (congrFun (hM_bar g) 0) 0
        change (η_o g : ℂ) = M_bar (U.galToFinGal G.hL_gal hEL g) 0 0 at h1
        have hη_eq : ((η (projΓ g)).1 : ℂ) = M_bar (U.galToFinGal G.hL_gal hEL g) 0 0 := by
          simp [η, projΓ, η_fin]
        rw [hη_eq, ← h1]
        change (((orbits o).ξ_char g * (U.chiCyc E g) ^ (-act.htWeight_ξ) : ℂˣ) : ℂ) =
          (((orbits o).ξ_char g * (U.chiCyc E g) ^ (-(U.weight T / 2)) : ℂˣ) : ℂ)
        rw [hw_half]
      -- DERIVE `H.measChar h = η (projH h)` for ALL `h : H_E` from Theorem 3.1(ii)!
      have hη_pull_cont : Continuous (fun h : H_E => (((η (projH h)).1 : ℂˣ))) := by
        have hproj_cont : Continuous projH :=
          Continuous.subtype_mk (G.hproj_cont.comp continuous_subtype_val) _
        have hdisc : DiscreteTopology (G.subGal E hEL) := inferInstance
        have hf : Continuous (fun σ : G.subGal E hEL => ((η σ).1 : ℂˣ)) :=
          continuous_of_discreteTopology
        exact hf.comp hproj_cont
      have hη_good : ∀ (v : (NF.primes E).Prime) (ω : G.SampleSpace (NF.lyingOver E v)),
          NF.lyingOver E v ∉ G.badPrimes →
          H.measChar (G.frobElem E hEL v ω) = η (projH (G.frobElem E hEL v ω)) := by
        intro v ω hv_good
        apply Subtype.ext; apply Units.ext
        have hv_ell : NF.lyingOver E v ≠ U.ellPrime := fun h => hv_good (h ▸ hell_bad)
        have hv_hbad : NF.lyingOver E v ∉ U.heckeBadPrimes (orbits o).hecke :=
          fun h => hv_good (hhecke_bad h)
        have hv_ram : NF.lyingOver E v ∉ NF.ramifiedPrimes L :=
          fun h => hv_good (G.hram_subset_bad h)
        have h1 := H.hnorm_match v 1 ω hv_good
        rw [pow_one, Nat.cast_one] at h1
        have hwt_eq : (U.heckeWeight (orbits o).hecke : ℂ) = ((2 * act.htWeight_ξ : ℤ) : ℂ) := by
          exact_mod_cast ((orbits o).hweight.trans (by rw [hd0]; omega))
        rw [hwt_eq] at h1
        have hpow_int : (((NF.primes E).norm v : ℂ) ^ (-(1 : ℂ) * ((2 * act.htWeight_ξ : ℤ) : ℂ) / 2)) =
            (((NF.primes E).norm v : ℂ) ^ (-act.htWeight_ξ)) := by
          rw [show -(1 : ℂ) * ((2 * act.htWeight_ξ : ℤ) : ℂ) / 2 = ((-act.htWeight_ξ : ℤ) : ℂ) by push_cast; ring,
            Complex.cpow_intCast]
        have hfrob_val := U.hheckeMatch_frob (orbits o).hecke (orbits o).ξ_char (orbits o).hhecke_match
          v 1 hv_hbad hv_ell
        rw [pow_one] at hfrob_val
        have hcyc_val := U.hchiCyc_arithFrob E v hv_ell
        have hLHS : (((H.measChar (G.frobElem E hEL v ω)).1 : ℂˣ) : ℂ) =
            ((η (projΓ (U.arithFrobGal E v))).1 : ℂ) := by
          rw [h1, hpow_int, ← hfrob_val, ← hcyc_val, ← hηA (U.arithFrobGal E v)]
          simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
          exact mul_comm _ _
        rw [hLHS]
        rcases U.hgalToFinGal_arithFrob G.hL_gal hEL v hv_ram with ⟨g₁, hg₁⟩
        rcases G.hfrobSubGal_compat hEL v ω hv_good with ⟨g₂, hg₂⟩
        have hconj_fin : ∀ (g : NF.finGalSub G.hL_gal hEL) (x : NF.finGalSub G.hL_gal hEL),
            η_fin (g * x * g⁻¹) = η_fin x := fun g x => by
          rw [map_mul, map_mul, map_inv, mul_comm (η_fin g), mul_assoc, mul_inv_cancel, mul_one]
        have hA_fin : η (projΓ (U.arithFrobGal E v)) = η_fin (NF.arithFrob G.hL_gal hEL v) := by
          change η_fin (G.subGalEquiv hEL ((G.subGalEquiv hEL).symm (U.galToFinGal G.hL_gal hEL (U.arithFrobGal E v)))) = _
          rw [MulEquiv.apply_symm_apply, hg₁, hconj_fin]
        have hM_fin : η (projH (G.frobElem E hEL v ω)) = η_fin (NF.arithFrob G.hL_gal hEL v) := by
          change η_fin (G.subGalEquiv hEL (G.frobSubGal E hEL v ω)) = _
          rw [hg₂, hconj_fin]
        rw [hA_fin, hM_fin]
      have hηH_all : ∀ h : H_E, H.measChar h = η (projH h) :=
        unitary_char_eq_of_thm31_bound G hEL H.measChar (η.comp projH)
          H.hmeasChar_cont hη_pull_cont hη_good h31E
      have hηH : ∀ h : H_E, (((H.measChar h).1 : ℂˣ) : ℂ) = ((η (projH h)).1 : ℂ) := fun h =>
        congrArg (fun u : unitCircle => (u.1 : ℂ)) (hηH_all h)
      -- Identify BOTH fixed spaces with `(η ⊗ R)^{Σ_E}`!
      rcases fixed_tensor_triv_equiv act.ρ_PH (act.ρ_R.comp projH)
          (unitCircle.subtype.comp H.measChar) eH heH with ⟨eqM⟩
      have hM_sub : fixedSubmodule (fun h : H_E => (((H.measChar h).1 : ℂˣ) : ℂ) • act.ρ_R (projH h)) =
          fixedSubmodule (fun σ : G.subGal E hEL => ((η σ).1 : ℂ) • act.ρ_R σ) := by
        ext r
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed]
        constructor
        · intro hfix σ
          rcases act.hprojH_surj σ with ⟨h, rfl⟩
          have hh := hfix h
          rwa [hηH h] at hh
        · intro hfix h
          rw [hηH h]
          exact hfix (projH h)
      have hM_rank : measFixed =
          Module.finrank ℂ (fixedSubmodule (fun σ : G.subGal E hEL => ((η σ).1 : ℂ) • act.ρ_R σ)) :=
        act.hmeas_frob.trans ((LinearEquiv.finrank_eq eqM).trans (by
          change Module.finrank ℂ (fixedSubmodule
            (fun h : H_E => (((H.measChar h).1 : ℂˣ) : ℂ) • act.ρ_R (projH h))) = _
          rw [hM_sub]))
      let ξh : Γ_E →* ℂˣ :=
        { toFun := fun g => (orbits o).ξ_char g * (U.chiCyc E g) ^ (-act.htWeight_ξ)
          map_one' := by simp
          map_mul' := fun g₁ g₂ => by simp only [map_mul, mul_zpow]; ac_rfl }
      rcases fixed_tensor_triv_equiv act.ρ_Par (act.ρ_R.comp projΓ) ξh eA heA with ⟨eqA⟩
      have hA_sub : fixedSubmodule (fun g : Γ_E => ((ξh g : ℂˣ) : ℂ) • act.ρ_R (projΓ g)) =
          fixedSubmodule (fun σ : G.subGal E hEL => ((η σ).1 : ℂ) • act.ρ_R σ) := by
        ext r
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed]
        constructor
        · intro hfix σ
          rcases hprojΓ_surj σ with ⟨g, rfl⟩
          have hg : (((orbits o).ξ_char g * (U.chiCyc E g) ^ (-act.htWeight_ξ) : ℂˣ) : ℂ) •
              act.ρ_R (projΓ g) r = r := hfix g
          rwa [hηA g] at hg
        · intro hfix g
          change (((orbits o).ξ_char g * (U.chiCyc E g) ^ (-act.htWeight_ξ) : ℂˣ) : ℂ) •
              act.ρ_R (projΓ g) r = r
          rw [hηA g]
          exact hfix (projΓ g)
      have hA_rank : arithFixed =
          Module.finrank ℂ (fixedSubmodule (fun σ : G.subGal E hEL => ((η σ).1 : ℂ) • act.ρ_R σ)) :=
        (act.harith_frob_even act.htWeight_ξ hw_even).trans ((LinearEquiv.finrank_eq eqA).trans (by
          change Module.finrank ℂ (fixedSubmodule
            (fun g : Γ_E => ((ξh g : ℂˣ) : ℂ) • act.ρ_R (projΓ g))) = _
          rw [hA_sub]))
      exact hM_rank.trans hA_rank.symm
    · -- Case 2: `d = 0`, `δ` nontrivial on `Γ_L` -> DERIVE `ξ_H` nontrivial on `H_L` by squaring
      -- `hH_ver` over `L` + closed-kernel cofinite Chebotarev `U.chebotarevCharTrivial`!
      have hξH_nontriv : ∃ h : H_L, (((H.measChar h.1).1 : ℂˣ) : ℂ) ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hfin
        refine U.chebotarevCharTrivial G.badPrimes δ (U.hLAdic_closed_ker hδ_ladic) fun w hw_good => ?_
        have hw_ell : NF.lyingOver L w ≠ U.ellPrime := fun h => hw_good (h ▸ hell_bad)
        have hw_ram : NF.lyingOver L w ∉ NF.ramifiedPrimes L :=
          fun h => hw_good (G.hram_subset_bad h)
        have hv_ly : NF.lyingOver E (NF.relLyingOver hEL w) = NF.lyingOver L w :=
          NF.hlyingOver_comp hEL w
        have hv_hbad : NF.lyingOver E (NF.relLyingOver hEL w) ∉ U.heckeBadPrimes (orbits o).hecke :=
          fun h => hw_good (hv_ly ▸ hhecke_bad h)
        have hv_ell : NF.lyingOver E (NF.relLyingOver hEL w) ≠ U.ellPrime :=
          fun h => hw_ell (hv_ly ▸ h)
        obtain ⟨ω⟩ := G.nonemptySample (NF.lyingOver L w)
        have hH_L := hH_ver L hEL (NF.ext_refl L) w 1 ω hw_good
        dsimp only at hH_L
        rw [pow_one, mul_one, Nat.cast_one] at hH_L
        have hwt_eq : (U.heckeWeight (orbits o).hecke : ℂ) = (U.weight T : ℂ) := by
          exact_mod_cast ((orbits o).hweight.trans (by rw [hd0]; omega))
        rw [hwt_eq] at hH_L
        have hmeas1 : (((H.measChar ⟨(G.frobElem L (NF.ext_refl L) w ω).1,
            G.hsubGal_anti hEL (NF.ext_refl L) (G.frobElem L (NF.ext_refl L) w ω).2⟩).1 : ℂˣ) : ℂ) = 1 :=
          hall ⟨⟨(G.frobElem L (NF.ext_refl L) w ω).1,
            G.hsubGal_anti hEL (NF.ext_refl L) (G.frobElem L (NF.ext_refl L) w ω).2⟩,
            (G.frobElem L (NF.ext_refl L) w ω).2⟩
        rw [hmeas1] at hH_L
        -- Square both sides of `1 = q_w^{-w/2} * heckeRawArithVal`!
        have hsq := congrArg (· ^ 2) hH_L
        rw [one_pow, mul_pow] at hsq
        have hq_ne : ((NF.primes L).norm w : ℂ) ≠ 0 := by
          exact_mod_cast (show (NF.primes L).norm w ≠ 0 by have := (NF.primes L).hnorm_ge_two w; omega)
        have hpow_sq : (((NF.primes L).norm w : ℂ) ^ (-(1 : ℂ) * (U.weight T : ℂ) / 2)) ^ 2 =
            ((NF.primes L).norm w : ℂ) ^ (-U.weight T) := by
          rw [sq, ← Complex.cpow_add _ _ hq_ne,
            show -(1 : ℂ) * (U.weight T : ℂ) / 2 + -(1 : ℂ) * (U.weight T : ℂ) / 2 =
              ((-U.weight T : ℤ) : ℂ) by push_cast; ring,
            Complex.cpow_intCast]
        rw [hpow_sq] at hsq
        -- Match `heckeRawArithVal` and `(NF.primes L).norm w` with `ξ_char` and `chiCyc` on `arithFrobGal L w`!
        rcases U.hgalIncl_arithFrob hEL w hw_ram with ⟨g₀, hg₀⟩
        have hξ_val : (((orbits o).ξ_char (U.galIncl hEL (U.arithFrobGal L w)) : ℂˣ) : ℂ) =
            U.heckeRawArithVal (orbits o).hecke (NF.relLyingOver hEL w) (NF.relResDeg hEL w) := by
          have hconj : (orbits o).ξ_char (U.galIncl hEL (U.arithFrobGal L w)) =
              (orbits o).ξ_char (U.arithFrobGal E (NF.relLyingOver hEL w) ^ NF.relResDeg hEL w) := by
            rw [hg₀, map_mul, map_mul, map_inv, mul_comm ((orbits o).ξ_char g₀), mul_assoc,
              mul_inv_cancel, mul_one]
          rw [hconj]
          exact U.hheckeMatch_frob (orbits o).hecke (orbits o).ξ_char (orbits o).hhecke_match
            (NF.relLyingOver hEL w) (NF.relResDeg hEL w) hv_hbad hv_ell
        have hcyc_val : ((U.chiCyc E (U.galIncl hEL (U.arithFrobGal L w)) : ℂˣ) : ℂ) =
            ((NF.primes L).norm w : ℂ) := by
          rw [U.hchiCyc_comp_galIncl hEL, U.hchiCyc_arithFrob L w hw_ell]
        apply Units.ext
        simp only [δ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_zpow_eq_zpow_val, Units.val_one]
        rw [hξ_val, hcyc_val, mul_comm]
        exact hsq.symm
      rcases fixed_tensor_triv_equiv act.ρ_PH (act.ρ_R.comp projH)
          (unitCircle.subtype.comp H.measChar) eH heH with ⟨eqM⟩
      have hm0 : measFixed = 0 := by
        have hbot : fixedSubmodule
            (fun h : H_E => (((H.measChar h).1 : ℂˣ) : ℂ) • act.ρ_R (projH h)) = ⊥ := by
          ext r
          simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
            Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
          refine ⟨fun hfix => scalar_nontriv_fixed_zero H_L
            (unitCircle.subtype.comp H.measChar) (act.ρ_R.comp projH)
            (fun h => by simp [hprojH_HL h]; rfl) hξH_nontriv r (fun h => hfix h),
            fun hr => by subst hr; intro h; simp⟩
        exact act.hmeas_frob.trans ((LinearEquiv.finrank_eq eqM).trans (by
          change Module.finrank ℂ (fixedSubmodule
            (fun h : H_E => (((H.measChar h).1 : ℂˣ) : ℂ) • act.ρ_R (projH h))) = 0
          rw [hbot, finrank_bot]))
      have ha0 : arithFixed = 0 := by
        by_cases he : Even (U.weight T)
        · rcases he with ⟨m, hm⟩
          have hw : U.weight T = 2 * m := by omega
          let ξm : Γ_E →* ℂˣ :=
            { toFun := fun g => (orbits o).ξ_char g * (U.chiCyc E g) ^ (-m)
              map_one' := by simp
              map_mul' := fun g₁ g₂ => by simp only [map_mul, mul_zpow]; ac_rfl }
          have hξm_nontriv : ∃ g : Γ_L, (ξm g.1 : ℂ) ≠ 1 := by
            by_contra hall
            push Not at hall
            apply hfin
            intro gL
            have hg1 : ξm (U.galIncl hEL gL) = 1 := Units.ext (hall ⟨U.galIncl hEL gL, ⟨gL, rfl⟩⟩)
            have hsq : (ξm (U.galIncl hEL gL)) ^ 2 = 1 := by rw [hg1, one_pow]
            have hδ_eq : (ξm (U.galIncl hEL gL)) ^ 2 = δ gL := by
              simp only [ξm, δ, MonoidHom.coe_mk, OneHom.coe_mk, mul_pow]
              congr 1
              rw [← zpow_natCast, ← zpow_mul]
              congr 1
              omega
            rwa [← hδ_eq]
          rcases fixed_tensor_triv_equiv act.ρ_Par (act.ρ_R.comp projΓ) ξm eA heA with ⟨eqA⟩
          have hbot : fixedSubmodule
              (fun g : Γ_E => ((ξm g : ℂˣ) : ℂ) • act.ρ_R (projΓ g)) = ⊥ := by
            ext r
            simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
              Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
            refine ⟨fun hfix => scalar_nontriv_fixed_zero Γ_L
              ξm (act.ρ_R.comp projΓ)
              (fun g => by simp [hprojΓ_ΓL g]; rfl) hξm_nontriv r (fun g => hfix g),
              fun hr => by subst hr; intro g; simp⟩
          exact (act.harith_frob_even m hw).trans ((LinearEquiv.finrank_eq eqA).trans (by
            change Module.finrank ℂ (fixedSubmodule
              (fun g : Γ_E => ((ξm g : ℂˣ) : ℂ) • act.ρ_R (projΓ g))) = 0
            rw [hbot, finrank_bot]))
        · exact act.harith_frob_odd he
      exact hm0.trans ha0.symm

theorem lem_6_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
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
  rcases lem_5_1_proof U ext T hT with ⟨lifts, hadm, hcoh⟩
  have hcuts : ∀ i, ∃ c : U.AbelianCut (lifts i), U.IsValidMarkedCut c := fun i => by
    rcases lem_2_1_proof U ext (lifts i) (hadm i) with ⟨c, hval, _, _⟩
    exact ⟨c, hval⟩
  let orbits : ∀ o : Fin (U.numOrbits T), OrbitDecomp U T hT lifts o :=
    fun o => buildOrbitDecomp U ext T hT lifts hadm hcoh hcuts o
  let planes : List (Sigma U.Plane) :=
    (List.finRange (U.numIdeals T)).map (fun i => ⟨U.idealStabilizerField T i, lifts i⟩)
  let heckes : List (Sigma U.HeckeLine) :=
    (List.finRange (U.numOrbits T)).map (fun o => ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩)
  let baseFd := NF.combineFiniteData
    (U.finiteDataOf T ::
      (List.finRange (U.numOrbits T)).map (fun o => (orbits o).R_finiteData) ++
      (List.finRange (U.numOrbits T)).map (fun o => (orbits o).case3FiniteData))
  let reqFd := requiredFiniteData U planes heckes baseFd
  have hP_adm : ∀ p ∈ planes, U.IsAdmissiblePlane p.2 := by
    intro p hp
    simp only [planes, List.mem_map] at hp
    rcases hp with ⟨i, _, rfl⟩
    exact hadm i
  let allFields : List NF.Field :=
    D :: (List.finRange (U.numIdeals T)).map (U.idealWitnessField T) ++
      planes.map Sigma.fst ++ heckes.map Sigma.fst
  rcases NF.exists_sufficientlyLargeGalois allFields reqFd with ⟨L, hL_gal, hL_ext, hL_split⟩
  have hL : NF.IsSufficientlyLargeGalois L allFields reqFd := ⟨hL_gal, hL_ext, hL_split⟩
  have hDL : NF.Extends D L := hL_ext D (by simp [allFields])
  have hL_entries : NF.IsSufficientlyLargeGalois L
      (planes.map Sigma.fst ++ heckes.map Sigma.fst) reqFd :=
    ⟨hL_gal, fun K hK => hL_ext K (by
      simp only [allFields, List.mem_cons, List.mem_append] at hK ⊢
      rcases hK with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2), hL_split⟩
  have hL_stab : NF.IsSufficientlyLargeGalois L
      (D :: (List.finRange (U.numIdeals T)).map (U.idealStabilizerField T))
      (U.finiteDataOf T) := by
    refine ⟨hL_gal, fun K hK => hL_ext K ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_map] at hK
      rcases hK with rfl | ⟨i, hi, rfl⟩
      · simp [allFields]
      · simp only [allFields, planes, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨⟨U.idealStabilizerField T i, lifts i⟩, ⟨i, hi, rfl⟩, rfl⟩)
    · have hcomb := (NF.hcombine_splits L _).mp hL_split
      have hbase := hcomb baseFd (by simp)
      exact ((NF.hcombine_splits L _).mp hbase) (U.finiteDataOf T) (by simp)
  rcases thm_3_1_proof U ext planes heckes L baseFd hP_adm hL_entries with
    ⟨G, hpoly, h31⟩
  -- Step 1: Single-slot surjectivity (deriving `L`-prime limit directly from Theorem 3.1(ii)):
  have hslot_surj : ∀ j : Fin (U.numIdeals T),
      Function.Surjective (fun g : (U.slotHom G T).range => g.1 j) := by
    intro j
    have hKL : NF.Extends (U.idealWitnessField T j) L := hL_ext _ (by
      simp only [allFields, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨j, List.mem_finRange j, rfl⟩)))
    have hrange_top : (slotProjHom U G T j).range = ⊤ := by
      by_contra hne
      rcases U.so3ProperSubgroupVolume _ (U.hslotImage_closed G T j) hne with
        ⟨C, c, r₀, hC, hc, hr₀, f, hf_bd, hf_cont, hf_nu, hf_mu⟩
      have hdom_in := ext.slotDominationInputs G T hT lifts orbits hadm hcoh hL hpoly j hKL
      have hL_lim_of_r : ∀ r, 0 < r → r < r₀ →
          Filter.Tendsto
            (fun x : ℝ => (∑ w ∈ (NF.primes L).primesUpTo x, f r (U.measProjClass G T j w)) /
              (NF.primes L).piCount x)
            Filter.atTop (nhds (U.haarSub (slotProjHom U G T j).range (f r))) := by
        intro r hr0 hrr
        let J_sub := (slotProjHom U G T j).range
        let μ : (U.SlotGroup → ℂ) → ℂ := U.haarSubC J_sub
        let 𝒜 : Set (U.SlotGroup → ℂ) :=
          { g | ∃ (m : ℕ) (a : Fin m → ℂ) (χ : Fin m → U.SlotGroup → ℂ)
              (V_rep : Fin m → FinUnitaryRep (G.subHD L (NF.ext_refl L))),
              (∀ y, g y = ∑ k : Fin m, a k * χ k y) ∧
              (∀ k, μ (χ k) = (G.measFixedDim L (NF.ext_refl L) (V_rep k) : ℂ)) ∧
              (∀ k, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 2 ≤ x →
                ‖(∑ w ∈ (NF.primes L).primesUpTo x, χ k (U.measProjClass G T j w)) -
                 (∑ w ∈ (NF.primes L).primesUpTo x,
                   G.measExpectedTrace L (NF.ext_refl L) (V_rep k) w 1)‖ ≤ C₀) }
        have hB_pos : ∀ᶠ x in Filter.atTop,
            0 < (((NF.primes L).primesUpTo x).filter (fun _ => (() : Unit) ∈ (Finset.univ : Finset Unit))).card := by
          rcases (NF.primes L).hpi_pos_eventually with ⟨X₀, _, hpos⟩
          filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
          simp only [Finset.mem_univ, Finset.filter_true]
          exact Nat.cast_pos.mp (hpos x hx)
        have h𝒜_tend : ∀ g ∈ 𝒜,
            Filter.Tendsto
              (fun x => (∑ w ∈ ((NF.primes L).primesUpTo x).filter
                  (fun _ => (() : Unit) ∈ (Finset.univ : Finset Unit)),
                  g (U.measProjClass G T j w)) /
                ((((NF.primes L).primesUpTo x).filter
                  (fun _ => (() : Unit) ∈ (Finset.univ : Finset Unit))).card : ℂ))
              Filter.atTop (nhds (μ g)) := by
          rintro g ⟨m, a, χ, V_rep, hg_eq, hμ_eq, htr_eq⟩
          have hO_g : IsO_SqrtLog (fun x =>
              (∑ w ∈ (NF.primes L).primesUpTo x, g (U.measProjClass G T j w)) -
              ((NF.primes L).piCount x : ℂ) * μ g) := by
            have hg_fun : g = fun y => ∑ k : Fin m, a k * χ k y := funext hg_eq
            have hμ_g : μ g = ∑ k : Fin m, a k * μ (χ k) := by
              rw [hg_fun]; exact U.hhaarSubC_sum J_sub Finset.univ a χ
            have hsum_g : ∀ x,
                (∑ w ∈ (NF.primes L).primesUpTo x, g (U.measProjClass G T j w)) -
                ((NF.primes L).piCount x : ℂ) * μ g =
                ∑ k : Fin m, a k *
                  ((∑ w ∈ (NF.primes L).primesUpTo x, χ k (U.measProjClass G T j w)) -
                    ((NF.primes L).piCount x : ℂ) * μ (χ k)) := by
              intro x
              simp_rw [hg_eq]
              rw [Finset.sum_comm, hμ_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum]; ring
            simp_rw [hsum_g]
            refine isO_SqrtLog_finset_sum Finset.univ _ fun k _ => isO_SqrtLog_const_mul (a k) ?_
            rcases htr_eq k with ⟨C₀, hC₀, hbd⟩
            have hdiff := isO_SqrtLog_of_bounded hC₀ hbd
            have h31_k := (h31 L (NF.ext_refl L) (V_rep k)).1
            have htot := isO_SqrtLog_add hdiff h31_k
            have heq_k : (fun x =>
                (∑ w ∈ (NF.primes L).primesUpTo x, χ k (U.measProjClass G T j w)) -
                  ((NF.primes L).piCount x : ℂ) * μ (χ k)) =
                fun x =>
                  ((∑ w ∈ (NF.primes L).primesUpTo x, χ k (U.measProjClass G T j w)) -
                   (∑ w ∈ (NF.primes L).primesUpTo x,
                     G.measExpectedTrace L (NF.ext_refl L) (V_rep k) w 1)) +
                  (∑ w ∈ (NF.primes L).primesUpTo x, measBTrace G L (NF.ext_refl L) (V_rep k) w 1) := by
              funext x
              unfold measBTrace PrimeData.piCount
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ_eq k]
              simp
            rw [heq_k]
            exact htot
          have ht := prime_avg_tendsto_of_isO_SqrtLog (NF.primes L)
            (fun w => g (U.measProjClass G T j w)) (μ g) hO_g
          simpa [Finset.filter_true, PrimeData.piCount] using ht
        have happrox : ∀ ε > 0, ∃ g ∈ 𝒜, ∀ y : U.SlotGroup, ‖(f r y : ℂ) - g y‖ ≤ ε := by
          intro ε hε
          rcases (hdom_in.2 (f r) (hf_cont r hr0 hrr) (hf_bd r hr0 hrr)).2 ε hε with
            ⟨m, a, χ, V_rep, hbd_ε, hμ_eq, htr_eq⟩
          exact ⟨fun y => ∑ k : Fin m, a k * χ k y,
            ⟨m, a, χ, V_rep, fun _ => rfl, hμ_eq, htr_eq⟩, hbd_ε⟩
        have hlimC := conditional_haar_continuous_limit (NF.primes L)
          (fun _ => (() : Unit)) (Finset.univ : Finset Unit) (U.measProjClass G T j)
          μ 𝒜 (fun y => (f r y : ℂ)) hB_pos (U.hhaarSubC_lip J_sub) h𝒜_tend happrox
        have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
        have hμ_re : (μ (fun y => (f r y : ℂ))).re = U.haarSub J_sub (f r) := by
          change (U.haarSubC J_sub (fun y => (f r y : ℂ))).re = U.haarSub J_sub (f r)
          rw [U.hhaarSubC_real J_sub (f r), Complex.ofReal_re]
        rw [hμ_re] at hlimR
        refine hlimR.congr fun x => ?_
        simp only [Function.comp_apply, Finset.mem_univ, Finset.filter_true, PrimeData.piCount]
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      have hdom : ∀ r, 0 < r → r < r₀ →
          U.haarSub (slotProjHom U G T j).range (f r) ≤ (NF.degree hKL : ℝ) * U.haarSO3 (f r) := by
        intro r hr0 hrr
        let clL_clean : (NF.primes L).Prime → U.SlotGroup := fun w =>
          if NF.lyingOver L w ∈ G.badPrimes then U.witnessProjClass T j (NF.relLyingOver hKL w)
          else U.measProjClass G T j w
        have hclL_deg1 : ∀ w, NF.relResDeg hKL w = 1 →
            clL_clean w = U.witnessProjClass T j (NF.relLyingOver hKL w) := by
          intro w hw1
          dsimp only [clL_clean]
          split_ifs with hbad
          · rfl
          · exact hdom_in.1 w hw1 hbad
        have hclL_lim : Filter.Tendsto
            (fun x : ℝ => (∑ w ∈ (NF.primes L).primesUpTo x, f r (clL_clean w)) /
              (NF.primes L).piCount x)
            Filter.atTop (nhds (U.haarSub (slotProjHom U G T j).range (f r))) := by
          let badL : Finset (NF.primes L).Prime := G.badPrimes.biUnion (NF.fiberOf L)
          have hbadL_mem : ∀ w : (NF.primes L).Prime, w ∈ badL ↔ NF.lyingOver L w ∈ G.badPrimes := by
            intro w
            simp only [badL, Finset.mem_biUnion, NF.hfiber]
            exact ⟨fun ⟨p, hp, hlw⟩ => hlw ▸ hp, fun hw => ⟨NF.lyingOver L w, hw, rfl⟩⟩
          have hdiff0 : Filter.Tendsto
              (fun x : ℝ => ((∑ w ∈ (NF.primes L).primesUpTo x, f r (clL_clean w)) -
                (∑ w ∈ (NF.primes L).primesUpTo x, f r (U.measProjClass G T j w))) /
                (NF.primes L).piCount x)
              Filter.atTop (nhds 0) := by
            rcases (NF.primes L).hpi_pos_eventually with ⟨X₀, _, hpi_pos⟩
            refine squeeze_zero_norm' ?_ (by
              have := (NF.primes L).hpi_growth.const_mul (badL.card : ℝ)
              simpa [PrimeData.piCount] using this)
            filter_upwards [Filter.eventually_ge_atTop (max 2 X₀)] with x hx
            have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
            have hxX : X₀ ≤ x := le_trans (le_max_right _ _) hx
            have hpos : 0 < (NF.primes L).piCount x := hpi_pos x hxX
            have hsqrt : 1 ≤ Real.sqrt x := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
            have hlog : 1 ≤ Real.log (2 * x) := by
              have hexp : Real.exp 1 ≤ 2 * x := by have := Real.exp_one_lt_d9; linarith
              have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
            have hnum_bd : ‖(∑ w ∈ (NF.primes L).primesUpTo x, f r (clL_clean w)) -
                (∑ w ∈ (NF.primes L).primesUpTo x, f r (U.measProjClass G T j w))‖ ≤
                (badL.card : ℝ) := by
              rw [← Finset.sum_sub_distrib,
                ← Finset.sum_filter_add_sum_filter_not ((NF.primes L).primesUpTo x) (· ∈ badL)]
              have hzero : (∑ w ∈ ((NF.primes L).primesUpTo x).filter (fun w => ¬ w ∈ badL),
                  (f r (clL_clean w) - f r (U.measProjClass G T j w))) = 0 := by
                refine Finset.sum_eq_zero fun w hw => ?_
                have hnb : NF.lyingOver L w ∉ G.badPrimes := fun h =>
                  (Finset.mem_filter.mp hw).2 ((hbadL_mem w).mpr h)
                simp [clL_clean, hnb]
              rw [hzero, add_zero]
              calc ‖∑ w ∈ ((NF.primes L).primesUpTo x).filter (· ∈ badL),
                      (f r (clL_clean w) - f r (U.measProjClass G T j w))‖
                  ≤ ∑ w ∈ ((NF.primes L).primesUpTo x).filter (· ∈ badL),
                      ‖f r (clL_clean w) - f r (U.measProjClass G T j w)‖ := norm_sum_le _ _
                _ ≤ ∑ _w ∈ ((NF.primes L).primesUpTo x).filter (· ∈ badL), (1 : ℝ) := by
                    refine Finset.sum_le_sum fun w _ => ?_
                    rw [Real.norm_eq_abs, abs_le]
                    have h1 := hf_bd r hr0 hrr (clL_clean w)
                    have h2 := hf_bd r hr0 hrr (U.measProjClass G T j w)
                    constructor <;> linarith
                _ ≤ ∑ _w ∈ badL, (1 : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => (Finset.mem_filter.mp hw).2)
                      (fun _ _ _ => zero_le_one)
                _ = (badL.card : ℝ) := by simp
            rw [norm_div, Real.norm_of_nonneg hpos.le]
            calc ‖(∑ w ∈ (NF.primes L).primesUpTo x, f r (clL_clean w)) -
                  (∑ w ∈ (NF.primes L).primesUpTo x, f r (U.measProjClass G T j w))‖ /
                    (NF.primes L).piCount x
                ≤ (badL.card : ℝ) / (NF.primes L).piCount x :=
                  div_le_div_of_nonneg_right hnum_bd hpos.le
              _ ≤ ((badL.card : ℝ) * (Real.sqrt x * Real.log (2 * x))) / (NF.primes L).piCount x := by
                  refine div_le_div_of_nonneg_right ?_ hpos.le
                  have hmul : 1 ≤ Real.sqrt x * Real.log (2 * x) := by nlinarith
                  have hnn : (0 : ℝ) ≤ (badL.card : ℝ) := Nat.cast_nonneg _
                  nlinarith
              _ = (badL.card : ℝ) * (Real.sqrt x * Real.log (2 * x) / (NF.primes L).piCount x) := by
                  ring
          have hadd := (hL_lim_of_r r hr0 hrr).add hdiff0
          rw [add_zero] at hadd
          refine hadd.congr fun x => ?_
          ring
        exact domination_from_prime_averages
          (NF.primes (U.idealWitnessField T j)) (NF.primes L)
          (NF.relLyingOver hKL) (NF.relFiber hKL) (NF.hrelFiber hKL)
          (NF.relResDeg hKL) (NF.hrelResDeg_pos hKL) (NF.hrelNorm_pow hKL)
          (NF.degree hKL) (NF.hdegree_pos hKL) (NF.hrelFiber_card_le hKL)
          (f r) 1 (fun g => (hf_bd r hr0 hrr g).1) (fun g => (hf_bd r hr0 hrr g).2)
          (U.witnessProjClass T j) clL_clean hclL_deg1
          (U.haarSub (slotProjHom U G T j).range (f r)) (U.haarSO3 (f r))
          hclL_lim
          ((hdom_in.2 (f r) (hf_cont r hr0 hrr) (hf_bd r hr0 hrr)).1)
          (NF.hpi_ratio_one hKL)
      exact ball_volume_domination_contradiction {
        M := (NF.degree hKL : ℝ)
        hM_pos := by exact_mod_cast NF.hdegree_pos hKL
        C := C, hC_pos := hC, c := c, hc_pos := hc, r₀ := r₀, hr₀_pos := hr₀
        nuBall := fun r => U.haarSub (slotProjHom U G T j).range (f r)
        muBall := fun t => U.haarSO3 (f (t / 2))
        nuBump := fun r => U.haarSub (slotProjHom U G T j).range (f r)
        muBump := fun r => U.haarSO3 (f r)
        hdom := hdom, hnu_lower := hf_nu, hnu_mono := fun _ _ _ => le_refl _,
        hmu_mono := fun r _ _ => by rw [show 2 * r / 2 = r by ring],
        hmu_upper := fun r hr0 hrr => by rw [show 2 * r / 2 = r by ring]; exact hf_mu r hr0 hrr
      }
    intro s
    have hs : s ∈ (slotProjHom U G T j).range := by rw [hrange_top]; trivial
    rcases hs with ⟨h, hh⟩
    exact ⟨⟨U.slotHom G T h, ⟨h, rfl⟩⟩, hh⟩
  -- Step 2: Pairwise non-graph via `hadjTrace_aut` + `polyAgreementAdjTrace` + scoped Chebotarev/Zariski:
  have hnograph : ∀ j₁ j₂ : Fin (U.numIdeals T), j₁ ≠ j₂ →
      ∀ φ : U.SlotGroup ≃* U.SlotGroup,
        ¬ ∀ g : (U.slotHom G T).range, g.1 j₂ = φ (g.1 j₁) := by
    intro j₁ j₂ hne φ hgraph
    have hEq_adj : ∀ h : G.subHD L (NF.ext_refl L),
        U.adjTrace (slotProjHom U G T j₂ h) = U.adjTrace (slotProjHom U G T j₁ h) := by
      intro h
      have hg : U.slotHom G T h j₂ = φ (U.slotHom G T h j₁) :=
        hgraph ⟨U.slotHom G T h, ⟨h, rfl⟩⟩
      change U.adjTrace (U.slotHom G T h j₂) = U.adjTrace (U.slotHom G T h j₁)
      rw [hg, U.hadjTrace_aut φ]
    have harith := ext.polyAgreementAdjTrace G T hT lifts orbits hadm hcoh hL hpoly j₁ j₂ hEq_adj
    exact ext.chebotarevZariskiDistinctIdeals T hT hL_stab G.badPrimes j₁ j₂ hne harith
  -- Step 3: ACTUAL joint `SO(3)^m` surjectivity via Goursat, THEN lift to full `SU(2)^m` surjectivity!
  have hfull : HasFullProductSO3Image U G T := by
    have htop : (U.slotHom G T).range = ⊤ :=
      goursat_product_simple_surjective U.hSlotGroup_simple U.hSlotGroup_nonab
        (U.numIdeals T) (U.slotHom G T).range hslot_surj hnograph
    intro y
    have hy : y ∈ (U.slotHom G T).range := by rw [htop]; trivial
    exact hy
  have hfullSU2 : HasFullProductSU2Image U G T := by
    have hproj_surj : Function.Surjective
        (fun g : (U.su2SlotHom G T).range => fun j : Fin (U.numIdeals T) => U.projSU2 (g.1 j)) := by
      intro y
      rcases hfull y with ⟨h, hh⟩
      refine ⟨⟨U.su2SlotHom G T h, ⟨h, rfl⟩⟩, ?_⟩
      funext j
      dsimp only
      rw [← U.hslotHom_eq G T h j, hh]
    have htop : (U.su2SlotHom G T).range = ⊤ :=
      perfect_central_cover_product_surjective U.projSU2 U.hprojSU2_central U.hSU2_perfect
        (U.numIdeals T) (U.su2SlotHom G T).range hproj_surj
    intro y
    have hy : y ∈ (U.su2SlotHom G T).range := by rw [htop]; trivial
    exact hy
  -- Step 4: Retain the SINGLE FIXED verified `(P_fam, H_fam)` families from `hpoly`, factor
  -- `(orbits o).R_rep` on `Gal(L/E)` via `U.hfiniteDataOfOpenFinRep_factors`, then invoke `OI-8`
  -- and DERIVE both Eq. (6.1) (cycle & line equalities from 3.1(i)) and all 3 cases of Eq. (6.2)!
  have hP_ex : ∀ i : Fin (U.numIdeals T), ∃ (hKiL : NF.Extends (U.idealStabilizerField T i) L)
      (P : PlaneTransportData G (U.idealStabilizerField T i) hKiL
        (U.planeNormFrobTrace (lifts i)) (U.planeNormFrobDet (lifts i))), P.Verified := fun i =>
    hpoly.2.2.2.1 ⟨U.idealStabilizerField T i, lifts i⟩
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  let hKiL : ∀ i : Fin (U.numIdeals T), NF.Extends (U.idealStabilizerField T i) L :=
    fun i => (hP_ex i).choose
  let P_fam : ∀ i : Fin (U.numIdeals T),
      PlaneTransportData G (U.idealStabilizerField T i) (hKiL i)
        (U.planeNormFrobTrace (lifts i)) (U.planeNormFrobDet (lifts i)) :=
    fun i => (hP_ex i).choose_spec.choose
  have hP_ver : ∀ i : Fin (U.numIdeals T), (P_fam i).Verified :=
    fun i => (hP_ex i).choose_spec.choose_spec
  have hH_ex : ∀ o : Fin (U.numOrbits T), ∃ (hEoL : NF.Extends (U.orbitStabilizerField T o) L)
      (H : HeckeTransportData G (U.orbitStabilizerField T o) hEoL
        (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke)), H.Verified := fun o =>
    hpoly.2.2.2.2.1 ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩
      (List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩)
  let hEoL : ∀ o : Fin (U.numOrbits T), NF.Extends (U.orbitStabilizerField T o) L :=
    fun o => (hH_ex o).choose
  let H_fam : ∀ o : Fin (U.numOrbits T),
      HeckeTransportData G (U.orbitStabilizerField T o) (hEoL o)
        (U.heckeWeight (orbits o).hecke) (U.heckeRawArithVal (orbits o).hecke) :=
    fun o => (hH_ex o).choose_spec.choose
  have hH_ver : ∀ o : Fin (U.numOrbits T), (H_fam o).Verified :=
    fun o => (hH_ex o).choose_spec.choose_spec
  have hR_split_all : ∀ (o : Fin (U.numOrbits T)) (hEL : NF.Extends (U.orbitStabilizerField T o) L),
      ∃ R_bar : NF.finGalSub G.hL_gal hEL →*
          Matrix (Fin (orbits o).R_dim) (Fin (orbits o).R_dim) ℂ,
        ∀ g, (orbits o).R_rep g = R_bar (U.galToFinGal G.hL_gal hEL g) := by
    intro o hEL
    have hcomb := (NF.hcombine_splits L _).mp hL_split
    have hbase := hcomb baseFd (by simp)
    have hsplit_o : NF.SplitsFiniteData L (orbits o).R_finiteData :=
      ((NF.hcombine_splits L _).mp hbase) (orbits o).R_finiteData
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩)))
    exact U.hfiniteDataOfOpenFinRep_factors G.hL_gal hEL (orbits o).R_rep (orbits o).hR_finite_image
      (orbits o).hR_open_ker hsplit_o
  have hcase3_split_all : ∀ o : Fin (U.numOrbits T),
      NF.SplitsFiniteData L (orbits o).case3FiniteData := by
    intro o
    have hcomb := (NF.hcombine_splits L _).mp hL_split
    have hbase := hcomb baseFd (by simp)
    exact ((NF.hcombine_splits L _).mp hbase) (orbits o).case3FiniteData
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩)))
  let R_bar : ∀ (o : Fin (U.numOrbits T)) (hEL : NF.Extends (U.orbitStabilizerField T o) L),
      NF.finGalSub G.hL_gal hEL →*
        Matrix (Fin (orbits o).R_dim) (Fin (orbits o).R_dim) ℂ :=
    fun o hEL => (hR_split_all o hEL).choose
  have hR_bar_spec : ∀ (o : Fin (U.numOrbits T)) (hEL : NF.Extends (U.orbitStabilizerField T o) L)
      (g : U.GalGroup (U.orbitStabilizerField T o)),
      (orbits o).R_rep g = R_bar o hEL (U.galToFinGal G.hL_gal hEL g) :=
    fun o hEL => (hR_split_all o hEL).choose_spec
  rcases ext.measuredOrbitRep G hDL T hT lifts orbits hadm hcoh hL hpoly hfullSU2
      hKiL P_fam hP_ver hEoL H_fam hH_ver R_bar hR_bar_spec with
    ⟨V, measOrb, arithOrb, hmeas_pointwise, harith_sum, hmeas_frob, horbit_cmp⟩
  have htrace_pointwise : ∀ (v : (NF.primes D).Prime)
      (ω : G.SampleSpace (NF.lyingOver D v)) (j : ℕ),
      NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
      LinearMap.trace ℂ V.Space (V.toLin ((G.frobElem D hDL v ω) ^ j)) =
        U.normFrobTrace T v j := by
    intro v ω j hv_good
    have hv_goodG : NF.lyingOver D v ∉ G.badPrimes := fun h =>
      hv_good (Finset.mem_union_left _ h)
    rw [hmeas_pointwise v ω j hv_good, harith_sum v j hv_good]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hDE : NF.Extends D (U.orbitStabilizerField T o) := U.horbit_ext T hT o
    rcases horbit_cmp o hDE with ⟨act, _cosetRepDE, _hcosetRepDE, _, _, htr⟩
    let _ : Fintype (G.CosetDE hDE (hEoL o)) := Fintype.ofFinite _
    let _ : DecidableEq (G.CosetDE hDE (hEoL o)) := Classical.decEq _
    rcases htr v ω hv_good with ⟨B⟩
    exact bound_orbit_trace_eq hP_ver hv_goodG B j
  have htrace_eq : ∀ v j, NF.lyingOver D v ∉ G.badPrimes ∪ U.badPrimesOfRep T →
      G.measExpectedTrace D hDL V v j = U.normFrobTrace T v j := by
    intro v j hv_good
    unfold GlobalMeasGroup.measExpectedTrace
    have hconst : (fun ω : G.SampleSpace (NF.lyingOver D v) =>
        LinearMap.trace ℂ V.Space (V.toLin ((G.frobElem D hDL v ω) ^ j))) =
        fun _ => U.normFrobTrace T v j * 1 := by
      funext ω; rw [htrace_pointwise v ω j hv_good, mul_one]
    rw [hconst, G.hexpect_const_mul, G.hexpect_one, mul_one]
  have hfixed_eq : G.measFixedDim D hDL V = eInv U T := by
    rw [hmeas_frob]
    unfold eInv
    rw [U.horith_frob_rec T]
    refine Finset.sum_congr rfl fun o _ => ?_
    have hDE : NF.Extends D (U.orbitStabilizerField T o) := U.horbit_ext T hT o
    rcases horbit_cmp o hDE with ⟨act, _, _, _, _, _⟩
    have hhbad : U.heckeBadPrimes (orbits o).hecke ⊆ G.badPrimes :=
      hpoly.2.2.1 ⟨U.orbitStabilizerField T o, (orbits o).hecke⟩
        (List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩)
    exact orbit_action_fixed_dim_eq hfullSU2 hpoly.1 hhbad (hH_ver o) (hcase3_split_all o)
      (fun V_E => (h31 (U.orbitStabilizerField T o) (hEoL o) V_E).1) act
  let badAll : Finset (NF.primes NF.Q).Prime := G.badPrimes ∪ U.badPrimesOfRep T
  have hb_good : ∀ v j, NF.lyingOver D v ∉ badAll →
      measBTrace G D hDL V v j = bTrace U T v j := fun v j hv_good => by
    simp only [measBTrace, bTrace, htrace_eq v j hv_good, hfixed_eq]
  rcases h31 D hDL V with ⟨h1, h2, _⟩
  let badFiberD : Finset (NF.primes D).Prime := badAll.biUnion (NF.fiberOf D)
  have hbad_mem : ∀ v : (NF.primes D).Prime, v ∈ badFiberD ↔ NF.lyingOver D v ∈ badAll := by
    intro v
    simp only [badFiberD, Finset.mem_biUnion, NF.hfiber]
    exact ⟨fun ⟨p, hp, hlv⟩ => hlv ▸ hp, fun hv => ⟨NF.lyingOver D v, hv, rfl⟩⟩
  have h1' : IsO_SqrtLog (primeSum U T) := by
    let C_bad1 : ℝ := ∑ v ∈ badFiberD, ‖bTrace U T v 1 - measBTrace G D hDL V v 1‖
    have hdiff1 : IsO_SqrtLog (fun x =>
        primeSum U T x - ∑ v ∈ (NF.primes D).primesUpTo x, measBTrace G D hDL V v 1) := by
      refine isO_SqrtLog_of_bounded (C₀ := C_bad1) (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x _ => ?_
      unfold primeSum
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not ((NF.primes D).primesUpTo x) (· ∈ badFiberD)]
      have hzero : (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => ¬ v ∈ badFiberD),
          (bTrace U T v 1 - measBTrace G D hDL V v 1)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hgood : NF.lyingOver D v ∉ badAll := fun h => (Finset.mem_filter.mp hv).2 ((hbad_mem v).mpr h)
        rw [hb_good v 1 hgood, sub_self]
      rw [hzero, add_zero]
      exact le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun _ _ _ => norm_nonneg _))
    have hsum_eq : primeSum U T = fun x =>
        (∑ v ∈ (NF.primes D).primesUpTo x, measBTrace G D hDL V v 1) +
        (primeSum U T x - ∑ v ∈ (NF.primes D).primesUpTo x, measBTrace G D hDL V v 1) := by
      funext x; ring
    rw [hsum_eq]
    exact isO_SqrtLog_add h1 hdiff1
  rcases U.hnormFrobTrace_bounded T hT with ⟨B_T, hBT_pos, hBT_bd⟩
  have h2' : IsO_SqrtLogSq (repWeightedPowerSum U T) := by
    have hre1 : repWeightedPowerSum U T = rationalInducedWeightedSum (NF.primes NF.Q)
        (fun p m => ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
          (NF.resDeg D v : ℂ) * bTrace U T v (m / NF.resDeg D v)) := by
      funext x
      exact orbit_induced_sum_reindex (NF.primes NF.Q) (NF.primes D) (NF.lyingOver D) (NF.fiberOf D)
        (NF.hfiber D) (NF.resDeg D) (NF.hresDeg_pos D) (NF.hnorm_pow D) (bTrace U T) x
    have hre2 : weightedPowerSumOf (NF.primes D) (measBTrace G D hDL V) =
        rationalInducedWeightedSum (NF.primes NF.Q)
          (fun p m => ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
            (NF.resDeg D v : ℂ) * measBTrace G D hDL V v (m / NF.resDeg D v)) := by
      funext x
      exact orbit_induced_sum_reindex (NF.primes NF.Q) (NF.primes D) (NF.lyingOver D) (NF.fiberOf D)
        (NF.hfiber D) (NF.resDeg D) (NF.hresDeg_pos D) (NF.hnorm_pow D) (measBTrace G D hDL V) x
    rw [hre1]
    rw [hre2] at h2
    let B_tot : ℝ := (B_T + (eInv U T : ℝ)) + ((Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.fixedSub : ℝ))
    let B_bad2 : ℝ := ∑ p ∈ badAll, ∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_tot
    refine rationalInducedWeightedSum_diff_finite_isO_SqrtLogSq (NF.primes NF.Q) badAll _ _
      B_bad2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun p hp m _ => Finset.sum_congr rfl fun v hv => by
        have hlv : NF.lyingOver D v = p := (NF.hfiber D p v).mp (Finset.mem_filter.mp hv).1
        rw [hb_good v _ (hlv ▸ hp)]) ?_ h2
    intro p hp m hm
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
            ((NF.resDeg D v : ℂ) * bTrace U T v (m / NF.resDeg D v) -
             (NF.resDeg D v : ℂ) * measBTrace G D hDL V v (m / NF.resDeg D v))‖
        ≤ ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
            ‖(NF.resDeg D v : ℂ) * (bTrace U T v (m / NF.resDeg D v) -
              measBTrace G D hDL V v (m / NF.resDeg D v))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v _ => ?_)
          rw [mul_sub]
      _ ≤ ∑ v ∈ (NF.fiberOf D p).filter (fun v => NF.resDeg D v ∣ m),
            (NF.resDeg D v : ℝ) * B_tot := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hdiv_pos : 1 ≤ m / NF.resDeg D v := by
            rcases (Finset.mem_filter.mp hv).2 with ⟨k, hk⟩
            have hpos := NF.hresDeg_pos D v
            have hk_pos : 1 ≤ k := by nlinarith
            rw [hk, Nat.mul_div_cancel_left k (by omega)]
            exact hk_pos
          have hb1 : ‖bTrace U T v (m / NF.resDeg D v)‖ ≤ B_T + (eInv U T : ℝ) := by
            unfold bTrace
            calc ‖U.normFrobTrace T v (m / NF.resDeg D v) - (eInv U T : ℂ)‖
                ≤ ‖U.normFrobTrace T v (m / NF.resDeg D v)‖ + ‖(eInv U T : ℂ)‖ := norm_sub_le _ _
              _ ≤ B_T + (eInv U T : ℝ) := by rw [Complex.norm_natCast]; linarith [hBT_bd v _ hdiv_pos]
          have hb2 : ‖measBTrace G D hDL V v (m / NF.resDeg D v)‖ ≤
              (Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.fixedSub : ℝ) := by
            unfold measBTrace GlobalMeasGroup.measExpectedTrace GlobalMeasGroup.measFixedDim
            calc ‖G.expect _ _ - (Module.finrank ℂ V.fixedSub : ℂ)‖
                ≤ ‖G.expect _ _‖ + ‖(Module.finrank ℂ V.fixedSub : ℂ)‖ := norm_sub_le _ _
              _ ≤ (Module.finrank ℂ V.Space : ℝ) + (Module.finrank ℂ V.fixedSub : ℝ) := by
                  rw [Complex.norm_natCast]
                  exact add_le_add_left
                    (G.hexpect_norm_le _ _ _ (Nat.cast_nonneg _) fun ω =>
                      unitary_trace_norm_le_finrank (V.ρ ((G.frobElem D hDL v ω) ^ (m / NF.resDeg D v)))) _
          exact le_trans (norm_sub_le _ _) (add_le_add hb1 hb2)
      _ ≤ ∑ v ∈ NF.fiberOf D p, (NF.resDeg D v : ℝ) * B_tot :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ B_bad2 :=
          Finset.single_le_sum (f := fun q => ∑ v ∈ NF.fiberOf D q, (NF.resDeg D v : ℝ) * B_tot)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hp
  have h3' : ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn (repEulerLogPartial U T) F Filter.atTop halfPlaneHalf :=
    dirichlet_log_locally_uniform_of_prime_bound (NF.primes D) (bTrace U T) h1'
      ⟨B_T + (eInv U T : ℝ), by positivity, fun v j hj => by
        unfold bTrace
        calc ‖U.normFrobTrace T v j - (eInv U T : ℂ)‖
            ≤ ‖U.normFrobTrace T v j‖ + ‖(eInv U T : ℂ)‖ := norm_sub_le _ _
          _ ≤ B_T + (eInv U T : ℝ) := by
              rw [Complex.norm_natCast]
              linarith [hBT_bd v j (by omega)]⟩
      (NF.primes D).hpi_linear_bound
  exact ⟨lifts, orbits, L, hDL, G, V, hadm, hcoh, hL, hpoly, hfull, hfullSU2,
    hfixed_eq, htrace_pointwise, htrace_eq, h1', h2', h3'⟩

/-! ### Theorem 1.2 -/

theorem thm_1_2_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (T : U.Rep D) (hT : U.IsPureTensorSubquotient T) :
    U.IsSemisimple T ∧
    IsO_SqrtLog (primeSum U T) ∧
    IsO_SqrtLogSq (repWeightedPowerSum U T) ∧
    HasHolomorphicNonvanishingExtensionHalf
      (fun s => U.incompleteL T (s + (U.weight T : ℂ) / 2) /
        ((NF.primes D).zeta s) ^ (eInv U T)) := by
  have hss := (prop_5_2_proof U ext T hT).1
  rcases lem_6_1_proof U ext T hT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _, _⟩
  let badFiberT : Finset (NF.primes D).Prime := (U.badPrimesOfRep T).biUnion (NF.fiberOf D)
  have hbadT_mem : ∀ v : (NF.primes D).Prime, v ∈ badFiberT ↔ NF.lyingOver D v ∈ U.badPrimesOfRep T := by
    intro v; simp only [badFiberT, Finset.mem_biUnion, NF.hfiber]
    exact ⟨fun ⟨p, hp, hlv⟩ => hlv ▸ hp, fun hv => ⟨NF.lyingOver D v, hv, rfl⟩⟩
  let bOmit : (NF.primes D).Prime → ℕ → ℂ :=
    fun v j => if NF.lyingOver D v ∈ U.badPrimesOfRep T then 0 else bTrace U T v j
  have h1_omit : IsO_SqrtLog (fun x => ∑ v ∈ (NF.primes D).primesUpTo x, bOmit v 1) := by
    let C_badT : ℝ := ∑ v ∈ badFiberT, ‖bTrace U T v 1‖
    have hdiffT : IsO_SqrtLog (fun x =>
        (∑ v ∈ (NF.primes D).primesUpTo x, bOmit v 1) - primeSum U T x) := by
      refine isO_SqrtLog_of_bounded (C₀ := C_badT) (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x _ => ?_
      unfold primeSum
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not ((NF.primes D).primesUpTo x) (· ∈ badFiberT)]
      have hzero : (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => ¬ v ∈ badFiberT),
          (bOmit v 1 - bTrace U T v 1)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hng : NF.lyingOver D v ∉ U.badPrimesOfRep T := fun h =>
          (Finset.mem_filter.mp hv).2 ((hbadT_mem v).mpr h)
        simp [bOmit, hng]
      rw [hzero, add_zero]
      calc ‖∑ v ∈ ((NF.primes D).primesUpTo x).filter (· ∈ badFiberT), (bOmit v 1 - bTrace U T v 1)‖
          ≤ ∑ v ∈ ((NF.primes D).primesUpTo x).filter (· ∈ badFiberT), ‖bOmit v 1 - bTrace U T v 1‖ :=
            norm_sum_le _ _
        _ = ∑ v ∈ ((NF.primes D).primesUpTo x).filter (· ∈ badFiberT), ‖bTrace U T v 1‖ := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hmem : NF.lyingOver D v ∈ U.badPrimesOfRep T :=
              (hbadT_mem v).mp (Finset.mem_filter.mp hv).2
            simp [bOmit, hmem]
        _ ≤ C_badT := Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun _ _ _ => norm_nonneg _)
    have heq : (fun x => ∑ v ∈ (NF.primes D).primesUpTo x, bOmit v 1) =
        fun x => primeSum U T x + ((∑ v ∈ (NF.primes D).primesUpTo x, bOmit v 1) - primeSum U T x) := by
      funext x; ring
    rw [heq]
    exact isO_SqrtLog_add h1 hdiffT
  rcases U.hnormFrobTrace_bounded T hT with ⟨B_T, hBT_pos, hBT_bd⟩
  rcases dirichlet_log_locally_uniform_of_prime_bound (NF.primes D) bOmit h1_omit
      ⟨B_T + (eInv U T : ℝ), by positivity, fun v j hj => by
        by_cases hmem : NF.lyingOver D v ∈ U.badPrimesOfRep T
        · simp only [bOmit, hmem, ↓reduceIte, norm_zero]; positivity
        · simp only [bOmit, hmem, ↓reduceIte]
          unfold bTrace
          calc ‖U.normFrobTrace T v j - (eInv U T : ℂ)‖
              ≤ ‖U.normFrobTrace T v j‖ + ‖(eInv U T : ℂ)‖ := norm_sub_le _ _
            _ ≤ B_T + (eInv U T : ℝ) := by rw [Complex.norm_natCast]; linarith [hBT_bd v j (by omega)]⟩
      (NF.primes D).hpi_linear_bound with ⟨F, hF⟩
  have hholo : ∀ N, DifferentiableOn ℂ (eulerLogPartialOf (NF.primes D) bOmit N) halfPlaneHalf :=
    fun N => euler_log_partial_holomorphic (NF.primes D) bOmit N
  have hexp := holomorphic_nonvanishing_exp_of_locally_uniform
    (eulerLogPartialOf (NF.primes D) bOmit) F hholo hF
  have hadj := finiteEulerAdj_holomorphic_unit (NF.primes D) badFiberT (eInv U T)
  refine ⟨hss, h1, h2, fun s => Complex.exp (F s) * (finiteEulerAdj (NF.primes D) badFiberT (eInv U T) s)⁻¹,
    hexp.1.mul (hadj.1.inv hadj.2),
    fun s hs => mul_ne_zero (hexp.2 s hs) (inv_ne_zero (hadj.2 s hs)),
    fun s hs => U.heuler_eq_on_one T hT F hF s hs⟩

/-! ### Theorem 1.3 -/

/-- Helper: given any `HomogeneousCompactSummand` `S` on `J`'s single ambient group `J.G` and any
finite `Delta`-representation `χ : FDRep ℂ J.Delta`:
1. Extends `S.W` from `J.C`-stable to **`J.G`-stable** via `compact_subrep_extends_to_global`,
2. Constructs the tensor representation `S.W ⊗[ℂ] χ` of `J.G` of the SAME weight `S.weight`,
3. Proves Zariski density of `J.C` in `J.K_ker` on `S.W ⊗[ℂ] χ` using `J.hprojDelta_surj` + `S.hC0_vec_dense`,
4. Proves its character on `J.C` equals `S.charFn c * χ.character (J.projDelta c)` via `LinearMap.trace_tensorProduct'`,
5. Proves `dim (S.W ⊗ χ)^C = eInv U T` for BOTH even weights (`even_weight_compact_fixed_eq_global`)
   and odd weights (`compact_odd_weight_fixed_zero`, using `d(-1) ∈ K_ker` from `J.hχ_ker_iff`),
6. Applies `thm_1_2_proof` to obtain the `O(√x log(2x))` prime bound! -/
private lemma summand_twist_estimate {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) {D : NF.Field} (J : JointSatoTateData U D)
    (S : HomogeneousCompactSummand J.K_ker J.C J.d J.projDeltaG J.IsDefiningTensorWord)
    (χ : FDRep ℂ J.Delta) :
    IsO_SqrtLog (fun x =>
      (∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * χ.character (J.frobLabel v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => S.charFn y * χ.character (J.projDelta y))) := by
  classical
  have hC_sub_dense_full : ∀ W' : Submodule ℂ S.WordSpace,
      (∀ c : J.C, ∀ v ∈ W', S.ρWord c.1 v ∈ W') →
      (∀ k : J.K_ker, ∀ v ∈ W', S.ρWord k.1 v ∈ W') := by
    intro W' hW'C k v hv
    rcases J.hprojDelta_surj (J.projDeltaG k.1) with ⟨c₀, hc₀⟩
    have hk0_mem : c₀.1⁻¹ * k.1 ∈ J.K_ker :=
      J.K_ker.mul_mem (J.K_ker.inv_mem (J.hC_le c₀.2)) k.2
    have hk0_ker : J.projDeltaG (c₀.1⁻¹ * k.1) = 1 := by
      rw [map_mul, map_inv]
      have hc₀' : J.projDeltaG c₀.1 = J.projDeltaG k.1 := hc₀
      rw [hc₀', inv_mul_cancel]
    have hK0_stab := S.hC0_sub_dense W' (fun c _ u hu => hW'C c u hu) ⟨c₀.1⁻¹ * k.1, hk0_mem⟩ hk0_ker v hv
    have hk_eq : k.1 = c₀.1 * (c₀.1⁻¹ * k.1) := by group
    rw [hk_eq, map_mul]
    exact hW'C c₀ _ hK0_stab
  have hW_G_stable : ∀ g : J.G, ∀ v ∈ S.W, S.ρWord g v ∈ S.W :=
    compact_subrep_extends_to_global J.K_ker J.C J.d J.hG_gen S.ρWord S.weight
      S.hd_act hC_sub_dense_full S.W S.hW_C_stable
  let ρW : J.G →* (S.W →ₗ[ℂ] S.W) := restrictSubmoduleRep S.ρWord S.W hW_G_stable
  let ρWχ : J.G →* ((S.W ⊗[ℂ] χ) →ₗ[ℂ] (S.W ⊗[ℂ] χ)) := tensorFiniteRep J.projDeltaG ρW χ
  let ρAmb : J.G →* ((S.WordSpace ⊗[ℂ] χ) →ₗ[ℂ] (S.WordSpace ⊗[ℂ] χ)) :=
    tensorFiniteRep J.projDeltaG S.ρWord χ
  have hAmb_word : J.IsDefiningTensorWord (S.WordSpace ⊗[ℂ] χ) ρAmb S.weight :=
    J.htensor_finite_word S.hWord χ
  have hd_act_Amb : ∀ (z : ℂˣ) (t : S.WordSpace ⊗[ℂ] χ),
      ρAmb (J.d z) t = ((z : ℂ) ^ S.weight) • t := by
    intro z t
    have hχ1 : χ.ρ (J.projDeltaG (J.d z)) = LinearMap.id := by
      rw [J.hprojDeltaG_d z, map_one]; rfl
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change TensorProduct.map (S.ρWord (J.d z)) (χ.ρ (J.projDeltaG (J.d z))) (x ⊗ₜ[ℂ] y) = _
      rw [TensorProduct.map_tmul, S.hd_act z x, hχ1, LinearMap.id_apply, TensorProduct.smul_tmul']
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add]
  let emb : (S.W ⊗[ℂ] χ) →ₗ[ℂ] (S.WordSpace ⊗[ℂ] χ) :=
    TensorProduct.map S.W.subtype LinearMap.id
  have hemb_inj : Function.Injective emb := by
    rcases Submodule.exists_isCompl S.W with ⟨W', hcomp⟩
    let retr : (S.WordSpace ⊗[ℂ] χ) →ₗ[ℂ] (S.W ⊗[ℂ] χ) :=
      TensorProduct.map (Submodule.projectionOnto S.W W' hcomp) LinearMap.id
    have hleft : ∀ t : S.W ⊗[ℂ] χ, retr (emb t) = t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [emb, retr, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
        rw [Submodule.projectionOnto_apply_left hcomp x]
      | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    exact Function.LeftInverse.injective hleft
  have hemb_eqv : ∀ (g : J.G) (t : S.W ⊗[ℂ] χ), emb (ρWχ g t) = ρAmb g (emb t) := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp [emb, ρWχ, ρAmb, ρW, tensorFiniteRep, restrictSubmoduleRep, TensorProduct.map_tmul]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  let W_sub : Submodule ℂ (S.WordSpace ⊗[ℂ] χ) := LinearMap.range emb
  have hW_sub_G : ∀ g : J.G, ∀ v ∈ W_sub, ρAmb g v ∈ W_sub := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨ρWχ g t, hemb_eqv g t⟩
  let ρSub : J.G →* (W_sub →ₗ[ℂ] W_sub) := restrictSubmoduleRep ρAmb W_sub hW_sub_G
  let eWχ : (S.W ⊗[ℂ] χ) ≃ₗ[ℂ] W_sub := LinearEquiv.ofInjective emb hemb_inj
  have heWχ_eqv : ∀ (g : J.G) (t : S.W ⊗[ℂ] χ), eWχ (ρWχ g t) = ρSub g (eWχ t) := by
    intro g t
    apply Subtype.ext
    exact hemb_eqv g t
  have hd_act_Sub : ∀ (z : ℂˣ) (t : W_sub), ρSub (J.d z) t = ((z : ℂ) ^ S.weight) • t :=
    fun z t => Subtype.ext (hd_act_Amb z t.1)
  have hC_vec_dense_Wχ : ∀ t : S.W ⊗[ℂ] χ,
      (∀ c : J.C, ρWχ c.1 t = t) ↔ (∀ k : J.K_ker, ρWχ k.1 t = t) := by
    intro t
    refine ⟨fun hC k => ?_, fun hK c => hK ⟨c.1, J.hC_le c.2⟩⟩
    rcases J.hprojDelta_surj (J.projDeltaG k.1) with ⟨c₀, hc₀⟩
    have hk0_mem : c₀.1⁻¹ * k.1 ∈ J.K_ker :=
      J.K_ker.mul_mem (J.K_ker.inv_mem (J.hC_le c₀.2)) k.2
    have hk0_ker : J.projDeltaG (c₀.1⁻¹ * k.1) = 1 := by
      rw [map_mul, map_inv]
      have hc₀' : J.projDeltaG c₀.1 = J.projDeltaG k.1 := hc₀
      rw [hc₀', inv_mul_cancel]
    have hk0_fix : ρWχ (c₀.1⁻¹ * k.1) t = t := by
      let b := Module.Basis.ofVectorSpace ℂ χ
      let ι := Module.Basis.ofVectorSpaceIndex ℂ χ
      let coord : ι → (χ →ₗ[ℂ] ℂ) := fun i => (Finsupp.lapply i).comp b.repr.toLinearMap
      let proj : ι → ((S.W ⊗[ℂ] χ) →ₗ[ℂ] S.W) := fun i =>
        (TensorProduct.rid ℂ S.W).toLinearMap.comp (TensorProduct.map LinearMap.id (coord i))
      have hproj_tmul : ∀ (i : ι) (x : S.W) (y : χ), proj i (x ⊗ₜ[ℂ] y) = (b.repr y i) • x := by
        intro i x y; simp [proj, coord, TensorProduct.rid_tmul]
      have hproj_comm : ∀ (i : ι) (g : J.G) (u : S.W ⊗[ℂ] χ),
          J.projDeltaG g = 1 → proj i (ρWχ g u) = ρW g (proj i u) := by
        intro i g u hg1
        have hχ1 : χ.ρ (J.projDeltaG g) = LinearMap.id := by rw [hg1, map_one]; rfl
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
          change proj i (TensorProduct.map (ρW g) (χ.ρ (J.projDeltaG g)) (x ⊗ₜ[ℂ] y)) = _
          rw [TensorProduct.map_tmul, hχ1, LinearMap.id_apply, hproj_tmul, hproj_tmul, map_smul]
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      have hcoord_fix : ∀ i : ι, ρW (c₀.1⁻¹ * k.1) (proj i t) = proj i t := by
        intro i
        apply Subtype.ext
        exact S.hC0_vec_dense (proj i t).1 (fun c hc1 => by
          have h1 := congrArg Subtype.val (hproj_comm i c.1 t hc1)
          rw [hC c] at h1
          exact h1.symm) ⟨c₀.1⁻¹ * k.1, hk0_mem⟩ hk0_ker
      have hreconstruct : ∀ u : S.W ⊗[ℂ] χ,
          ∃ s : Finset ι, (∀ i ∉ s, proj i u = 0) ∧ u = ∑ i ∈ s, (proj i u) ⊗ₜ[ℂ] b i := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
          refine ⟨(b.repr y).support, ?_, ?_⟩
          · intro i hi; rw [hproj_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
          · have hy : ∑ i ∈ (b.repr y).support, (b.repr y i) • b i = y := by
              have hlin := b.linearCombination_repr y
              rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
              exact hlin
            conv_lhs => rw [← hy]
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hproj_tmul, TensorProduct.smul_tmul]
        | add u₁ u₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨s₁, hs₁, hu₁⟩
          rcases ih₂ with ⟨s₂, hs₂, hu₂⟩
          refine ⟨s₁ ∪ s₂, ?_, ?_⟩
          · intro i hi
            rw [Finset.mem_union, not_or] at hi
            rw [map_add, hs₁ i hi.1, hs₂ i hi.2, add_zero]
          · have h1' : u₁ = ∑ i ∈ s₁ ∪ s₂, (proj i u₁) ⊗ₜ[ℂ] b i := by
              conv_lhs => rw [hu₁]
              refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
              rw [hs₁ i hi, TensorProduct.zero_tmul]
            have h2' : u₂ = ∑ i ∈ s₁ ∪ s₂, (proj i u₂) ⊗ₜ[ℂ] b i := by
              conv_lhs => rw [hu₂]
              refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
              rw [hs₂ i hi, TensorProduct.zero_tmul]
            conv_lhs => rw [h1', h2']
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_add, TensorProduct.add_tmul]
      rcases hreconstruct t with ⟨s, _, ht_eq⟩
      conv_lhs => rw [ht_eq]
      rw [map_sum]
      conv_rhs => rw [ht_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change TensorProduct.map (ρW (c₀.1⁻¹ * k.1)) (χ.ρ (J.projDeltaG (c₀.1⁻¹ * k.1)))
          ((proj i t) ⊗ₜ[ℂ] b i) = (proj i t) ⊗ₜ[ℂ] b i
      have hχ1 : χ.ρ (J.projDeltaG (c₀.1⁻¹ * k.1)) = LinearMap.id := by rw [hk0_ker, map_one]; rfl
      rw [TensorProduct.map_tmul, hcoord_fix i, hχ1, LinearMap.id_apply]
    have hk_eq : k.1 = c₀.1 * (c₀.1⁻¹ * k.1) := by group
    rw [hk_eq, map_mul]
    change ρWχ c₀.1 (ρWχ (c₀.1⁻¹ * k.1) t) = t
    rw [hk0_fix, hC c₀]
  have hC_vec_dense_Sub : ∀ u : W_sub,
      (∀ c : J.C, ρSub c.1 u = u) ↔ (∀ k : J.K_ker, ρSub k.1 u = u) := by
    intro u
    have hu : u = eWχ (eWχ.symm u) := (eWχ.apply_symm_apply u).symm
    have hfix_iff : ∀ g : J.G, ρSub g u = u ↔ ρWχ g (eWχ.symm u) = eWχ.symm u := by
      intro g
      conv_lhs => rw [hu, ← heWχ_eqv g (eWχ.symm u)]
      exact eWχ.injective.eq_iff
    simp_rw [hfix_iff]
    exact hC_vec_dense_Wχ (eWχ.symm u)
  rcases J.realizeGSubrep (S.WordSpace ⊗[ℂ] χ) ρAmb S.weight hAmb_word hd_act_Amb
      W_sub hW_sub_G hC_vec_dense_Sub with
    ⟨T, hT_pure, hT_wt, hT_twist, ⟨C₀, hC₀, hT_tr⟩, hT_haar⟩
  have htr_prod : ∀ c : J.C,
      LinearMap.trace ℂ W_sub (ρSub c.1) = S.charFn c * χ.character (J.projDelta c) := by
    intro c
    have hconj : ρSub c.1 = eWχ.toLinearMap ∘ₗ ρWχ c.1 ∘ₗ eWχ.symm.toLinearMap := by
      apply LinearMap.ext; intro u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [heWχ_eqv c.1 (eWχ.symm u), eWχ.apply_symm_apply]
    rw [hconj]
    change LinearMap.trace ℂ W_sub (eWχ.conj (ρWχ c.1)) = _
    rw [LinearMap.trace_conj']
    change LinearMap.trace ℂ (S.W ⊗[ℂ] χ) (TensorProduct.map (ρW c.1) (χ.ρ (J.projDeltaG c.1))) = _
    rw [LinearMap.trace_tensorProduct']
    rfl
  have hfin_eq : Module.finrank ℂ (fixedSubmodule (fun c : J.C => ρSub c.1)) = eInv U T := by
    unfold eInv
    rw [hT_wt]
    by_cases he : Even S.weight
    · simp only [he, ↓reduceIte]
      rcases he with ⟨m, hm⟩
      have hw : S.weight = 2 * m := by omega
      have heqv : fixedSubmodule (fun c : J.C => ρSub c.1) =
          fixedSubmodule (fun g : J.G => ((J.χ_cyc g : ℂ) ^ (-m)) • ρSub g) := by
        ext t
        exact even_weight_compact_fixed_eq_global J.K_ker J.C J.hC_le J.d J.hG_gen
          J.χ_cyc (fun k => (J.hχ_ker_iff k.1).mp k.2) J.hχ_d ρSub m
          (fun z u => by rw [hd_act_Sub z u, hw]) hC_vec_dense_Sub t
      rw [heqv, hT_twist m hw]
    · simp only [he, ↓reduceIte]
      have hbot : fixedSubmodule (fun c : J.C => ρSub c.1) = ⊥ := by
        ext t
        simp only [fixedSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, IsGroupFixed, Submodule.mem_bot]
        exact ⟨fun hfix => compact_odd_weight_fixed_zero J.K_ker J.C J.d J.χ_cyc
          J.hχ_ker_iff J.hχ_d ρSub S.weight he hd_act_Sub hC_vec_dense_Sub t hfix,
          fun ht => by subst ht; intro c; simp⟩
      rw [hbot, finrank_bot]
  have hdiff : IsO_SqrtLog (fun x =>
      (∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * χ.character (J.frobLabel v)) -
      (∑ v ∈ (NF.primes D).primesUpTo x, U.normFrobTrace T v 1)) := by
    refine isO_SqrtLog_of_bounded hC₀ fun x hx => ?_
    have h1 : ‖(∑ v ∈ (NF.primes D).primesUpTo x, LinearMap.trace ℂ W_sub (ρSub (J.kAt v).1)) -
        (∑ v ∈ (NF.primes D).primesUpTo x, U.normFrobTrace T v 1)‖ ≤ C₀ := hT_tr x hx
    simpa only [htr_prod, JointSatoTateData.frobLabel] using h1
  have h12 := (thm_1_2_proof U ext T hT_pure).2.1
  have htot := isO_SqrtLog_add hdiff h12
  have hhaar_eq : J.haarInt (fun y => S.charFn y * χ.character (J.projDelta y)) = (eInv U T : ℂ) := by
    have hfun : (fun y : J.C => S.charFn y * χ.character (J.projDelta y)) =
        fun c : J.C => LinearMap.trace ℂ W_sub (ρSub c.1) :=
      funext fun c => (htr_prod c).symm
    rw [hfun, hT_haar, hfin_eq]
  have heq : (fun x =>
      (∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * χ.character (J.frobLabel v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => S.charFn y * χ.character (J.projDelta y))) =
      fun x =>
        ((∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * χ.character (J.frobLabel v)) -
         (∑ v ∈ (NF.primes D).primesUpTo x, U.normFrobTrace T v 1)) +
        primeSum U T x := by
    funext x
    rw [hhaar_eq]
    unfold primeSum bTrace PrimeData.piCount
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp
  rw [heq]
  exact htot

/-- Helper: filtered `O(√x log(2x))` estimate for ANY single `HomogeneousCompactSummand` `S` on `J`. -/
private lemma filtered_summand_estimate {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) {D : NF.Field} (J : JointSatoTateData U D)
    (S : HomogeneousCompactSummand J.K_ker J.C J.d J.projDeltaG J.IsDefiningTensorWord) :
    IsO_SqrtLog (fun x =>
      (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), S.charFn (J.kAt v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * S.charFn y)) := by
  rcases finite_group_conj_indicator_char_expansion J.B J.hB_conj with
    ⟨n, c, V, _, h1B_eq, _⟩
  have hsum_rw : ∀ x : ℝ,
      (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), S.charFn (J.kAt v)) =
      ∑ k : Fin n, c k *
        ∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * (V k).character (J.frobLabel v) := by
    intro x
    rw [Finset.sum_filter]
    have hpt : ∀ v, (if J.frobLabel v ∈ J.B then S.charFn (J.kAt v) else 0) =
        ∑ k : Fin n, c k * (S.charFn (J.kAt v) * (V k).character (J.frobLabel v)) := by
      intro v
      have h1 := h1B_eq (J.frobLabel v)
      calc (if J.frobLabel v ∈ J.B then S.charFn (J.kAt v) else 0)
          = (if J.frobLabel v ∈ J.B then (1 : ℂ) else 0) * S.charFn (J.kAt v) := by split_ifs <;> simp
        _ = (∑ k : Fin n, c k * (V k).character (J.frobLabel v)) * S.charFn (J.kAt v) := by rw [h1]
        _ = ∑ k : Fin n, c k * (S.charFn (J.kAt v) * (V k).character (J.frobLabel v)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
  have hhaar_rw : J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * S.charFn y) =
      ∑ k : Fin n, c k * J.haarInt (fun y => S.charFn y * (V k).character (J.projDelta y)) := by
    have hfun : (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * S.charFn y) =
        fun y => ∑ k : Fin n, c k * (S.charFn y * (V k).character (J.projDelta y)) := by
      funext y
      rw [h1B_eq (J.projDelta y), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfun]
    exact J.hhaar_sum Finset.univ c (fun k y => S.charFn y * (V k).character (J.projDelta y))
  have heq : (fun x =>
      (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), S.charFn (J.kAt v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * S.charFn y)) =
      fun x => ∑ k : Fin n, c k *
        ((∑ v ∈ (NF.primes D).primesUpTo x, S.charFn (J.kAt v) * (V k).character (J.frobLabel v)) -
          ((NF.primes D).piCount x : ℂ) *
            J.haarInt (fun y => S.charFn y * (V k).character (J.projDelta y))) := by
    funext x
    rw [hsum_rw x, hhaar_rw, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact isO_SqrtLog_finset_sum Finset.univ _ fun k _ =>
    isO_SqrtLog_const_mul (c k) (summand_twist_estimate U ext J S (V k))

/-- Helper: filtered `O(√x log(2x))` estimate for ANY finite `ℂ`-linear combination of
`HomogeneousCompactSummand` characters on `J`. -/
private lemma filtered_lincomb_estimate {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U) {D : NF.Field} (J : JointSatoTateData U D)
    (m : ℕ) (a : Fin m → ℂ)
    (S : Fin m → HomogeneousCompactSummand J.K_ker J.C J.d J.projDeltaG J.IsDefiningTensorWord) :
    IsO_SqrtLog (fun x =>
      (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
        ∑ r : Fin m, a r * (S r).charFn (J.kAt v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
          ∑ r : Fin m, a r * (S r).charFn y)) := by
  have hg_haar : J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
        ∑ r : Fin m, a r * (S r).charFn y) =
      ∑ r : Fin m, a r *
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * (S r).charFn y) := by
    have hfn : (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
          ∑ r : Fin m, a r * (S r).charFn y) =
        fun y => ∑ r : Fin m, a r *
          ((if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * (S r).charFn y) := by
      funext y; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hfn]
    exact J.hhaar_sum Finset.univ a (fun r y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * (S r).charFn y)
  have hsum_eq : ∀ x,
      (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
        ∑ r : Fin m, a r * (S r).charFn (J.kAt v)) -
      ((NF.primes D).piCount x : ℂ) *
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
          ∑ r : Fin m, a r * (S r).charFn y) =
      ∑ r : Fin m, a r *
        ((∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
          (S r).charFn (J.kAt v)) -
          ((NF.primes D).piCount x : ℂ) *
            J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * (S r).charFn y)) := by
    intro x
    rw [hg_haar, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; ring
  simp_rw [hsum_eq]
  exact isO_SqrtLog_finset_sum Finset.univ _ fun r _ =>
    isO_SqrtLog_const_mul (a r) (filtered_summand_estimate U ext J (S r))

/-- The trivial 1-dimensional weight-0 `HomogeneousCompactSummand` with character identically `1`. -/
private def trivCompactSummand {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) :
    HomogeneousCompactSummand J.K_ker J.C J.d J.projDeltaG J.IsDefiningTensorWord where
  weight := 0
  WordSpace := ℂ
  ρWord := 1
  hWord := J.htriv_word
  hd_act := fun _ _ => by simp
  hC0_sub_dense := fun _ _ _ _ _ hv => hv
  hC0_vec_dense := fun _ _ _ _ => rfl
  W := ⊤
  hW_C_stable := fun _ _ _ => trivial

private lemma trivCompactSummand_charFn {NF : NumberFieldSystem} {U : ArithmeticUniverse NF}
    {D : NF.Field} (J : JointSatoTateData U D) (c : J.C) :
    (trivCompactSummand J).charFn c = 1 := by
  unfold HomogeneousCompactSummand.charFn
  have hlin : (trivCompactSummand J).ρC c = LinearMap.id := by
    ext x; rfl
  rw [hlin, LinearMap.trace_id]
  change (Module.finrank ℂ (⊤ : Submodule ℂ ℂ) : ℂ) = 1
  rw [finrank_top, Module.finrank_self, Nat.cast_one]

theorem thm_1_3_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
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
  have hrep_est : ∀ W : FinUnitaryRep J.C,
      IsO_SqrtLog (fun x => J.sumRepB W x - ((NF.primes D).piCount x : ℂ) * J.haarIntegralRepB W) := by
    intro W
    rcases J.hexact_rep_decomp W with ⟨m, S, hW_eq⟩
    have hsum_rw : (fun x => J.sumRepB W x - ((NF.primes D).piCount x : ℂ) * J.haarIntegralRepB W) =
        fun x =>
          (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
            ∑ r : Fin m, (1 : ℂ) * (S r).charFn (J.kAt v)) -
          ((NF.primes D).piCount x : ℂ) *
            J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
              ∑ r : Fin m, (1 : ℂ) * (S r).charFn y) := by
      funext x
      have hchar : ∀ c : J.C, J.repChar W c = ∑ r : Fin m, (1 : ℂ) * (S r).charFn c := fun c => by
        simp only [one_mul]; exact hW_eq c
      simp only [JointSatoTateData.sumRepB, JointSatoTateData.haarIntegralRepB, hchar]
    rw [hsum_rw]
    exact filtered_lincomb_estimate U ext J m (fun _ => 1) S
  -- Derive `1_B` prime count estimate AUTOMATICALLY from `trivCompactSummand J`!
  have hone_est : IsO_SqrtLog (fun x => (J.sumOneB x : ℂ) - ((NF.primes D).piCount x : ℂ) * (J.haarMeasureB : ℂ)) := by
    have htriv_est := filtered_summand_estimate U ext J (trivCompactSummand J)
    -- Show `J.haarInt (1_B * 1) = (J.B.card : ℂ) / (Fintype.card J.Delta : ℂ) = J.haarMeasureB`!
    rcases finite_group_conj_indicator_char_expansion J.B J.hB_conj with
      ⟨n, c, V, _, h1B_eq, h1B_inv⟩
    have hhaar_1B : J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
          (trivCompactSummand J).charFn y) = (J.haarMeasureB : ℂ) := by
      have hfn : (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
            (trivCompactSummand J).charFn y) =
          fun y => ∑ k : Fin n, c k * (V k).character (J.projDelta y) := by
        funext y
        rw [trivCompactSummand_charFn J y, mul_one, h1B_eq (J.projDelta y)]
      rw [hfn, J.hhaar_sum Finset.univ c (fun k y => (V k).character (J.projDelta y))]
      unfold JointSatoTateData.haarMeasureB
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ← h1B_inv]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      let ρAmbk : J.G →* ((ℂ ⊗[ℂ] (V k)) →ₗ[ℂ] (ℂ ⊗[ℂ] (V k))) :=
        tensorFiniteRep J.projDeltaG (1 : J.G →* (ℂ →ₗ[ℂ] ℂ)) (V k)
      have hAmbk_word : J.IsDefiningTensorWord (ℂ ⊗[ℂ] (V k)) ρAmbk 0 :=
        J.htensor_finite_word J.htriv_word (V k)
      have hd_act_Ambk : ∀ (z : ℂˣ) (t : ℂ ⊗[ℂ] (V k)), ρAmbk (J.d z) t = ((z : ℂ) ^ (0 : ℤ)) • t := by
        intro z t
        rw [zpow_zero, one_smul]
        have hχ1 : (V k).ρ (J.projDeltaG (J.d z)) = LinearMap.id := by
          rw [J.hprojDeltaG_d z, map_one]; rfl
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          change TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) ((V k).ρ (J.projDeltaG (J.d z))) (x ⊗ₜ[ℂ] y) = _
          rw [TensorProduct.map_tmul, hχ1, LinearMap.id_apply]; rfl
        | add t₁ t₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
      let ρTopk := restrictSubmoduleRep ρAmbk ⊤ (fun _ _ _ => trivial)
      let eTopk : (V k) ≃ₗ[ℂ] (⊤ : Submodule ℂ (ℂ ⊗[ℂ] (V k))) :=
        (TensorProduct.lid ℂ (V k)).symm.trans Submodule.topEquiv.symm
      have heTopk_eqv : ∀ (g : J.G) (v : V k),
          eTopk ((V k).ρ (J.projDeltaG g) v) = ρTopk g (eTopk v) := by
        intro g v
        apply Subtype.ext
        change (1 : ℂ) ⊗ₜ[ℂ] ((V k).ρ (J.projDeltaG g) v) =
          TensorProduct.map (1 : ℂ →ₗ[ℂ] ℂ) ((V k).ρ (J.projDeltaG g)) ((1 : ℂ) ⊗ₜ[ℂ] v)
        rw [TensorProduct.map_tmul]; rfl
      have hdenseTopk : ∀ u : (⊤ : Submodule ℂ (ℂ ⊗[ℂ] (V k))),
          (∀ c : J.C, ρTopk c.1 u = u) ↔ (∀ g : J.K_ker, ρTopk g.1 u = u) := by
        intro u
        refine ⟨fun hC g => ?_, fun hK c => hK ⟨c.1, J.hC_le c.2⟩⟩
        rcases J.hprojDelta_surj (J.projDeltaG g.1) with ⟨c₀, hc₀⟩
        have hc₀' : J.projDeltaG c₀.1 = J.projDeltaG g.1 := hc₀
        have hu : u = eTopk (eTopk.symm u) := (eTopk.apply_symm_apply u).symm
        conv_lhs => rw [hu, ← heTopk_eqv g.1 (eTopk.symm u), ← hc₀', heTopk_eqv c₀.1 (eTopk.symm u), ← hu]
        exact hC c₀
      rcases J.realizeGSubrep (ℂ ⊗[ℂ] (V k)) ρAmbk 0 hAmbk_word hd_act_Ambk
          ⊤ (fun _ _ _ => trivial) hdenseTopk with
        ⟨_, _, _, _, _, hhaar_k⟩
      have hch_k : (fun y : J.C => (V k).character (J.projDelta y)) =
          fun y : J.C => LinearMap.trace ℂ (⊤ : Submodule ℂ (ℂ ⊗[ℂ] (V k))) (ρTopk y.1) := by
        funext y
        have hconj : ρTopk y.1 = eTopk.toLinearMap ∘ₗ (V k).ρ (J.projDeltaG y.1) ∘ₗ eTopk.symm.toLinearMap := by
          apply LinearMap.ext; intro u
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [heTopk_eqv y.1 (eTopk.symm u), eTopk.apply_symm_apply]
        rw [hconj]
        change _ = LinearMap.trace ℂ (⊤ : Submodule ℂ (ℂ ⊗[ℂ] (V k)))
          (eTopk.conj ((V k).ρ (J.projDeltaG y.1)))
        rw [LinearMap.trace_conj']
        rfl
      rw [hch_k, hhaar_k]
      congr 1
      let eqInv : Representation.invariants (V k).ρ ≃ₗ[ℂ]
          fixedSubmodule (fun c : J.C => ρTopk c.1) :=
        { toFun := fun v => ⟨eTopk v.1, fun c => by
            rw [← heTopk_eqv c.1 v.1]
            change eTopk ((V k).ρ (J.projDelta c) v.1) = eTopk v.1
            rw [v.2 (J.projDelta c)]⟩
          invFun := fun u => ⟨eTopk.symm u.1, fun δ => by
            rcases J.hprojDelta_surj δ with ⟨c, rfl⟩
            apply eTopk.injective
            change eTopk ((V k).ρ (J.projDeltaG c.1) (eTopk.symm u.1)) = eTopk (eTopk.symm u.1)
            rw [heTopk_eqv c.1 (eTopk.symm u.1), eTopk.apply_symm_apply, u.2 c]⟩
          left_inv := fun v => Subtype.ext (eTopk.symm_apply_apply v.1)
          right_inv := fun u => Subtype.ext (eTopk.apply_symm_apply u.1)
          map_add' := fun x y => Subtype.ext (eTopk.map_add x.1 y.1)
          map_smul' := fun a x => Subtype.ext (eTopk.map_smul a x.1) }
      exact (LinearEquiv.finrank_eq eqInv).symm
    have hfun_eq : (fun x => (J.sumOneB x : ℂ) - ((NF.primes D).piCount x : ℂ) * (J.haarMeasureB : ℂ)) =
        fun x => (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
            (trivCompactSummand J).charFn (J.kAt v)) -
          ((NF.primes D).piCount x : ℂ) *
            J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) *
              (trivCompactSummand J).charFn y) := by
      funext x
      rw [hhaar_1B]
      congr 1
      unfold JointSatoTateData.sumOneB
      simp_rw [trivCompactSummand_charFn J]
      simp
    rw [hfun_eq]
    exact htriv_est
  refine ⟨hrep_est, fun hBne W => ?_, fun hBne f hf_cont hf_conj => ?_⟩
  · have hmeas_pos : 0 < J.haarMeasureB := by
      unfold JointSatoTateData.haarMeasureB
      exact div_pos (Nat.cast_pos.mpr hBne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    exact conditional_haar_limit {
      piX := (NF.primes D).piCount, sumPsiB := J.sumRepB W, sumOneB := J.sumOneB,
      haarPsiB := J.haarIntegralRepB W, haarOneB := J.haarMeasureB,
      hhaarOneB_pos := hmeas_pos, hpi_pos := (NF.primes D).hpi_pos_eventually,
      herr_ratio := (NF.primes D).hpi_growth, herr_psi := hrep_est W, herr_one := hone_est
    }
  · have happrox := J.hdefining_char_dense f hf_cont hf_conj
    have hmeas_pos : 0 < J.haarMeasureB := by
      unfold JointSatoTateData.haarMeasureB
      exact div_pos (Nat.cast_pos.mpr hBne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hB_pos : ∀ᶠ x in Filter.atTop,
        0 < (((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B)).card := by
      have hpos_real := eventually_pos_of_haar_estimate
        (NF.primes D).piCount J.sumOneB J.haarMeasureB hmeas_pos
        (NF.primes D).hpi_pos_eventually (NF.primes D).hpi_growth hone_est
      filter_upwards [hpos_real] with x hx
      exact Nat.cast_pos.mp hx
    let μ : (J.C → ℂ) → ℂ := fun g =>
      J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * g y) /
        (J.haarMeasureB : ℂ)
    let 𝒜 : Set (J.C → ℂ) :=
      { g | ∃ (m : ℕ) (a : Fin m → ℂ)
          (S : Fin m → HomogeneousCompactSummand J.K_ker J.C J.d J.projDeltaG J.IsDefiningTensorWord),
          ∀ y, g y = ∑ r : Fin m, a r * (S r).charFn y }
    have h𝒜_tend : ∀ g ∈ 𝒜,
        Filter.Tendsto
          (fun x =>
            (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B),
              g (J.kAt v)) /
            ((((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B)).card : ℂ))
          Filter.atTop (nhds (μ g)) := by
      rintro g ⟨m, a, S, hg_eq⟩
      have hg_fun : g = fun y => ∑ r : Fin m, a r * (S r).charFn y := funext hg_eq
      have hg_est : IsO_SqrtLog (fun x =>
          (∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), g (J.kAt v)) -
          ((NF.primes D).piCount x : ℂ) *
            J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * g y)) := by
        rw [hg_fun]
        exact filtered_lincomb_estimate U ext J m a S
      have ht := conditional_haar_limit {
        piX := (NF.primes D).piCount
        sumPsiB := fun x => ∑ v ∈ ((NF.primes D).primesUpTo x).filter (fun v => J.frobLabel v ∈ J.B), g (J.kAt v)
        sumOneB := J.sumOneB
        haarPsiB := J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * g y)
        haarOneB := J.haarMeasureB
        hhaarOneB_pos := hmeas_pos
        hpi_pos := (NF.primes D).hpi_pos_eventually
        herr_ratio := (NF.primes D).hpi_growth
        herr_psi := hg_est
        herr_one := hone_est
      }
      simpa [JointSatoTateData.sumOneB, μ] using ht
    have hμ_lip : ∀ (g₁ g₂ : J.C → ℂ) (δ : ℝ), 0 ≤ δ → (∀ y, ‖g₁ y - g₂ y‖ ≤ δ) →
        ‖μ g₁ - μ g₂‖ ≤ δ := by
      intro g₁ g₂ δ hδ hbd
      change ‖J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * g₁ y) /
          (J.haarMeasureB : ℂ) -
        J.haarInt (fun y => (if J.projDelta y ∈ J.B then (1 : ℂ) else 0) * g₂ y) /
          (J.haarMeasureB : ℂ)‖ ≤ δ
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hmeas_pos.le,
        div_le_iff₀ hmeas_pos]
      exact J.hhaar_cond_lip g₁ g₂ δ hδ hbd
    have happrox' : ∀ ε > 0, ∃ g ∈ 𝒜, ∀ y : J.C, ‖f y - g y‖ ≤ ε := by
      intro ε hε
      rcases happrox ε hε with ⟨m, a, S, hbd⟩
      exact ⟨fun y => ∑ r : Fin m, a r * (S r).charFn y, ⟨m, a, S, fun _ => rfl⟩, hbd⟩
    have htarget := conditional_haar_continuous_limit (NF.primes D) J.frobLabel J.B J.kAt
      μ 𝒜 f hB_pos hμ_lip h𝒜_tend happrox'
    simpa [JointSatoTateData.sumOneB, μ] using htarget

/-! ### Theorem 1.1 -/

theorem thm_1_1_proof {NF : NumberFieldSystem} (U : ArithmeticUniverse NF)
    (ext : CitedAndRealizationInputs U)
    {D : NF.Field} (X : MixedProduct NF D) (j : ℕ) (_hj : j ≤ X.dim) :
    HasPoleOrderAt (U.incompleteL (U.cohomRep X j)) ((j : ℂ) + 1)
      (U.galoisFixedDim (U.cohomRep X j) (j : ℤ)) ∧
    U.galoisFixedDim (U.cohomRep X j) (j : ℤ) = U.cycleRank X j := by
  have h12 := (thm_1_2_proof U ext (U.cohomRep X j) (U.hcohomDeg_pure X (2 * j))).2.2.2
  have he : eInv U (U.cohomRep X j) = U.galoisFixedDim (U.cohomRep X j) (j : ℤ) := by
    unfold eInv
    rw [U.hcohomDeg_weight X (2 * j)]
    have heven : Even ((2 * j : ℕ) : ℤ) := ⟨(j : ℤ), by push_cast; ring⟩
    simp only [heven, ↓reduceIte]
    congr 1; omega
  have hshift : (U.weight (U.cohomRep X j) : ℂ) / 2 = (j : ℂ) := by
    rw [U.hcohomDeg_weight X (2 * j)]
    push_cast
    ring
  rw [he, hshift] at h12
  have hpole := pole_order_of_holomorphic_unit_mul_zeta_pow
    (NF.primes D) (U.incompleteL (U.cohomRep X j)) j (U.galoisFixedDim (U.cohomRep X j) (j : ℤ)) h12
  have h42 := (prop_4_2_proof U ext X j).2
  rw [U.hetale_eq_galois X j] at h42
  exact ⟨hpole, h42.symm⟩

end MixedSatoTate.Proofs
