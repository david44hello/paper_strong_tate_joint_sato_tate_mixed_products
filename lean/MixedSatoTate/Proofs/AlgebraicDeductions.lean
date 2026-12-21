-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
public import MixedSatoTate.Defs.AnalyticCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Pure-Mathlib proofs of additional internal deductions of the paper

This module proves four key internal algebraic, group-theoretic, and prime-reindexing deductions
directly from first principles in Mathlib (zero external inputs):
1. `hodge_group_product_splitting` (Section 4, Prop 4.2): a group `H` with subgroups `Z, D` acting
   via `π₁, π₂` (`D ⊆ ker π₁`, `Z ⊆ ker π₂`, `π₁(Z) = π₁(H)`, `π₂(D) = π₂(H)`) surjects onto
   `π₁(H) × π₂(H)` (removing the dihedral CM restriction).
2. `cocycle_kill_gives_hom` (Section 5, Lem 5.1 & Prop 5.2): cobounding a continuous invertible
   projective lift `L : Γ → GL_n(Ω)` by a continuous unit cochain `c : Γ → Ωˣ` yields a
   continuous invertible group homomorphism `g ↦ c g • L g` preserving `1`, multiplicativity,
   invertibility, and continuity.
3. `so3_diagonal_graph_self_normalizing` (Section 6, Lem 6.1): for any center-free group `G`
   (such as `SO(3)`) and any `φ ∈ Aut(G)`, the graph `{(g, φ g)}` is its own normalizer in
   `G × G`, ruling out shared diagonal `sl_2` ideals across distinct slots.
4. `orbit_induced_sum_reindex` (Section 3, Thm 3.1): exact bijective reindexing of the rational
   prime-power weighted sum `∑_{p^m ≤ x} (log p) ∑_{v ∣ p, f_v ∣ m} f_v b(v, m / f_v)` to the
   `D`-level weighted prime-power sum `weightedPowerSumOf PD b x` via `q_v = p^{f_v}` and
   `f_v log p = log q_v`.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

open MixedSatoTate

/-- **Section 4 (Proposition 4.2 — Hodge-group product splitting):**
If `H` has subgroups `Z` and `D` with homomorphisms `π₁ : H →* G₁` and `π₂ : H →* G₂` such that
`π₁` is trivial on `D`, `π₂` is trivial on `Z`, `π₁(Z) = π₁(H)`, and `π₂(D) = π₂(H)`, then
`h ↦ (π₁ h, π₂ h)` surjects onto `π₁(H) × π₂(H)`. -/
theorem hodge_group_product_splitting {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    (π₁ : H →* G₁) (π₂ : H →* G₂) (Z D : Subgroup H)
    (hD_triv : ∀ d ∈ D, π₁ d = 1) (hZ_triv : ∀ z ∈ Z, π₂ z = 1)
    (hZ_surj : ∀ h : H, ∃ z ∈ Z, π₁ z = π₁ h)
    (hD_surj : ∀ h : H, ∃ d ∈ D, π₂ d = π₂ h)
    (h₁ h₂ : H) :
    ∃ h : H, π₁ h = π₁ h₁ ∧ π₂ h = π₂ h₂ := by
  rcases hZ_surj h₁ with ⟨z, hz, hz1⟩
  rcases hD_surj h₂ with ⟨d, hd, hd2⟩
  refine ⟨z * d, ?_, ?_⟩
  · rw [map_mul, hD_triv d hd, mul_one, hz1]
  · rw [map_mul, hZ_triv z hz, one_mul, hd2]

/-- **Section 5 (Lemma 5.1 & Proposition 5.2 — continuous invertible 2-cocycle cobounding):**
Given a continuous invertible projective lift `L : Γ → Matrix (Fin n) (Fin n) Ω` (`∀ g, IsUnit (L g)`)
with scalar 2-cocycle defect `L (g * h) = ω g h • (L g * L h)` and a continuous unit cobounding
cochain `c : Γ → Ω` (`∀ g, IsUnit (c g)`, `c g * c h = c (g * h) * ω g h`, `c 1 • L 1 = 1`),
the corrected map `g ↦ c g • L g` preserves identity, is multiplicative, lands in invertible
matrices `GL_n(Ω)`, and is continuous. -/
theorem cocycle_kill_gives_hom {Γ Ω : Type*} {n : ℕ} [Group Γ] [TopologicalSpace Γ]
    [CommRing Ω] [TopologicalSpace Ω] [TopologicalSpace (Matrix (Fin n) (Fin n) Ω)]
    [ContinuousSMul Ω (Matrix (Fin n) (Fin n) Ω)]
    (L : Γ → Matrix (Fin n) (Fin n) Ω) (ω : Γ → Γ → Ω) (c : Γ → Ω)
    (hL_unit : ∀ g, IsUnit (L g))
    (hc_unit : ∀ g, IsUnit (c g))
    (hL_cont : Continuous L)
    (hc_cont : Continuous c)
    (h1 : c 1 • L 1 = 1)
    (hdefect : ∀ g h, L (g * h) = ω g h • (L g * L h))
    (hcobound : ∀ g h, c g * c h = c (g * h) * ω g h) :
    (c 1 • L 1 = 1) ∧
    (∀ g h, c (g * h) • L (g * h) = (c g • L g) * (c h • L h)) ∧
    (∀ g, IsUnit (c g • L g)) ∧
    Continuous (fun g => c g • L g) := by
  refine ⟨h1, ?_, ?_, hc_cont.smul hL_cont⟩
  · intro g h
    rw [hdefect g h, smul_smul, ← hcobound g h, smul_mul_smul_comm]
  · intro g
    rcases hc_unit g with ⟨uc, huc⟩
    rcases hL_unit g with ⟨uL, huL⟩
    rw [← huc, ← huL]
    refine ⟨⟨(uc : Ω) • (uL : Matrix (Fin n) (Fin n) Ω),
             ((uc⁻¹ : Ωˣ) : Ω) • ((uL⁻¹ : (Matrix (Fin n) (Fin n) Ω)ˣ) : Matrix (Fin n) (Fin n) Ω),
             ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, Units.mul_inv, Units.mul_inv, one_smul]
    · rw [smul_mul_smul_comm, Units.inv_mul, Units.inv_mul, one_smul]

/-- **Section 6 (Lemma 6.1 — Diagonal graph in `SO(3) × SO(3)` is self-normalizing):**
If `G` has trivial center (`∀ z, (∀ g, z * g = g * z) → z = 1`, as holds for `SO(3)`) and
`φ : G ≃* G` is any automorphism, then any element `(a, b) ∈ G × G` normalizing the graph
`{(g, φ g) | g ∈ G}` satisfies `b = φ a`. -/
theorem so3_diagonal_graph_self_normalizing {G : Type*} [Group G]
    (hcenter : ∀ z : G, (∀ g : G, z * g = g * z) → z = 1)
    (φ : G ≃* G) (a b : G)
    (hnorm : ∀ g : G, b * φ g * b⁻¹ = φ (a * g * a⁻¹)) :
    b = φ a := by
  have hcomm : ∀ x : G, (b⁻¹ * φ a) * x = x * (b⁻¹ * φ a) := by
    intro x
    have hg := hnorm (φ.symm x)
    rw [φ.apply_symm_apply, map_mul, map_mul, map_inv, φ.apply_symm_apply] at hg
    have h1 : b * x = φ a * x * (φ a)⁻¹ * b := by
      have := congrArg (· * b) hg
      simpa [mul_assoc] using this
    have h2 : x * (b⁻¹ * φ a) = (b⁻¹ * φ a) * x := by
      calc x * (b⁻¹ * φ a)
          = b⁻¹ * (b * x) * b⁻¹ * φ a := by group
        _ = b⁻¹ * (φ a * x * (φ a)⁻¹ * b) * b⁻¹ * φ a := by rw [h1]
        _ = (b⁻¹ * φ a) * x := by group
    exact h2.symm
  have h1 : b⁻¹ * φ a = 1 := hcenter (b⁻¹ * φ a) hcomm
  calc b = b * (b⁻¹ * φ a) := by rw [h1, mul_one]
    _ = φ a := by group

/-- **Section 3 (Theorem 3.1 — Residue-degree weight transfer `f log p = log(p^f)`):** -/
theorem orbit_log_weight_transfer (p f : ℕ) :
    (f : ℝ) * Real.log (p : ℝ) = Real.log (((p ^ f : ℕ) : ℝ)) := by
  rw [Nat.cast_pow, Real.log_pow]

/-- **Section 3 (Theorem 3.1 — Exact `ℚ → D` induced prime-power sum reindexing):**
Given rational primes `PQ` and `D`-primes `PD` with fiber map `lyingOver : PD.Prime → PQ.Prime`,
finite fibers `fiberOf : PQ.Prime → Finset PD.Prime`, and residue degrees `resDeg v ≥ 1` with
`PD.norm v = (PQ.norm (lyingOver v)) ^ (resDeg v)`:
if the induced rational-prime trace at `(p, m)` equals the orbit sum
`∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m), (resDeg v : ℂ) * b v (m / resDeg v)`,
then the `ℚ`-level weighted prime-power sum equals `weightedPowerSumOf PD b x` identically for
every `x : ℝ`. -/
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
      ∑ p ∈ PQ.primesUpTo x,
        ∑ m ∈ (Finset.Icc 1 (Nat.log 2 (Nat.floor x))).filter
            (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x),
          (Real.log (PQ.norm p : ℝ) : ℂ) *
            ∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m),
              (resDeg v : ℂ) * b v (m / resDeg v) := by
  -- Flatten both sides to sums over finite pairs `(v, j)` vs `((p, m), v)` and exhibit an
  -- explicit bijection `(v, j) ↦ ((lyingOver v, resDeg v * j), v)`.
  let K : ℕ := Nat.log 2 (Nat.floor x)
  let S_D : Finset ((_ : PD.Prime) × ℕ) :=
    (PD.primesUpTo x).sigma fun v =>
      (Finset.Icc 1 K).filter (fun j => ((PD.norm v : ℝ) ^ j) ≤ x)
  let S_Q : Finset ((_ : (_ : PQ.Prime) × ℕ) × PD.Prime) :=
    ((PQ.primesUpTo x).sigma fun p =>
      (Finset.Icc 1 K).filter (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x)).sigma fun pm =>
        (fiberOf pm.1).filter (fun v => resDeg v ∣ pm.2)
  have hLHS : weightedPowerSumOf PD b x =
      ∑ q ∈ S_D, (Real.log (PD.norm q.1 : ℝ) : ℂ) * b q.1 q.2 := by
    unfold weightedPowerSumOf
    rw [Finset.sum_sigma']
  have hRHS : (∑ p ∈ PQ.primesUpTo x,
      ∑ m ∈ (Finset.Icc 1 K).filter (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x),
        (Real.log (PQ.norm p : ℝ) : ℂ) *
          ∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m),
            (resDeg v : ℂ) * b v (m / resDeg v)) =
      ∑ r ∈ S_Q,
        (Real.log (PQ.norm r.1.1 : ℝ) : ℂ) * ((resDeg r.2 : ℂ) * b r.2 (r.1.2 / resDeg r.2)) := by
    have h1 : ∀ p, (∑ m ∈ (Finset.Icc 1 K).filter (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x),
        (Real.log (PQ.norm p : ℝ) : ℂ) *
          ∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m),
            (resDeg v : ℂ) * b v (m / resDeg v)) =
        ∑ m ∈ (Finset.Icc 1 K).filter (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x),
          ∑ v ∈ (fiberOf p).filter (fun v => resDeg v ∣ m),
            (Real.log (PQ.norm p : ℝ) : ℂ) * ((resDeg v : ℂ) * b v (m / resDeg v)) :=
      fun p => Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    simp_rw [h1]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [hLHS, hRHS]
  refine Finset.sum_nbij'
    (fun q => ⟨⟨lyingOver q.1, resDeg q.1 * q.2⟩, q.1⟩)
    (fun r => ⟨r.2, r.1.2 / resDeg r.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · -- Forward map lands in `S_Q`
    intro ⟨v, j⟩ hq
    simp only [S_D, S_Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    rcases hq with ⟨hv_mem, ⟨hj1, _hjK⟩, hpow_le⟩
    have hf_pos : 1 ≤ resDeg v := hresDeg_pos v
    have hnorm_v := hnorm v
    have hp_ge2 : 2 ≤ PQ.norm (lyingOver v) := PQ.hnorm_ge_two (lyingOver v)
    have hp_le_v : (PQ.norm (lyingOver v) : ℝ) ≤ (PD.norm v : ℝ) := by
      rw [hnorm_v, Nat.cast_pow]
      exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ PQ.norm (lyingOver v))) (by omega)
    have hv_le_x : (PD.norm v : ℝ) ≤ x := (PD.hprimes_mem x v).mp hv_mem
    have hp_mem : lyingOver v ∈ PQ.primesUpTo x :=
      (PQ.hprimes_mem x (lyingOver v)).mpr (le_trans hp_le_v hv_le_x)
    have hm_pow : ((PQ.norm (lyingOver v) : ℝ) ^ (resDeg v * j)) ≤ x := by
      rw [pow_mul]
      have hcast : ((PQ.norm (lyingOver v) : ℝ) ^ resDeg v) = (PD.norm v : ℝ) := by
        rw [hnorm_v, Nat.cast_pow]
      rw [hcast]
      exact hpow_le
    have hm_ge1 : 1 ≤ resDeg v * j := Nat.mul_pos hf_pos hj1
    have h2pow : (2 : ℕ) ^ (resDeg v * j) ≤ Nat.floor x := by
      have h2le : (2 : ℝ) ^ (resDeg v * j) ≤ x := by
        calc (2 : ℝ) ^ (resDeg v * j)
            ≤ (PQ.norm (lyingOver v) : ℝ) ^ (resDeg v * j) :=
              pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp_ge2) _
          _ ≤ x := hm_pow
      exact Nat.le_floor (by exact_mod_cast h2le)
    have hm_le_K : resDeg v * j ≤ K := by
      have hx_pos : 0 < Nat.floor x := by
        have h1 : 1 ≤ 2 ^ (resDeg v * j) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact (Nat.le_log_iff_pow_le (by norm_num) (ne_of_gt hx_pos)).mpr h2pow
    refine ⟨⟨hp_mem, ⟨hm_ge1, hm_le_K⟩, hm_pow⟩, (hfiber _ _).mpr rfl, dvd_mul_right _ _⟩
  · -- Backward map lands in `S_D`
    intro ⟨⟨p, m⟩, v⟩ hr
    simp only [S_D, S_Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    rcases hr with ⟨⟨hp_mem, ⟨hm1, hmK⟩, hm_pow⟩, hfv, hdvd⟩
    have hly : lyingOver v = p := (hfiber p v).mp hfv
    have hf_pos : 1 ≤ resDeg v := hresDeg_pos v
    have hmul : resDeg v * (m / resDeg v) = m := Nat.mul_div_cancel' hdvd
    have hj1 : 1 ≤ m / resDeg v := by
      by_contra h0
      have hz : m / resDeg v = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at hmul
      omega
    have hjK : m / resDeg v ≤ K := le_trans (Nat.div_le_self m (resDeg v)) hmK
    have hpow_le : ((PD.norm v : ℝ) ^ (m / resDeg v)) ≤ x := by
      rw [hnorm v, hly, Nat.cast_pow, ← pow_mul, hmul]
      exact hm_pow
    have hv_le_x : (PD.norm v : ℝ) ≤ x := by
      have h1 : (PD.norm v : ℝ) ≤ (PD.norm v : ℝ) ^ (m / resDeg v) :=
        le_self_pow₀ (by exact_mod_cast (by have := PD.hnorm_ge_two v; omega : 1 ≤ PD.norm v)) (by omega)
      exact le_trans h1 hpow_le
    exact ⟨(PD.hprimes_mem x v).mpr hv_le_x, ⟨hj1, hjK⟩, hpow_le⟩
  · -- Left inverse
    intro ⟨v, j⟩ _
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left j (hresDeg_pos v)))
  · -- Right inverse
    intro ⟨⟨p, m⟩, v⟩ hr
    simp only [S_Q, Finset.mem_sigma, Finset.mem_filter] at hr
    rcases hr with ⟨_, hfv, hdvd⟩
    have hly : lyingOver v = p := (hfiber p v).mp hfv
    have hmul : resDeg v * (m / resDeg v) = m := Nat.mul_div_cancel' hdvd
    have hpm : (⟨lyingOver v, resDeg v * (m / resDeg v)⟩ : (_ : PQ.Prime) × ℕ) = ⟨p, m⟩ :=
      Sigma.ext hly (heq_of_eq hmul)
    exact Sigma.ext hpm (heq_of_eq rfl)
  · -- Termwise equality via `f * log p = log (p^f) = log q_v`!
    intro ⟨v, j⟩ _
    have hdiv : resDeg v * j / resDeg v = j := Nat.mul_div_cancel_left j (hresDeg_pos v)
    rw [hdiv, hnorm v]
    have hlog : Real.log (((PQ.norm (lyingOver v) ^ resDeg v : ℕ) : ℝ)) =
        (resDeg v : ℝ) * Real.log (PQ.norm (lyingOver v) : ℝ) :=
      (orbit_log_weight_transfer (PQ.norm (lyingOver v)) (resDeg v)).symm
    rw [hlog]
    push_cast
    ring

end MixedSatoTate.Proofs
