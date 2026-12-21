-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AnalyticCore
public import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standalone pure-Mathlib helpers for joint surjectivity, prime domination, finite characters, and rational primes

This module proves four standalone pure-Mathlib theorems with zero external hypotheses:
1. `goursat_product_simple_surjective`: Goursat / Hall--Ribet lemma for a subgroup of a finite
   product of copies of a nonabelian simple group with surjective coordinate projections and no
   pairwise isomorphism graphs.
2. `deg_ge_two_little_o` and `domination_from_prime_averages`: degree `≥ 2` primes contribute
   `o(π_L(x))`, yielding the `[L : K]` prime-average domination inequality `ν ≤ [L : K] μ`.
3. `finite_group_conj_indicator_char_expansion`: every conjugacy-invariant indicator `1_B` on a
   finite group `Delta` expands as a finite `ℂ`-linear combination of irreducible characters of
   `FDRep ℂ Delta`, with the invariant-dimension weighted sum equal to `|B| / |Delta|`.
4. `real_rational_primes_PrimeData`: concrete `PrimeData` instance on the genuine rational primes
   `{p : ℕ // Nat.Prime p}` verified via `Mathlib.NumberTheory.Chebyshev`.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

open CategoryTheory

/-! ### Part 1: Goursat / Hall--Ribet for products of a nonabelian simple group -/

/-- **Section 6 (Goursat / Hall--Ribet product surjectivity):**
If `S` is a nonabelian simple group and `G ≤ (Fin k → S)` surjects onto every coordinate and
never satisfies a pairwise isomorphism graph `g j₂ = φ (g j₁)` for `j₁ ≠ j₂`, then `G = ⊤`. -/
theorem goursat_product_simple_surjective
    {S : Type*} [Group S]
    (hsimple : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hnonab : ∃ a b : S, a * b ≠ b * a)
    (k : ℕ) (G : Subgroup (Fin k → S))
    (hsurj : ∀ j : Fin k, Function.Surjective (fun g : G => g.1 j))
    (hnograph : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ φ : S ≃* S, ¬ ∀ g : G, g.1 j₂ = φ (g.1 j₁)) :
    G = ⊤ := by
  induction k with
  | zero =>
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 := Subsingleton.elim x 1
    rw [hx]
    exact G.one_mem
  | succ k ih =>
    let π₁ : (Fin (k + 1) → S) →* (Fin k → S) :=
      { toFun := fun f i => f i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let G₁ : Subgroup (Fin k → S) := G.map π₁
    have hsurj₁ : ∀ j : Fin k, Function.Surjective (fun g : G₁ => g.1 j) := by
      intro j s
      rcases hsurj j.castSucc s with ⟨⟨g, hg⟩, hgs⟩
      refine ⟨⟨π₁ g, g, hg, rfl⟩, ?_⟩
      exact hgs
    have hnograph₁ : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ φ : S ≃* S,
        ¬ ∀ g : G₁, g.1 j₂ = φ (g.1 j₁) := by
      intro j₁ j₂ hne φ hall
      apply hnograph j₁.castSucc j₂.castSucc (fun h => hne (Fin.castSucc_inj.mp h)) φ
      rintro ⟨g, hg⟩
      exact hall ⟨π₁ g, g, hg, rfl⟩
    have hG₁_top : G₁ = ⊤ := ih G₁ hsurj₁ hnograph₁
    have hproj_surj : ∀ f : Fin k → S, ∃ s : S, Fin.snoc (α := fun _ => S) f s ∈ G := by
      intro f
      have hf : f ∈ G₁ := hG₁_top ▸ Subgroup.mem_top f
      rcases hf with ⟨g, hgG, hgf⟩
      refine ⟨g (Fin.last k), ?_⟩
      have hge : Fin.snoc (α := fun _ => S) f (g (Fin.last k)) = g := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last (α := fun _ => S) (g (Fin.last k)) f
        · intro t
          rw [Fin.snoc_castSucc (α := fun _ => S) (g (Fin.last k)) f t]
          exact (congrFun hgf t).symm
      rwa [hge]
    -- Slice subgroup N₂ = {s : S | Fin.snoc 1 s ∈ G}
    have hsnoc_one : Fin.snoc (α := fun _ => S) (1 : Fin k → S) (1 : S) = 1 := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact Fin.snoc_last (α := fun _ => S) 1 1
      · intro t; exact Fin.snoc_castSucc (α := fun _ => S) 1 1 t
    have hsnoc_mul : ∀ (f₁ f₂ : Fin k → S) (s₁ s₂ : S),
        Fin.snoc (α := fun _ => S) (f₁ * f₂) (s₁ * s₂) =
          Fin.snoc (α := fun _ => S) f₁ s₁ * Fin.snoc (α := fun _ => S) f₂ s₂ := by
      intro f₁ f₂ s₁ s₂
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro t; simp [Fin.snoc_castSucc]
    have hsnoc_inv : ∀ (f : Fin k → S) (s : S),
        Fin.snoc (α := fun _ => S) f⁻¹ s⁻¹ = (Fin.snoc (α := fun _ => S) f s)⁻¹ := by
      intro f s
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro t; simp [Fin.snoc_castSucc]
    let N₂ : Subgroup S :=
      { carrier := {s : S | Fin.snoc (α := fun _ => S) (1 : Fin k → S) s ∈ G}
        one_mem' := by show Fin.snoc (α := fun _ => S) 1 1 ∈ G; rw [hsnoc_one]; exact G.one_mem
        mul_mem' := fun {s₁ s₂} h₁ h₂ => by
          show Fin.snoc (α := fun _ => S) 1 (s₁ * s₂) ∈ G
          have h1 : (1 : Fin k → S) = 1 * 1 := (mul_one 1).symm
          rw [h1, hsnoc_mul]
          exact G.mul_mem h₁ h₂
        inv_mem' := fun {s} hs => by
          show Fin.snoc (α := fun _ => S) 1 s⁻¹ ∈ G
          have h1 : (1 : Fin k → S) = (1 : Fin k → S)⁻¹ := inv_one.symm
          rw [h1, hsnoc_inv]
          exact G.inv_mem hs }
    have hN₂_normal : N₂.Normal := by
      constructor
      intro s hs t
      rcases hsurj (Fin.last k) t with ⟨⟨g, hgG⟩, hgt⟩
      show Fin.snoc (α := fun _ => S) 1 (t * s * t⁻¹) ∈ G
      have hconj : g * Fin.snoc (α := fun _ => S) 1 s * g⁻¹ =
          Fin.snoc (α := fun _ => S) 1 (t * s * t⁻¹) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · dsimp only at hgt
          simp [Fin.snoc_last, hgt]
        · intro r
          simp [Fin.snoc_castSucc]
      rw [← hconj]
      exact G.mul_mem (G.mul_mem hgG hs) (G.inv_mem hgG)
    rcases hsimple N₂ hN₂_normal with hN₂_bot | hN₂_top
    · -- N₂ = ⊥: G is the graph of a surjective homomorphism ψ : (Fin k → S) →* S
      exfalso
      have huniq : ∀ (f : Fin k → S) (s₁ s₂ : S),
          Fin.snoc (α := fun _ => S) f s₁ ∈ G →
          Fin.snoc (α := fun _ => S) f s₂ ∈ G → s₁ = s₂ := by
        intro f s₁ s₂ h₁ h₂
        have hmem : s₁⁻¹ * s₂ ∈ N₂ := by
          show Fin.snoc (α := fun _ => S) 1 (s₁⁻¹ * s₂) ∈ G
          have h1 : (1 : Fin k → S) = f⁻¹ * f := (inv_mul_cancel f).symm
          rw [h1, hsnoc_mul, hsnoc_inv]
          exact G.mul_mem (G.inv_mem h₁) h₂
        rw [hN₂_bot, Subgroup.mem_bot] at hmem
        exact inv_mul_eq_one.mp hmem
      let ψFun : (Fin k → S) → S := fun f => Classical.choose (hproj_surj f)
      have hψ_mem : ∀ f, Fin.snoc (α := fun _ => S) f (ψFun f) ∈ G :=
        fun f => Classical.choose_spec (hproj_surj f)
      let ψ : (Fin k → S) →* S :=
        { toFun := ψFun
          map_one' := huniq 1 (ψFun 1) 1 (hψ_mem 1) (by rw [hsnoc_one]; exact G.one_mem)
          map_mul' := fun f₁ f₂ =>
            huniq (f₁ * f₂) (ψFun (f₁ * f₂)) (ψFun f₁ * ψFun f₂) (hψ_mem (f₁ * f₂))
              (by rw [hsnoc_mul]; exact G.mul_mem (hψ_mem f₁) (hψ_mem f₂)) }
      have hG_graph : ∀ g : G, g.1 (Fin.last k) = ψ (π₁ g.1) := by
        rintro ⟨g, hgG⟩
        have hsn : Fin.snoc (α := fun _ => S) (π₁ g) (g (Fin.last k)) = g := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact Fin.snoc_last (α := fun _ => S) (g (Fin.last k)) (π₁ g)
          · intro t; exact Fin.snoc_castSucc (α := fun _ => S) (g (Fin.last k)) (π₁ g) t
        exact huniq (π₁ g) (g (Fin.last k)) (ψ (π₁ g)) (hsn.symm ▸ hgG) (hψ_mem (π₁ g))
      have hψ_surj : Function.Surjective ψ := by
        intro s
        rcases hsurj (Fin.last k) s with ⟨g, hgs⟩
        exact ⟨π₁ g.1, (hG_graph g).symm.trans hgs⟩
      -- Coordinate embeddings ι j : S →* (Fin k → S)
      let ι : Fin k → S →* (Fin k → S) := fun j =>
        { toFun := fun s => Pi.mulSingle j s
          map_one' := Pi.mulSingle_one j
          map_mul' := fun s₁ s₂ => by
            funext i
            by_cases h : i = j
            · subst h; simp
            · simp [Pi.mulSingle_eq_of_ne h] }
      let ψj : Fin k → S →* S := fun j => ψ.comp (ι j)
      have hlist_prod_apply : ∀ (L : List (Fin k)) (hnd : L.Nodup) (f : Fin k → S) (i : Fin k),
          ((L.map fun j => ι j (f j)).prod) i = if i ∈ L then f i else 1 := by
        intro L
        induction L with
        | nil => intro _ _ _; simp
        | cons a tl ihL =>
          intro hnd f i
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons]
          rw [ihL hnd.2 f i]
          by_cases hia : i = a
          · subst hia
            simp [ι, hnd.1]
          · simp [ι, hia]
      have hprod_decomp : ∀ f : Fin k → S, ((List.finRange k).map fun j => ι j (f j)).prod = f := by
        intro f
        funext i
        rw [hlist_prod_apply (List.finRange k) (List.nodup_finRange k) f i]
        simp [List.mem_finRange]
      have hψ_prod : ∀ f : Fin k → S, ψ f = ((List.finRange k).map fun j => ψj j (f j)).prod := by
        intro f
        conv_lhs => rw [← hprod_decomp f]
        rw [map_list_prod, List.map_map]
        rfl
      -- Each ψj j has normal range in S
      have hrange_normal : ∀ j : Fin k, (ψj j).range.Normal := by
        intro j
        constructor
        rintro _ ⟨x, rfl⟩ t
        rcases hψ_surj t with ⟨f, rfl⟩
        refine ⟨f j * x * (f j)⁻¹, ?_⟩
        have hconj : f * ι j x * f⁻¹ = ι j (f j * x * (f j)⁻¹) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [ι]
          · simp [ι, Pi.mulSingle_eq_of_ne hij]
        change ψ (ι j (f j * x * (f j)⁻¹)) = ψ f * ψ (ι j x) * (ψ f)⁻¹
        rw [← hconj, map_mul, map_mul, map_inv]
      -- Find at least one j₀ with ψj j₀ ≠ 1
      have hex_nontriv : ∃ j₀ : Fin k, (ψj j₀).ker ≠ ⊤ := by
        by_contra hall
        push Not at hall
        rcases hnonab with ⟨a, b, hab⟩
        have ha_ne1 : a ≠ 1 := by intro h; subst h; simp at hab
        rcases hψ_surj a with ⟨f, hfa⟩
        have h1 : ψ f = 1 := by
          rw [hψ_prod f]
          refine List.prod_eq_one fun y hy => ?_
          rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
          have hker : f j ∈ (ψj j).ker := (hall j) ▸ Subgroup.mem_top (f j)
          exact hker
        exact ha_ne1 (hfa.symm.trans h1)
      rcases hex_nontriv with ⟨j₀, hj₀_ker⟩
      have hj₀_ker_bot : (ψj j₀).ker = ⊥ :=
        (hsimple (ψj j₀).ker (ψj j₀).normal_ker).resolve_right hj₀_ker
      have hj₀_inj : Function.Injective (ψj j₀) :=
        (MonoidHom.ker_eq_bot_iff (ψj j₀)).mp hj₀_ker_bot
      have hj₀_range_ne_bot : (ψj j₀).range ≠ ⊥ := by
        intro hbot
        rcases hnonab with ⟨a, b, hab⟩
        have ha_ne1 : a ≠ 1 := by intro h; subst h; simp at hab
        have hmem : ψj j₀ a ∈ (ψj j₀).range := ⟨a, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact ha_ne1 (hj₀_inj (hmem.trans (map_one (ψj j₀)).symm))
      have hj₀_range_top : (ψj j₀).range = ⊤ :=
        (hsimple (ψj j₀).range (hrange_normal j₀)).resolve_left hj₀_range_ne_bot
      have hj₀_surj : Function.Surjective (ψj j₀) :=
        MonoidHom.range_eq_top.mp hj₀_range_top
      -- Every other j ≠ j₀ must have (ψj j).ker = ⊤
      have hother_trivial : ∀ j : Fin k, j ≠ j₀ → ∀ s : S, ψj j s = 1 := by
        intro j hne
        by_contra hnot
        have hj_ker : (ψj j).ker ≠ ⊤ := by
          intro htop
          apply hnot
          intro s
          have hs : s ∈ (ψj j).ker := htop ▸ Subgroup.mem_top s
          exact hs
        have hj_ker_bot : (ψj j).ker = ⊥ :=
          (hsimple (ψj j).ker (ψj j).normal_ker).resolve_right hj_ker
        have hj_inj : Function.Injective (ψj j) :=
          (MonoidHom.ker_eq_bot_iff (ψj j)).mp hj_ker_bot
        have hj_range_ne_bot : (ψj j).range ≠ ⊥ := by
          intro hbot
          rcases hnonab with ⟨a, b, hab⟩
          have ha_ne1 : a ≠ 1 := by intro h; subst h; simp at hab
          have hmem : ψj j a ∈ (ψj j).range := ⟨a, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          exact ha_ne1 (hj_inj (hmem.trans (map_one (ψj j)).symm))
        have hj_surj : Function.Surjective (ψj j) :=
          MonoidHom.range_eq_top.mp ((hsimple (ψj j).range (hrange_normal j)).resolve_left hj_range_ne_bot)
        rcases hnonab with ⟨a, b, hab⟩
        rcases hj₀_surj a with ⟨x, rfl⟩
        rcases hj_surj b with ⟨y, rfl⟩
        apply hab
        have hcomm : ι j₀ x * ι j y = ι j y * ι j₀ x := by
          funext i
          by_cases hi0 : i = j₀
          · subst hi0; simp [ι, Pi.mulSingle_eq_of_ne hne.symm]
          · by_cases hij : i = j
            · subst hij; simp [ι, Pi.mulSingle_eq_of_ne hne]
            · simp [ι, Pi.mulSingle_eq_of_ne hi0, Pi.mulSingle_eq_of_ne hij]
        change ψ (ι j₀ x) * ψ (ι j y) = ψ (ι j y) * ψ (ι j₀ x)
        rw [← map_mul, ← map_mul, hcomm]
      -- Build the MulEquiv φ : S ≃* S from ψj j₀ and contradict hnograph
      let φ : S ≃* S := MulEquiv.ofBijective (ψj j₀) ⟨hj₀_inj, hj₀_surj⟩
      apply hnograph j₀.castSucc (Fin.last k) (Fin.castSucc_lt_last j₀).ne φ
      intro g
      rw [hG_graph g, hψ_prod (π₁ g.1)]
      have hlist_single : ∀ (L : List (Fin k)), L.Nodup →
          ((L.map fun j => ψj j (π₁ g.1 j)).prod) =
            if j₀ ∈ L then ψj j₀ (π₁ g.1 j₀) else 1 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a tl ihL =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, List.mem_cons]
          rw [ihL hnd.2]
          by_cases ha : a = j₀
          · subst ha
            simp [hnd.1]
          · rw [hother_trivial a ha (π₁ g.1 a), one_mul]
            have hne : j₀ ≠ a := fun h => ha h.symm
            simp [hne]
      rw [hlist_single (List.finRange k) (List.nodup_finRange k)]
      simp only [List.mem_finRange, ↓reduceIte, π₁]
      rfl
    · -- N₂ = ⊤: G = ⊤
      rw [eq_top_iff]
      intro x _
      rcases hproj_surj (π₁ x) with ⟨s, hsG⟩
      have hmem : s⁻¹ * x (Fin.last k) ∈ N₂ := hN₂_top ▸ Subgroup.mem_top _
      have hprod : Fin.snoc (α := fun _ => S) (π₁ x) s *
          Fin.snoc (α := fun _ => S) (1 : Fin k → S) (s⁻¹ * x (Fin.last k)) = x := by
        rw [← hsnoc_mul, mul_one, mul_inv_cancel_left]
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last (α := fun _ => S) (x (Fin.last k)) (π₁ x)
        · intro t; exact Fin.snoc_castSucc (α := fun _ => S) (x (Fin.last k)) (π₁ x) t
      rw [← hprod]
      exact G.mul_mem hsG hmem

/-! ### Part 2: Degree `≥ 2` primes are `o(π_L(x))` and prime-average domination -/

/-- **Section 6 (Relative degree `≥ 2` primes are `o(π_L(x))`):**
In an extension `L / K` of degree at most `deg`, primes of `L` of relative degree `≥ 2` over `K`
contribute `o(π_L(x))` to the prime count up to `x`. -/
theorem deg_ge_two_little_o (PK PL : PrimeData)
    [DecidableEq PK.Prime] [DecidableEq PL.Prime]
    (lyingOver : PL.Prime → PK.Prime)
    (relFiber : PK.Prime → Finset PL.Prime)
    (hfiber : ∀ v w, w ∈ relFiber v ↔ lyingOver w = v)
    (resDeg : PL.Prime → ℕ)
    (hnorm : ∀ w, PL.norm w = (PK.norm (lyingOver w)) ^ (resDeg w))
    (deg : ℕ) (hdeg_pos : 0 < deg)
    (hcard : ∀ v, (relFiber v).card ≤ deg) :
    Filter.Tendsto
      (fun x : ℝ => (((PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)).card : ℝ) / PL.piCount x)
      Filter.atTop (nhds 0) := by
  rcases PK.hpi_linear_bound with ⟨K, hK_pos, hK_bd⟩
  rcases PL.hpi_pos_eventually with ⟨X₀, hX₀_ge, hPL_pos⟩
  have hbound : ∀ᶠ x : ℝ in Filter.atTop,
      (((PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)).card : ℝ) / PL.piCount x ≤
        ((deg : ℝ) * K) * (Real.sqrt x * Real.log (2 * x) / PL.piCount x) := by
    filter_upwards [Filter.eventually_ge_atTop (max 4 X₀)] with x hx
    have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
    have hxX₀ : X₀ ≤ x := le_trans (le_max_right _ _) hx
    have hsq_ge2 : 2 ≤ Real.sqrt x := by
      have : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx4
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hPL_gt : 0 < PL.piCount x := hPL_pos x hxX₀
    set S := (PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)
    have hmaps : ∀ w ∈ S, lyingOver w ∈ PK.primesUpTo (Real.sqrt x) := by
      intro w hw
      rw [Finset.mem_filter, PL.hprimes_mem] at hw
      rw [PK.hprimes_mem]
      have hpow : (PK.norm (lyingOver w)) ^ 2 ≤ PL.norm w := by
        rw [hnorm w]
        exact Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) (PK.hnorm_ge_two _)) hw.2
      have hpow_real : ((PK.norm (lyingOver w) : ℝ)) ^ 2 ≤ x := by
        have h1 : ((PK.norm (lyingOver w) : ℝ)) ^ 2 ≤ (PL.norm w : ℝ) := by exact_mod_cast hpow
        exact le_trans h1 hw.1
      have hsq : Real.sqrt (((PK.norm (lyingOver w) : ℝ)) ^ 2) ≤ Real.sqrt x :=
        Real.sqrt_le_sqrt hpow_real
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
    have hS_card : S.card ≤ deg * (PK.primesUpTo (Real.sqrt x)).card := by
      have hsub : S ⊆ (PK.primesUpTo (Real.sqrt x)).biUnion relFiber := by
        intro w hw
        rw [Finset.mem_biUnion]
        exact ⟨lyingOver w, hmaps w hw, (hfiber _ _).mpr rfl⟩
      calc S.card ≤ ((PK.primesUpTo (Real.sqrt x)).biUnion relFiber).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ PK.primesUpTo (Real.sqrt x), (relFiber v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ PK.primesUpTo (Real.sqrt x), deg := Finset.sum_le_sum fun v _ => hcard v
        _ = (PK.primesUpTo (Real.sqrt x)).card * deg := by simp [Finset.sum_const]
        _ = deg * (PK.primesUpTo (Real.sqrt x)).card := mul_comm _ _
    have hS_real : (S.card : ℝ) ≤ (deg : ℝ) * K * Real.sqrt x := by
      have h1 : (S.card : ℝ) ≤ (deg : ℝ) * ((PK.primesUpTo (Real.sqrt x)).card : ℝ) := by
        exact_mod_cast hS_card
      have h2 : ((PK.primesUpTo (Real.sqrt x)).card : ℝ) ≤ K * Real.sqrt x := hK_bd _ hsq_ge2
      calc (S.card : ℝ) ≤ (deg : ℝ) * ((PK.primesUpTo (Real.sqrt x)).card : ℝ) := h1
        _ ≤ (deg : ℝ) * (K * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg deg)
        _ = (deg : ℝ) * K * Real.sqrt x := by ring
    have hlog_ge1 : 1 ≤ Real.log (2 * x) := by
      have hexp : Real.exp 1 ≤ 2 * x := by
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h2
    have hS_log : (S.card : ℝ) ≤ (deg : ℝ) * K * (Real.sqrt x * Real.log (2 * x)) := by
      have hnonneg : 0 ≤ (deg : ℝ) * K * Real.sqrt x := by positivity
      calc (S.card : ℝ) ≤ (deg : ℝ) * K * Real.sqrt x := hS_real
        _ ≤ ((deg : ℝ) * K * Real.sqrt x) * Real.log (2 * x) := by nlinarith
        _ = (deg : ℝ) * K * (Real.sqrt x * Real.log (2 * x)) := by ring
    calc (S.card : ℝ) / PL.piCount x
        ≤ ((deg : ℝ) * K * (Real.sqrt x * Real.log (2 * x))) / PL.piCount x :=
          div_le_div_of_nonneg_right hS_log hPL_gt.le
      _ = ((deg : ℝ) * K) * (Real.sqrt x * Real.log (2 * x) / PL.piCount x) := by ring
  have hupper : Filter.Tendsto
      (fun x : ℝ => ((deg : ℝ) * K) * (Real.sqrt x * Real.log (2 * x) / PL.piCount x))
      Filter.atTop (nhds 0) := by
    have h := PL.hpi_growth.const_mul ((deg : ℝ) * K)
    simpa [PrimeData.piCount] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  exact div_nonneg (Nat.cast_nonneg _) (hPL_pos x hx).le

/-- **Section 6 (Lemma 6.1 domination inequality `ν ≤ [L : K] * μ`):**
From prime-average convergence to `ν` over `L` and to `μ` over `K`, agreement on degree-1 primes,
and `π_K(x) / π_L(x) → 1`, deduce `ν ≤ deg * μ` directly via `le_of_tendsto_of_tendsto`. -/
theorem domination_from_prime_averages {X : Type*}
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
  rcases PK.hpi_pos_eventually with ⟨XK, _, hPK_pos⟩
  rcases PL.hpi_pos_eventually with ⟨XL, _, hPL_pos⟩
  have hdeg2_lim := deg_ge_two_little_o PK PL lyingOver relFiber hfiber resDeg hnorm deg hdeg_pos hcard
  let rhs : ℝ → ℝ := fun x =>
    (deg : ℝ) * ((∑ v ∈ PK.primesUpTo x, f (clK v)) / PK.piCount x) *
      (PK.piCount x / PL.piCount x) +
    M_f * ((((PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)).card : ℝ) / PL.piCount x)
  have hrhs_tend : Filter.Tendsto rhs Filter.atTop (nhds ((deg : ℝ) * μ)) := by
    have h1 : Filter.Tendsto
        (fun x => (deg : ℝ) * ((∑ v ∈ PK.primesUpTo x, f (clK v)) / PK.piCount x) *
          (PK.piCount x / PL.piCount x))
        Filter.atTop (nhds ((deg : ℝ) * μ * 1)) :=
      (hK_tend.const_mul (deg : ℝ)).mul hratio
    have h2 : Filter.Tendsto
        (fun x => M_f * ((((PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)).card : ℝ) / PL.piCount x))
        Filter.atTop (nhds (M_f * 0)) := hdeg2_lim.const_mul M_f
    simpa [rhs] using h1.add h2
  refine le_of_tendsto_of_tendsto hL_tend hrhs_tend ?_
  filter_upwards [Filter.eventually_ge_atTop (max XK XL)] with x hx
  have hPK_gt : 0 < PK.piCount x := hPK_pos x (le_trans (le_max_left _ _) hx)
  have hPL_gt : 0 < PL.piCount x := hPL_pos x (le_trans (le_max_right _ _) hx)
  set D1 := (PL.primesUpTo x).filter (fun w => resDeg w = 1)
  set D2 := (PL.primesUpTo x).filter (fun w => 2 ≤ resDeg w)
  have hpart : PL.primesUpTo x = D1 ∪ D2 := by
    ext w
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw
      have h1 := hresDeg_pos w
      by_cases h : resDeg w = 1
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, by omega⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [D1, D2, Finset.mem_filter] at hw1 hw2
    omega
  have hsum_split : ∑ w ∈ PL.primesUpTo x, f (clL w) =
      (∑ w ∈ D1, f (clL w)) + ∑ w ∈ D2, f (clL w) := by
    rw [hpart, Finset.sum_union hdisj]
  have hD2_bd : ∑ w ∈ D2, f (clL w) ≤ M_f * (D2.card : ℝ) := by
    calc ∑ w ∈ D2, f (clL w) ≤ ∑ _w ∈ D2, M_f := Finset.sum_le_sum fun w _ => hf_le _
      _ = (D2.card : ℝ) * M_f := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = M_f * (D2.card : ℝ) := mul_comm _ _
  have hD1_bd : ∑ w ∈ D1, f (clL w) ≤ (deg : ℝ) * ∑ v ∈ PK.primesUpTo x, f (clK v) := by
    have hmaps : ∀ w ∈ D1, lyingOver w ∈ PK.primesUpTo x := by
      intro w hw
      simp only [D1, Finset.mem_filter, PL.hprimes_mem] at hw
      rw [PK.hprimes_mem]
      have hn : PL.norm w = PK.norm (lyingOver w) := by rw [hnorm w, hw.2, pow_one]
      rw [← hn]
      exact hw.1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun w => f (clL w))]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hfib_sub : D1.filter (fun w => lyingOver w = v) ⊆ relFiber v := by
      intro w hw
      exact (hfiber v w).mpr (Finset.mem_filter.mp hw).2
    have hfib_eq : ∀ w ∈ D1.filter (fun w => lyingOver w = v), f (clL w) = f (clK v) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have h1 : resDeg w = 1 := (Finset.mem_filter.mp hw.1).2
      rw [hdeg1_eq w h1, hw.2]
    rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((D1.filter (fun w => lyingOver w = v)).card : ℝ) ≤ (deg : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hfib_sub) (hcard v)
    exact mul_le_mul_of_nonneg_right hcard_le (hf_nonneg _)
  rw [hsum_split, add_div]
  have hterm1 : (∑ w ∈ D1, f (clL w)) / PL.piCount x ≤
      (deg : ℝ) * ((∑ v ∈ PK.primesUpTo x, f (clK v)) / PK.piCount x) *
        (PK.piCount x / PL.piCount x) := by
    calc (∑ w ∈ D1, f (clL w)) / PL.piCount x
        ≤ ((deg : ℝ) * ∑ v ∈ PK.primesUpTo x, f (clK v)) / PL.piCount x :=
          div_le_div_of_nonneg_right hD1_bd hPL_gt.le
      _ = (deg : ℝ) * ((∑ v ∈ PK.primesUpTo x, f (clK v)) / PK.piCount x) *
            (PK.piCount x / PL.piCount x) := by
          field_simp [hPK_gt.ne', hPL_gt.ne']
  have hterm2 : (∑ w ∈ D2, f (clL w)) / PL.piCount x ≤ M_f * ((D2.card : ℝ) / PL.piCount x) := by
    calc (∑ w ∈ D2, f (clL w)) / PL.piCount x
        ≤ (M_f * (D2.card : ℝ)) / PL.piCount x := div_le_div_of_nonneg_right hD2_bd hPL_gt.le
      _ = M_f * ((D2.card : ℝ) / PL.piCount x) := mul_div_assoc _ _ _
  dsimp only [rhs]
  linarith

/-! ### Part 3: Finite-group class-function character expansion (`1_B = ∑ c_k χ_k`) -/

private noncomputable def centralEnd {Delta : Type} [Group Delta] [Fintype Delta]
    (V : FDRep ℂ Delta) (f : Delta → ℂ) : V →ₗ[ℂ] V :=
  ∑ x : Delta, f x⁻¹ • V.ρ x

private lemma centralEnd_comm {Delta : Type} [Group Delta] [Fintype Delta]
    (V : FDRep ℂ Delta) (f : Delta → ℂ)
    (hf : ∀ g x : Delta, f (g * x * g⁻¹) = f x) (g : Delta) :
    V.ρ g ∘ₗ centralEnd V f = centralEnd V f ∘ₗ V.ρ g := by
  ext v
  simp only [centralEnd, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  let conj : Delta ≃ Delta :=
    { toFun := fun x => g * x * g⁻¹
      invFun := fun y => g⁻¹ * y * g
      left_inv := fun x => by group
      right_inv := fun y => by group }
  refine Fintype.sum_equiv conj _ _ fun x => ?_
  simp only [conj, Equiv.coe_fn_mk]
  have hfx : f (g * x * g⁻¹)⁻¹ = f x⁻¹ := by
    have hinv : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
    rw [hinv, hf g x⁻¹]
  rw [hfx]
  congr 1
  change (V.ρ g * V.ρ x) v = (V.ρ (g * x * g⁻¹) * V.ρ g) v
  rw [← map_mul, ← map_mul]
  congr 2
  group

private lemma trace_centralEnd_decomp {Delta : Type} [Group Delta] [Fintype Delta]
    (f : Delta → ℂ) (hf : ∀ g x : Delta, f (g * x * g⁻¹) = f x) :
    ∀ (n : ℕ) (V : FDRep ℂ Delta), Module.finrank ℂ V = n →
      ∃ (m : ℕ) (c : Fin m → ℂ) (W : Fin m → FDRep ℂ Delta),
        (∀ k, CategoryTheory.Simple (W k)) ∧
        ∀ g : Delta, LinearMap.trace ℂ V (V.ρ g ∘ₗ centralEnd V f) = ∑ k, c k * (W k).character g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hdim
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun g => ?_⟩
      rw [Subsingleton.elim (V.ρ g ∘ₗ centralEnd V f) 0, map_zero]
      simp
    · have hpos : 0 < Module.finrank ℂ V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      have : NeZero (Nat.card Delta : ℂ) := ⟨by
        rw [Nat.card_eq_fintype_card]
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
      by_cases hS : CategoryTheory.Simple V
      · -- Simple V: centralEnd V f is a scalar multiple of id by Schur's lemma
        let φ : V ⟶ V := Action.Hom.mk (FGModuleCat.ofHom (centralEnd V f)) (fun g => by
          ext v
          exact LinearMap.congr_fun (centralEnd_comm V f hf g).symm v)
        have hEnd1 : Module.finrank ℂ (V ⟶ V) = 1 :=
          (FDRep.simple_iff_end_is_rank_one V).mp hS
        have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
          intro hzero
          rcases exists_ne (0 : V) with ⟨v, hv⟩
          have hv0 : (𝟙 V : V ⟶ V).hom.hom.hom v = 0 := by rw [hzero]; rfl
          exact hv hv0
        obtain ⟨lam, hlam⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 V : V ⟶ V) hid_ne).mp hEnd1 φ
        have hcent_eq : centralEnd V f = lam • LinearMap.id := by
          ext v
          have := congrArg (fun (ψ : V ⟶ V) => ψ.hom.hom.hom v) hlam
          exact this.symm
        refine ⟨1, fun _ => lam, fun _ => V, fun _ => hS, fun g => ?_⟩
        rw [hcent_eq]
        simp [FDRep.character, LinearMap.comp_smul, map_smul]
      · -- Not simple: find a non-scalar endomorphism, take an eigenvalue kernel, and split by Maschke
        have hEnd_ne1 : Module.finrank ℂ (V ⟶ V) ≠ 1 := by
          intro h1
          exact hS ((FDRep.simple_iff_end_is_rank_one V).mpr h1)
        have hid_ne : (𝟙 V : V ⟶ V) ≠ 0 := by
          intro hzero
          rcases exists_ne (0 : V) with ⟨v, hv⟩
          have hv0 : (𝟙 V : V ⟶ V).hom.hom.hom v = 0 := by rw [hzero]; rfl
          exact hv hv0
        have hnot_all_scalar : ∃ φ : V ⟶ V, ∀ μ : ℂ, φ ≠ μ • (𝟙 V : V ⟶ V) := by
          by_contra hall
          push Not at hall
          have h1 : Module.finrank ℂ (V ⟶ V) = 1 :=
            (finrank_eq_one_iff_of_nonzero' (𝟙 V : V ⟶ V) hid_ne).mpr fun φ => by
              rcases hall φ with ⟨μ, hμ⟩
              exact ⟨μ, hμ.symm⟩
          exact hEnd_ne1 h1
        rcases hnot_all_scalar with ⟨φ, hφ_nscalar⟩
        let φLin : V →ₗ[ℂ] V := φ.hom.hom.hom
        have hEnd_ev : ∃ μ : ℂ, Module.End.HasEigenvalue φLin μ :=
          Module.End.exists_eigenvalue φLin
        rcases hEnd_ev with ⟨μ, hμ⟩
        let ψ : V →ₗ[ℂ] V := φLin - μ • LinearMap.id
        have hψ_comm : ∀ g : Delta, V.ρ g ∘ₗ ψ = ψ ∘ₗ V.ρ g := by
          intro g
          have hφg : V.ρ g ∘ₗ φLin = φLin ∘ₗ V.ρ g := by
            ext v
            have := congrArg (fun (m : V.V ⟶ V.V) => m.hom.hom v) (φ.comm g)
            exact this.symm
          ext v
          simp only [ψ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, map_sub, map_smul]
          have hv := LinearMap.congr_fun hφg v
          simp only [LinearMap.comp_apply] at hv
          rw [hv]
        let p : Submodule ℂ V := LinearMap.ker ψ
        have hp_inv : ∀ g : Delta, ∀ v ∈ p, V.ρ g v ∈ p := by
          intro g v hv
          rw [LinearMap.mem_ker] at hv ⊢
          have := LinearMap.congr_fun (hψ_comm g) v
          simp only [LinearMap.comp_apply] at this
          rw [← this, hv, map_zero]
        have hp_ne_bot : p ≠ ⊥ := by
          intro hbot
          have hne : Module.End.eigenspace φLin μ ≠ ⊥ := hμ
          apply hne
          rw [Submodule.eq_bot_iff] at hbot ⊢
          intro v hv
          have hvker : v ∈ p := by
            rw [LinearMap.mem_ker]
            have h1 : φLin v = μ • v := Module.End.mem_eigenspace_iff.mp hv
            simp [ψ, h1]
          exact hbot v hvker
        have hp_ne_top : p ≠ ⊤ := by
          intro htop
          apply hφ_nscalar μ
          apply Action.Hom.ext
          apply FGModuleCat.hom_ext
          ext v
          have hv : v ∈ p := htop ▸ Submodule.mem_top
          rw [LinearMap.mem_ker] at hv
          have hsub : φLin v - μ • v = 0 := hv
          exact sub_eq_zero.mp hsub
        -- Construct Maschke invariant complement q of p
        rcases Submodule.exists_isCompl p with ⟨q₀, hcompl₀⟩
        let π₀ : V →ₗ[ℂ] V := p.subtype.comp (p.projectionOnto q₀ hcompl₀)
        have hπ₀_mem : ∀ v : V, π₀ v ∈ p := fun v => (p.projectionOnto q₀ hcompl₀ v).2
        have hπ₀_fix : ∀ v ∈ p, π₀ v = v := fun v hv => by
          change (p.projectionOnto q₀ hcompl₀ v : V) = v
          have := p.projectionOnto_apply_left hcompl₀ ⟨v, hv⟩
          exact congrArg Subtype.val this
        let π : V →ₗ[ℂ] V := ((Fintype.card Delta : ℂ)⁻¹) • ∑ g : Delta, V.ρ g ∘ₗ π₀ ∘ₗ V.ρ g⁻¹
        have hcard_ne : (Fintype.card Delta : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hπ_mem : ∀ v : V, π v ∈ p := by
          intro v
          simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
          apply p.smul_mem
          apply p.sum_mem
          intro g _
          exact hp_inv g _ (hπ₀_mem _)
        have hπ_fix : ∀ v ∈ p, π v = v := by
          intro v hv
          dsimp only [π]
          simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
          have hterm : ∀ g : Delta, V.ρ g (π₀ (V.ρ g⁻¹ v)) = v := by
            intro g
            rw [hπ₀_fix _ (hp_inv g⁻¹ v hv)]
            have : (V.ρ g * V.ρ g⁻¹) v = v := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
            exact this
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ hcard_ne, one_smul]
        have hπ_comm : ∀ h : Delta, V.ρ h ∘ₗ π = π ∘ₗ V.ρ h := by
          intro h
          ext v
          simp only [π, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
            map_smul, map_sum]
          congr 1
          let mulH : Delta ≃ Delta := Equiv.mulLeft h
          refine Fintype.sum_equiv mulH _ _ fun g => ?_
          simp only [mulH, Equiv.coe_mulLeft]
          have h1 : V.ρ (h * g)⁻¹ (V.ρ h v) = V.ρ g⁻¹ v := by
            change (V.ρ (h * g)⁻¹ * V.ρ h) v = V.ρ g⁻¹ v
            rw [← map_mul]
            congr 2; group
          rw [h1]
          change (V.ρ h * V.ρ g) (π₀ (V.ρ g⁻¹ v)) = V.ρ (h * g) (π₀ (V.ρ g⁻¹ v))
          rw [← map_mul]
        let q : Submodule ℂ V := LinearMap.ker π
        have hq_inv : ∀ g : Delta, ∀ v ∈ q, V.ρ g v ∈ q := by
          intro g v hv
          rw [LinearMap.mem_ker] at hv ⊢
          have := LinearMap.congr_fun (hπ_comm g) v
          simp only [LinearMap.comp_apply] at this
          rw [← this, hv, map_zero]
        have hcompl : IsCompl p q := by
          rw [isCompl_iff]
          constructor
          · rw [disjoint_iff, Submodule.eq_bot_iff]
            intro v ⟨hvp, hvq⟩
            have h0 : π v = 0 := LinearMap.mem_ker.mp hvq
            rw [← hπ_fix v hvp, h0]
          · rw [codisjoint_iff, eq_top_iff]
            intro v _
            have hdecomp : v = π v + (v - π v) := by abel
            rw [hdecomp]
            refine Submodule.add_mem_sup (hπ_mem v) ?_
            rw [LinearMap.mem_ker, map_sub, hπ_fix (π v) (hπ_mem v), sub_self]
        -- Build subrepresentations Vp, Vq : FDRep ℂ Delta
        let ρp : Representation ℂ Delta p :=
          { toFun := fun g =>
              { toFun := fun x => ⟨V.ρ g x.1, hp_inv g x.1 x.2⟩
                map_add' := fun x y => by ext; exact map_add (V.ρ g) x.1 y.1
                map_smul' := fun c x => by ext; exact map_smul (V.ρ g) c x.1 }
            map_one' := by ext x; simp
            map_mul' := fun g₁ g₂ => by ext x; simp }
        let ρq : Representation ℂ Delta q :=
          { toFun := fun g =>
              { toFun := fun x => ⟨V.ρ g x.1, hq_inv g x.1 x.2⟩
                map_add' := fun x y => by ext; exact map_add (V.ρ g) x.1 y.1
                map_smul' := fun c x => by ext; exact map_smul (V.ρ g) c x.1 }
            map_one' := by ext x; simp
            map_mul' := fun g₁ g₂ => by ext x; simp }
        let Vp : FDRep ℂ Delta := FDRep.of ρp
        let Vq : FDRep ℂ Delta := FDRep.of ρq
        have hsum_dim : Module.finrank ℂ Vp + Module.finrank ℂ Vq = n := by
          have := Submodule.finrank_add_eq_of_isCompl hcompl
          simpa [Vp, Vq, hdim] using this
        have hp_pos : 0 < Module.finrank ℂ Vp := Module.finrank_pos_iff_exists_ne_zero.mpr <|
          Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hp_ne_bot)
        have hq_ne_bot : q ≠ ⊥ := by
          intro hqbot
          apply hp_ne_top
          have htop : p ⊔ ⊥ = ⊤ := hqbot ▸ hcompl.sup_eq_top
          simpa using htop
        have hq_pos : 0 < Module.finrank ℂ Vq := Module.finrank_pos_iff_exists_ne_zero.mpr <|
          Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hq_ne_bot)
        rcases ih (Module.finrank ℂ Vp) (by omega) Vp rfl with ⟨m₁, c₁, W₁, hS₁, htr₁⟩
        rcases ih (Module.finrank ℂ Vq) (by omega) Vq rfl with ⟨m₂, c₂, W₂, hS₂, htr₂⟩
        -- Combine via e : (p × q) ≃ₗ[ℂ] V
        let e : (p × q) ≃ₗ[ℂ] V :=
          LinearEquiv.ofLinearMap
            (LinearMap.coprod p.subtype q.subtype)
            (LinearMap.prod
              { toFun := fun v => ⟨π v, hπ_mem v⟩
                map_add' := fun u v => by ext; exact map_add π u v
                map_smul' := fun c v => by ext; exact map_smul π c v }
              { toFun := fun v => ⟨v - π v, by
                  rw [LinearMap.mem_ker, map_sub, hπ_fix (π v) (hπ_mem v), sub_self]⟩
                map_add' := fun u v => by ext; simp [map_add]; abel
                map_smul' := fun c v => by ext; simp [map_smul, smul_sub] })
            (by
              apply LinearMap.ext
              intro v
              change π v + (v - π v) = v
              abel)
            (by
              apply LinearMap.ext
              rintro ⟨x, y⟩
              apply Prod.ext
              · apply Subtype.ext
                change π (x.1 + y.1) = x.1
                rw [map_add, hπ_fix x.1 x.2, LinearMap.mem_ker.mp y.2, add_zero]
              · apply Subtype.ext
                change (x.1 + y.1) - π (x.1 + y.1) = y.1
                rw [map_add, hπ_fix x.1 x.2, LinearMap.mem_ker.mp y.2, add_zero, add_sub_cancel_left])
        have htr_split : ∀ g : Delta,
            LinearMap.trace ℂ V (V.ρ g ∘ₗ centralEnd V f) =
              LinearMap.trace ℂ Vp (Vp.ρ g ∘ₗ centralEnd Vp f) +
              LinearMap.trace ℂ Vq (Vq.ρ g ∘ₗ centralEnd Vq f) := by
          intro g
          let Tp : p →ₗ[ℂ] p := Vp.ρ g ∘ₗ centralEnd Vp f
          let Tq : q →ₗ[ℂ] q := Vq.ρ g ∘ₗ centralEnd Vq f
          have hconj : e.symm.conj (V.ρ g ∘ₗ centralEnd V f) = LinearMap.prodMap Tp Tq := by
            apply LinearMap.ext
            rintro ⟨x, y⟩
            have hpx : V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t x.1) ∈ p :=
              hp_inv g _ (p.sum_mem fun t _ => p.smul_mem _ (hp_inv t x.1 x.2))
            have hqy : V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t y.1) ∈ q :=
              hq_inv g _ (q.sum_mem fun t _ => q.smul_mem _ (hq_inv t y.1 y.2))
            have hval : (V.ρ g ∘ₗ centralEnd V f) (x.1 + y.1) =
                V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t x.1) +
                V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t y.1) := by
              simp only [LinearMap.comp_apply, centralEnd, LinearMap.sum_apply,
                LinearMap.smul_apply, map_add, map_sum, map_smul]
            have hTp_val : (Tp x).1 = V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t x.1) := by
              simp only [Tp, LinearMap.comp_apply, centralEnd, LinearMap.sum_apply,
                LinearMap.smul_apply, map_sum, map_smul]
              rw [AddSubmonoidClass.coe_finsetSum]
              rfl
            have hTq_val : (Tq y).1 = V.ρ g (∑ t : Delta, f t⁻¹ • V.ρ t y.1) := by
              simp only [Tq, LinearMap.comp_apply, centralEnd, LinearMap.sum_apply,
                LinearMap.smul_apply, map_sum, map_smul]
              rw [AddSubmonoidClass.coe_finsetSum]
              rfl
            apply Prod.ext
            · apply Subtype.ext
              change π ((V.ρ g ∘ₗ centralEnd V f) (x.1 + y.1)) = (Tp x).1
              rw [hval, map_add, hπ_fix _ hpx, LinearMap.mem_ker.mp hqy, add_zero, hTp_val]
            · apply Subtype.ext
              change (V.ρ g ∘ₗ centralEnd V f) (x.1 + y.1) -
                π ((V.ρ g ∘ₗ centralEnd V f) (x.1 + y.1)) = (Tq y).1
              rw [hval, map_add, hπ_fix _ hpx, LinearMap.mem_ker.mp hqy, add_zero,
                add_sub_cancel_left, hTq_val]
          have htr_conj : LinearMap.trace ℂ V (V.ρ g ∘ₗ centralEnd V f) =
              LinearMap.trace ℂ (p × q) (e.symm.conj (V.ρ g ∘ₗ centralEnd V f)) :=
            (LinearMap.trace_conj' (V.ρ g ∘ₗ centralEnd V f) e.symm).symm
          rw [htr_conj, hconj]
          exact LinearMap.congr_fun (LinearMap.trace_prodMap ℂ p q) (Tp, Tq)
        refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases W₁ W₂, ?_, ?_⟩
        · intro k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simpa using hS₁ i
          · simpa using hS₂ j
        · intro g
          rw [htr_split g, htr₁ g, htr₂ g, Fin.sum_univ_add]
          simp [Fin.addCases]

/-- **Section 7 (Theorem 1.3 — finite-group conjugacy-invariant indicator character expansion):**
For any finite group `Delta` and any conjugacy-invariant subset `B : Finset Delta`, the indicator
`1_B` expands as a finite `ℂ`-linear combination of irreducible characters of `FDRep ℂ Delta`,
and the invariant-dimension weighted sum equals `|B| / |Delta|`. -/
theorem finite_group_conj_indicator_char_expansion
    {Delta : Type} [Group Delta] [Fintype Delta] [DecidableEq Delta]
    (B : Finset Delta) (hB : ∀ g x : Delta, x ∈ B → g * x * g⁻¹ ∈ B) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (V : Fin n → FDRep ℂ Delta),
      (∀ k, CategoryTheory.Simple (V k)) ∧
      (∀ g : Delta, (if g ∈ B then (1 : ℂ) else 0) = ∑ k, c k * (V k).character g) ∧
      (∑ k, c k * (Module.finrank ℂ (Representation.invariants (V k).ρ) : ℂ) =
        (B.card : ℂ) / (Fintype.card Delta : ℂ)) := by
  let f : Delta → ℂ := fun g => if g ∈ B then (1 : ℂ) else 0
  have hf : ∀ g x : Delta, f (g * x * g⁻¹) = f x := by
    intro g x
    dsimp only [f]
    by_cases hx : x ∈ B
    · simp [hx, hB g x hx]
    · have hngx : g * x * g⁻¹ ∉ B := by
        intro hgx
        have : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ B := hB g⁻¹ (g * x * g⁻¹) hgx
        have hsimpl : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
        exact hx (hsimpl ▸ this)
      simp [hx, hngx]
  -- Left regular representation on `Delta → ℂ`
  let ρreg : Representation ℂ Delta (Delta → ℂ) :=
    { toFun := fun g =>
        { toFun := fun v h => v (g⁻¹ * h)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext v h; simp
      map_mul' := fun g₁ g₂ => by ext v h; simp [mul_assoc] }
  let R : FDRep ℂ Delta := FDRep.of ρreg
  -- Compute trace of `R.ρ g ∘ₗ centralEnd R f` in the standard basis `Pi.basisFun ℂ Delta`
  have htr_reg : ∀ g : Delta,
      LinearMap.trace ℂ R (R.ρ g ∘ₗ centralEnd R f) = (Fintype.card Delta : ℂ) * f g := by
    intro g
    let b := Pi.basisFun ℂ Delta
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    rw [Matrix.trace]
    have hdiag : ∀ h : Delta,
        (LinearMap.toMatrix b b (R.ρ g ∘ₗ centralEnd R f)) h h = f g := by
      intro h
      rw [LinearMap.toMatrix_apply]
      simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, LinearMap.comp_apply]
      change ((R.ρ g (centralEnd R f (Pi.single h (1 : ℂ)))) h) = f g
      simp only [centralEnd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      rw [Finset.sum_apply]
      have hterm : ∀ x : Delta,
          (f x⁻¹ • (R.ρ g ((R.ρ x) (Pi.single (M := fun _ : Delta => ℂ) h (1 : ℂ))))) h =
            f x⁻¹ * Pi.single (M := fun _ : Delta => ℂ) h (1 : ℂ) (x⁻¹ * (g⁻¹ * h)) := fun _ => rfl
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      rw [Finset.sum_eq_single g⁻¹]
      · have h1 : (g⁻¹)⁻¹ * (g⁻¹ * h) = h := by group
        rw [h1, Pi.single_eq_same, mul_one, inv_inv]
      · intro x _ hne
        have hne' : x⁻¹ * (g⁻¹ * h) ≠ h := by
          intro heq
          have : x⁻¹ * g⁻¹ = 1 := by
            have h2 := congrArg (· * h⁻¹) heq
            simpa [mul_assoc] using h2
          apply hne
          calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
            _ = g⁻¹ := by
              have h3 := congrArg (· * g) this
              have h4 : x⁻¹ = g := by simpa [mul_assoc] using h3
              rw [h4]
        rw [Pi.single_eq_of_ne hne', mul_zero]
      · intro hg; exact absurd (Finset.mem_univ g⁻¹) hg
    simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases trace_centralEnd_decomp f hf (Module.finrank ℂ R) R rfl with ⟨n, c, V, hSimple, htr⟩
  have hcard_ne : (Fintype.card Delta : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c' : Fin n → ℂ := fun k => c k / (Fintype.card Delta : ℂ)
  have hexp : ∀ g : Delta, f g = ∑ k, c' k * (V k).character g := by
    intro g
    have h1 := (htr_reg g).symm.trans (htr g)
    have h2 : f g = (∑ k, c k * (V k).character g) / (Fintype.card Delta : ℂ) :=
      (eq_div_iff hcard_ne).mpr (by rw [mul_comm]; exact h1)
    rw [h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c']; ring
  refine ⟨n, c', V, hSimple, hexp, ?_⟩
  -- Average both sides over Delta and apply FDRep.average_char_eq_finrank_invariants
  have : NeZero (Nat.card Delta : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]; exact hcard_ne⟩
  have havg_lhs : (Fintype.card Delta : ℂ)⁻¹ * ∑ g : Delta, f g =
      (B.card : ℂ) / (Fintype.card Delta : ℂ) := by
    have hsum : ∑ g : Delta, f g = (B.card : ℂ) := by
      dsimp only [f]
      rw [Finset.sum_boole]
      simp
    rw [hsum, div_eq_inv_mul]
  have havg_rhs : (Fintype.card Delta : ℂ)⁻¹ * ∑ g : Delta, (∑ k, c' k * (V k).character g) =
      ∑ k, c' k * (Module.finrank ℂ (Representation.invariants (V k).ρ) : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have hinv := FDRep.average_char_eq_finrank_invariants (V k)
    rw [Nat.card_eq_fintype_card] at hinv
    calc (Fintype.card Delta : ℂ)⁻¹ * (c' k * ∑ g : Delta, (V k).character g)
        = c' k * ((Fintype.card Delta : ℂ)⁻¹ * ∑ g : Delta, (V k).character g) := by ring
      _ = c' k * (Module.finrank ℂ (Representation.invariants (V k).ρ) : ℂ) := by rw [hinv]
  have hsum_eq : ∑ g : Delta, f g = ∑ g : Delta, ∑ k, c' k * (V k).character g :=
    Finset.sum_congr rfl fun g _ => hexp g
  rw [← havg_rhs, ← hsum_eq, havg_lhs]

/-! ### Part 4: Concrete `PrimeData` on the genuine rational primes `{p : ℕ // Nat.Prime p}` -/

private lemma log_le_rpow_div_helper {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Real.log t ≤ t ^ δ / δ := by
  have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht δ)
  rw [Real.log_rpow ht] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

noncomputable def ratPrimesUpTo (x : ℝ) : Finset {p : ℕ // Nat.Prime p} :=
  Finset.map
    { toFun := fun (a : {q : ℕ // q ∈ (Finset.Icc 2 (Nat.floor x)).filter Nat.Prime}) =>
        (⟨a.1, (Finset.mem_filter.mp a.2).2⟩ : {p : ℕ // Nat.Prime p})
      inj' := fun _ _ h => Subtype.ext (congrArg (Subtype.val : {p : ℕ // Nat.Prime p} → ℕ) h) }
    ((Finset.Icc 2 (Nat.floor x)).filter Nat.Prime).attach

/-- Concrete `PrimeData` on the genuine rational primes `{p : ℕ // Nat.Prime p}` with norm `p.1`
and simple-pole zeta `s ↦ (s - 1)⁻¹`, verified using `Mathlib.NumberTheory.Chebyshev.pi_ge'`. -/
noncomputable def real_rational_primes_PrimeData : PrimeData where
  Prime := {p : ℕ // Nat.Prime p}
  norm := fun p => p.1
  hnorm_ge_two := fun p => p.2.two_le
  primesUpTo := ratPrimesUpTo
  hprimes_mem := fun x p => by
    unfold ratPrimesUpTo
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, hq, hqp⟩
      have hq' := Finset.mem_filter.mp hq
      have hq_le : q ≤ Nat.floor x := (Finset.mem_Icc.mp hq'.1).2
      have hq_ge2 : 2 ≤ q := (Finset.mem_Icc.mp hq'.1).1
      have hfloor_pos : 0 < Nat.floor x := lt_of_lt_of_le (by norm_num) (le_trans hq_ge2 hq_le)
      have hx_nonneg : 0 ≤ x := by
        by_contra hlt
        push Not at hlt
        have : Nat.floor x = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hp_eq : p.1 = q := (congrArg Subtype.val hqp).symm
      rw [hp_eq]
      exact le_trans (by exact_mod_cast hq_le) (Nat.floor_le hx_nonneg)
    · intro hpx
      have hp_ge2 : 2 ≤ p.1 := p.2.two_le
      have hx_nonneg : 0 ≤ x := le_trans (by positivity) hpx
      have hp_le_fl : p.1 ≤ Nat.floor x := Nat.le_floor hpx
      have hmem : p.1 ∈ (Finset.Icc 2 (Nat.floor x)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp_ge2, hp_le_fl⟩, p.2⟩
      exact ⟨p.1, hmem, Subtype.ext rfl⟩
  hpi_pos_eventually := by
    refine ⟨2, le_rfl, fun x hx => ?_⟩
    have h2 : (⟨2, Nat.prime_two⟩ : {p : ℕ // Nat.Prime p}) ∈ ratPrimesUpTo x := by
      unfold ratPrimesUpTo
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨2, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, h2⟩
  hpi_growth := by
    have hcard_eq : ∀ x : ℝ, ((ratPrimesUpTo x).card : ℝ) =
        (Nat.primeCounting (Nat.floor x) : ℝ) := by
      intro x
      unfold ratPrimesUpTo
      rw [Finset.card_map, Finset.card_attach]
      congr 1
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    simp_rw [hcard_eq]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        Real.sqrt x * Real.log (2 * x) / (Nat.primeCounting (Nat.floor x) : ℝ) ≤
          (256 * (2 : ℝ) ^ (1 / 8 : ℝ)) * x ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (64 : ℝ)] with x hx
      have hx1 : 1 < x := by linarith
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
      have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 :=
        lt_trans (by norm_num) Real.log_two_gt_d9
      have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) :=
        lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlog_x2 : Real.log (x + 2) ≤ 4 * Real.log 2 + (x + 2) / 16 := by
        have hpos16 : 0 < (x + 2) / 16 := by linarith
        have heq : x + 2 = 2 ^ 4 * ((x + 2) / 16) := by ring
        rw [heq, Real.log_mul (by norm_num) hpos16.ne', Real.log_pow]
        push_cast
        have h1 := Real.log_le_sub_one_of_pos hpos16
        linarith
      have hnum_ge : x / 4 ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by nlinarith
      have hpi_ge : x / (4 * Real.log x) ≤ (Nat.primeCounting (Nat.floor x) : ℝ) := by
        have hcheb := Chebyshev.pi_ge' hx1
        have hdiv : x / (4 * Real.log x) ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x := by
          rw [div_mul_eq_div_div]
          exact div_le_div_of_nonneg_right hnum_ge hlogx_pos.le
        exact le_trans hdiv hcheb
      have hpi_pos : 0 < (Nat.primeCounting (Nat.floor x) : ℝ) :=
        lt_of_lt_of_le (by positivity) hpi_ge
      have hlog2x_bd : Real.log (2 * x) ≤ 8 * (2 : ℝ) ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by
        have h1 := log_le_rpow_div_helper (t := 2 * x) (δ := 1 / 8) (by linarith) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
        linarith
      have hlogx_bd : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
        have h1 := log_le_rpow_div_helper (t := x) (δ := 1 / 8) hx_pos (by norm_num)
        linarith
      have hlog2x_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      calc Real.sqrt x * Real.log (2 * x) / (Nat.primeCounting (Nat.floor x) : ℝ)
          ≤ Real.sqrt x * Real.log (2 * x) / (x / (4 * Real.log x)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpi_ge
        _ = 4 * Real.sqrt x * Real.log (2 * x) * Real.log x / x := by
            field_simp [hx_pos.ne', hlogx_pos.ne']
        _ ≤ 4 * Real.sqrt x * (8 * (2 : ℝ) ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) *
              (8 * x ^ (1 / 8 : ℝ)) / x := by
            gcongr
        _ = (256 * (2 : ℝ) ^ (1 / 8 : ℝ)) *
              (x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (-(1 : ℝ))) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]
            field_simp [hx_pos.ne']
            ring
        _ = (256 * (2 : ℝ) ^ (1 / 8 : ℝ)) * x ^ (-(1 / 4 : ℝ)) := by
            congr 1
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 1; norm_num
    have hupper : Filter.Tendsto
        (fun x : ℝ => (256 * (2 : ℝ) ^ (1 / 8 : ℝ)) * x ^ (-(1 / 4 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul
        (256 * (2 : ℝ) ^ (1 / 8 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    positivity
  hpi_linear_bound := by
    refine ⟨1, one_pos, fun x hx => ?_⟩
    unfold ratPrimesUpTo
    rw [one_mul, Finset.card_map, Finset.card_attach]
    have hcard : ((Finset.Icc 2 (Nat.floor x)).filter Nat.Prime).card ≤ Nat.floor x := by
      calc ((Finset.Icc 2 (Nat.floor x)).filter Nat.Prime).card
          ≤ (Finset.Icc 2 (Nat.floor x)).card := Finset.card_filter_le _ _
        _ = Nat.floor x + 1 - 2 := Nat.card_Icc 2 (Nat.floor x)
        _ ≤ Nat.floor x := by omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by linarith))
  zeta := fun s => (s - 1)⁻¹
  hzeta_ne_zero := fun s hs => by
    have hs1 : s ≠ 1 := by
      intro h; subst h
      have : (1 : ℝ) < (1 : ℂ).re := hs
      simp at this
    exact inv_ne_zero (sub_ne_zero.mpr hs1)
  hzeta_simple_pole := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 1,
      differentiableOn_const _, one_ne_zero, fun s _ hre => ?_⟩
    have hs1 : s ≠ 1 := by
      intro h; subst h
      exact lt_irrefl _ hre
    rw [pow_one, mul_inv_cancel₀ (sub_ne_zero.mpr hs1)]

/-- Every prime in `real_rational_primes_PrimeData` has genuinely prime norm `Nat.Prime (norm p)`. -/
theorem real_rational_primes_norm_prime (p : real_rational_primes_PrimeData.Prime) :
    Nat.Prime (real_rational_primes_PrimeData.norm p) :=
  p.2

end MixedSatoTate.Proofs
