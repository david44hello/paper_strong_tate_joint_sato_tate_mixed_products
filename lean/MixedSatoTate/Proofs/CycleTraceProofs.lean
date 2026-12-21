-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MixedSatoTate.Defs.AlgebraicCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Proof of general `(b + 1)`-cycle tensor-induction trace contraction

This module proves `cycle_tensor_trace`: for any cycle length `b + 1 ≥ 1` and matrices
`A₀, ..., A_b ∈ M_d(ℂ)`, the trace of the cyclic tensor-induction operator `cycleTensorMatrix A`
equals `Tr(A_b * ... * A₀)`.
-/

@[expose] public section

namespace MixedSatoTate.Proofs

private def cycleRowIdx {d b : ℕ} (top : Fin d) (q : Fin b → Fin d) (t : Fin (b + 1)) : Fin d :=
  if h : t.val < b then q ⟨t.val, h⟩ else top

private def cycleColIdx {d b : ℕ} (bot : Fin d) (q : Fin b → Fin d) (t : Fin (b + 1)) : Fin d :=
  if h : t.val = 0 then bot else q ⟨t.val - 1, by omega⟩

private lemma cycleMatrixProd_apply {d : ℕ} :
    ∀ {b : ℕ} (A : Fin (b + 1) → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d),
      (cycleMatrixProd A) i j =
        ∑ q : Fin b → Fin d,
          ∏ t : Fin (b + 1), A t (cycleRowIdx i q t) (cycleColIdx j q t) := by
  intro b
  induction b with
  | zero =>
    intro A i j
    simp [cycleMatrixProd, cycleRowIdx, cycleColIdx]
  | succ b ih =>
    intro A i j
    change (A (Fin.last (b + 1)) * cycleMatrixProd (fun t => A t.castSucc)) i j = _
    rw [Matrix.mul_apply]
    simp_rw [ih (fun t => A t.castSucc)]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : (Fin d × (Fin b → Fin d)) ≃ (Fin (b + 1) → Fin d) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun q => (q (Fin.last b), fun s => q s.castSucc)
        left_inv := by
          rintro ⟨k, q'⟩
          ext
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        right_inv := by
          intro q
          funext s
          refine Fin.lastCases ?_ ?_ s
          · simp [Fin.snoc_last]
          · intro t
            simp [Fin.snoc_castSucc] }
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨k, q'⟩
    symm
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp only [cycleRowIdx, cycleColIdx, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hlast : (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)) = Fin.last b := rfl
      rw [hlast]
      simp [e, Fin.snoc_last]
    · refine Finset.prod_congr rfl ?_
      intro t _
      congr 1
      · by_cases ht : t.val < b
        · simp only [cycleRowIdx, Fin.val_castSucc, ht, t.isLt, ↓reduceDIte, e]
          exact Fin.snoc_castSucc (α := fun _ => Fin d) k q' ⟨t.val, ht⟩
        · have ht_eq : t.val = b := by omega
          simp only [cycleRowIdx, Fin.val_castSucc, ht, t.isLt, ↓reduceDIte, e]
          have hlast : (⟨t.val, t.isLt⟩ : Fin (b + 1)) = Fin.last b := by
            ext; simpa using ht_eq
          rw [hlast]
          exact Fin.snoc_last (α := fun _ => Fin d) k q'
      · by_cases ht0 : t.val = 0
        · simp [cycleColIdx, ht0]
        · simp only [cycleColIdx, Fin.val_castSucc, ht0, ↓reduceDIte, e]
          exact Fin.snoc_castSucc (α := fun _ => Fin d) k q' ⟨t.val - 1, by omega⟩

/-- **Section 6 (General `(b + 1)`-cycle tensor-induction trace contraction):**
For any cycle length `b + 1 ≥ 1` and matrices `A₀, ..., A_b ∈ M_d(ℂ)`, the trace of the
cyclic tensor-induction operator equals `Tr(A_b * ... * A₀)`. -/
theorem cycle_tensor_trace {d b : ℕ} (A : Fin (b + 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (cycleTensorMatrix A) = Matrix.trace (cycleMatrixProd A) := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, cycleMatrixProd_apply, cycleTensorMatrix, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  let e : (Fin (b + 1) → Fin d) ≃ (Fin d × (Fin b → Fin d)) :=
    { toFun := fun p => (p 0, fun s => p s.succ)
      invFun := fun x => Fin.cons x.1 x.2
      left_inv := by
        intro p
        funext t
        refine Fin.cases ?_ ?_ t
        · simp [Fin.cons_zero]
        · intro s
          simp [Fin.cons_succ]
      right_inv := by
        rintro ⟨i, q⟩
        ext
        · simp [Fin.cons_zero]
        · simp [Fin.cons_succ] }
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  refine Finset.prod_congr rfl ?_
  intro t _
  congr 1
  · by_cases ht : t.val < b
    · have hmod : (t.val + 1) % (b + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [e, cycleRowIdx, ht, ↓reduceDIte]
      congr 1
      ext
      simp [hmod]
    · have ht_eq : t.val = b := by omega
      have hmod : (t.val + 1) % (b + 1) = 0 := by rw [ht_eq, Nat.mod_self]
      simp only [e, cycleRowIdx, ht, ↓reduceDIte]
      congr 1
      ext
      simp [hmod]
  · by_cases ht0 : t.val = 0
    · simp only [e, cycleColIdx, ht0, ↓reduceDIte]
      congr 1
      ext
      simp [ht0]
    · simp only [e, cycleColIdx, ht0, ↓reduceDIte]
      congr 1
      ext
      simp
      omega

end MixedSatoTate.Proofs
