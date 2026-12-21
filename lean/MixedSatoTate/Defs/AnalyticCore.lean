-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Analytic core definitions for prime estimates, `Re s > 1/2` continuation, pole orders, and domination

This module defines the real and complex analytic primitives appearing in Sections 1, 3, 6, and 7:
- the open half-planes `halfPlaneHalf = {s : ℂ | 1/2 < s.re}` and `halfPlaneOne = {s : ℂ | 1 < s.re}`,
- quantitative `O(√x log(2x))` and `O(√x log²(2x))` prime-sum estimates,
- explicit definitions of `weightedPowerSumOf`, `higherPowerTailOf`, `eulerLogPartialOf`, and
  `rationalInducedWeightedSum` directly from centered traces `b(v, j)`,
- holomorphic nonvanishing extensions on `Re s > 1/2` (explicitly NOT across the critical line
  and NOT for completed `L`-functions),
- analytic pole order of an incomplete `L`-function at `s = j + 1` via multiplication by `(s - (j+1))^e`,
- retained-prime counting function `PrimeData.piCount` defined directly from `primesUpTo.card`
  (non-overridable),
- the ball-volume domination inequality on `SO(3)` (Lemma 6.1),
- conditional Haar equidistribution convergence for characters and continuous class functions
  (Theorem 1.3).
-/

@[expose] public section

namespace MixedSatoTate

/-- The open right half-plane `{s : ℂ | Re s > 1/2}`. -/
def halfPlaneHalf : Set ℂ :=
  {s : ℂ | (1 / 2 : ℝ) < s.re}

/-- The open right half-plane `{s : ℂ | Re s > 1}`. -/
def halfPlaneOne : Set ℂ :=
  {s : ℂ | (1 : ℝ) < s.re}

/-- A function `f : ℝ → ℂ` satisfies the `O(√x log(2x))` bound for `x ≥ 2`. -/
def IsO_SqrtLog (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ‖f x‖ ≤ C * Real.sqrt x * Real.log (2 * x)

/-- A function `f : ℝ → ℂ` satisfies the `O(√x log²(2x))` bound for `x ≥ 2`. -/
def IsO_SqrtLogSq (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ‖f x‖ ≤ C * Real.sqrt x * (Real.log (2 * x)) ^ 2

/-- A function `f : ℝ → ℂ` is `O(√x)` for `x ≥ 2` (used for higher prime powers `j ≥ 2`). -/
def IsO_Sqrt (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ‖f x‖ ≤ C * Real.sqrt x

/-- A function `Q : ℂ → ℂ` extends to a holomorphic nonvanishing function on `Re s > 1/2`
agreeing with `Q` on `Re s > 1`. -/
def HasHolomorphicNonvanishingExtensionHalf (Q : ℂ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G halfPlaneHalf ∧
    (∀ s ∈ halfPlaneHalf, G s ≠ 0) ∧
    (∀ s ∈ halfPlaneOne, G s = Q s)

/-- A function `L : ℂ → ℂ` has analytic pole order `e : ℕ` at `s₀ : ℂ` (meaning
`s ↦ (s - s₀)^e * L s` extends holomorphically and nonvanishingly to an open neighborhood `U` of
`s₀`; order `e = 0` means `L` extends holomorphically and nonvanishingly at `s₀`). -/
def HasPoleOrderAt (L : ℂ → ℂ) (s₀ : ℂ) (e : ℕ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ s₀ ∈ U ∧
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H U ∧
      H s₀ ≠ 0 ∧
      ∀ s ∈ U, s₀.re < s.re → H s = (s - s₀) ^ e * L s

/-- Data of the retained primes `v ∉ S` of a number field `D`, together with the incomplete
Dedekind zeta function `ζ_D^S(s)`. The counting function `piCount` is NOT an overridable field:
it is defined directly from `(primesUpTo x).card` below. -/
structure PrimeData where
  Prime : Type
  norm : Prime → ℕ
  hnorm_ge_two : ∀ v, 2 ≤ norm v
  primesUpTo : ℝ → Finset Prime
  hprimes_mem : ∀ x v, v ∈ primesUpTo x ↔ (norm v : ℝ) ≤ x
  hpi_pos_eventually : ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x, X₀ ≤ x → 0 < ((primesUpTo x).card : ℝ)
  hpi_growth : Filter.Tendsto
    (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / ((primesUpTo x).card : ℝ))
    Filter.atTop (nhds 0)
  /-- Elementary linear upper bound `π_D^S(x) ≤ K * x` (holds for any number field with `K = [D : ℚ]`). -/
  hpi_linear_bound : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ((primesUpTo x).card : ℝ) ≤ K * x
  zeta : ℂ → ℂ
  hzeta_ne_zero : ∀ s ∈ halfPlaneOne, zeta s ≠ 0
  hzeta_simple_pole : HasPoleOrderAt zeta (1 : ℂ) 1

/-- Non-overridable prime counting function `π_D^S(x) = #{v ∉ S : q_v ≤ x}`. -/
def PrimeData.piCount (P : PrimeData) (x : ℝ) : ℝ :=
  ((P.primesUpTo x).card : ℝ)

/-- Exact weighted prime-power sum `∑_{q_v^j ≤ x, j ≥ 1} (log q_v) b(v, j)` defined directly
from the centered trace coefficients `b : P.Prime → ℕ → ℂ`. -/
noncomputable def weightedPowerSumOf (P : PrimeData) (b : P.Prime → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ v ∈ P.primesUpTo x,
    ∑ j ∈ (Finset.Icc 1 (Nat.log 2 (Nat.floor x))).filter (fun j => ((P.norm v : ℝ) ^ j) ≤ x),
      (Real.log (P.norm v : ℝ) : ℂ) * b v j

/-- Exact `j ≥ 2` higher prime-power tail `∑_{q_v^j ≤ x, j ≥ 2} (log q_v) b(v, j)` defined
directly from `b`. -/
noncomputable def higherPowerTailOf (P : PrimeData) (b : P.Prime → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ v ∈ P.primesUpTo x,
    ∑ j ∈ (Finset.Icc 2 (Nat.log 2 (Nat.floor x))).filter (fun j => ((P.norm v : ℝ) ^ j) ≤ x),
      (Real.log (P.norm v : ℝ) : ℂ) * b v j

/-- Exact centered Dirichlet-logarithm partial sum
`∑_{q_v^j ≤ N, j ≥ 1} b(v, j) * q_v^{-j s} / j` defined directly from `b`. -/
noncomputable def eulerLogPartialOf (P : PrimeData) (b : P.Prime → ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ v ∈ P.primesUpTo (N : ℝ),
    ∑ j ∈ (Finset.Icc 1 (Nat.log 2 N)).filter (fun j => (P.norm v) ^ j ≤ N),
      b v j * ((P.norm v : ℂ) ^ (-(j : ℂ) * s)) / (j : ℂ)

/-- Exact `ℚ`-level weighted prime-power sum of an induced trace `indTrace p m`
(Section 3, Theorem 3.1 `ℚ → D` transfer). -/
noncomputable def rationalInducedWeightedSum (PQ : PrimeData) (indTrace : PQ.Prime → ℕ → ℂ)
    (x : ℝ) : ℂ :=
  ∑ p ∈ PQ.primesUpTo x,
    ∑ m ∈ (Finset.Icc 1 (Nat.log 2 (Nat.floor x))).filter (fun m => ((PQ.norm p : ℝ) ^ m) ≤ x),
      (Real.log (PQ.norm p : ℝ) : ℂ) * indTrace p m

/-- Ball-volume domination test data (Lemma 6.1): if a measure `ν` on a proper closed subgroup
`J ⊊ SO(3)` satisfies `ν(f) ≤ M * μ(f)` for continuous bump functions `f_r` supported in `B(2r)`
and equal to `1` on `B(r)`, while `μ(B(2r)) ≤ C * r³` and `ν(B(r)) ≥ c * r` (for small `r`),
then a contradiction ensues. -/
structure BallDominationData where
  M : ℝ
  hM_pos : 0 < M
  C : ℝ
  hC_pos : 0 < C
  c : ℝ
  hc_pos : 0 < c
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  nuBall : ℝ → ℝ
  muBall : ℝ → ℝ
  nuBump : ℝ → ℝ
  muBump : ℝ → ℝ
  hdom : ∀ r, 0 < r → r < r₀ → nuBump r ≤ M * muBump r
  hnu_lower : ∀ r, 0 < r → r < r₀ → c * r ≤ nuBall r
  hnu_mono : ∀ r, 0 < r → r < r₀ → nuBall r ≤ nuBump r
  hmu_mono : ∀ r, 0 < r → r < r₀ → muBump r ≤ muBall (2 * r)
  hmu_upper : ∀ r, 0 < r → r < r₀ → muBall (2 * r) ≤ C * (2 * r) ^ 3

/-- Data for conditional Haar convergence of a character `ψ` on a nonempty conjugacy-invariant
subset `B ⊆ Δ` (Theorem 1.3). -/
structure ConditionalHaarInput where
  piX : ℝ → ℝ
  sumPsiB : ℝ → ℂ
  sumOneB : ℝ → ℝ
  haarPsiB : ℂ
  haarOneB : ℝ
  hhaarOneB_pos : 0 < haarOneB
  hpi_pos : ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x, X₀ ≤ x → 0 < piX x
  herr_ratio : Filter.Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / piX x)
    Filter.atTop (nhds 0)
  herr_psi : IsO_SqrtLog (fun x => sumPsiB x - (piX x : ℂ) * haarPsiB)
  herr_one : IsO_SqrtLog (fun x => (sumOneB x : ℂ) - (piX x : ℂ) * (haarOneB : ℂ))

/-- Finite Euler-factor adjustment `∏_{v ∈ S} ((1 - q_v^{-s}) ^ e)⁻¹` reconciling two finite
excluded prime sets (Section 6 & Theorem 1.2, holomorphic nonvanishing unit on `Re s > 0`). -/
noncomputable def finiteEulerAdj (P : PrimeData) (S : Finset P.Prime) (e : ℕ) (s : ℂ) : ℂ :=
  ∏ v ∈ S, ((1 - (P.norm v : ℂ) ^ (-s)) ^ e)⁻¹

end MixedSatoTate
