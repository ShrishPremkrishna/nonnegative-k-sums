import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nonnegative sums of `k` out of `n` reals when `n` is close to `2 k` or `3 k`

Definitions and statements only. A list of `n` reals is a function `x : Fin n → ℝ`, and a `k`-set is a
subset of `Fin n` with `k` elements.
-/

namespace NonnegativeSums

open Finset

/-- The `k`-sets with nonnegative sum. -/
noncomputable def nonnegSets {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => 0 ≤ ∑ i ∈ S, x i

/-- The `k`-sets that avoid `T`. -/
def avoiding {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => (S ∩ T).card = 0

/-- The `k`-sets with at least two elements in `T`. -/
def atLeastTwo {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => 2 ≤ (S ∩ T).card

/-- The `k`-sets that contain `T`. -/
def containing {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => T ⊆ S

/-- The theorem for `n` slightly larger than `2 k`: the least number of nonnegative `k`-sums is
`C(n - 2, k)`. Equality holds only for the families of all `k`-sets that avoid a pair, and each of these
families occurs. -/
def AboveTwoTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → 2 * k < n → (n : ℝ) ≤ (2 + η) * k →
    (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
      (n - 2).choose k ≤ (nonnegSets x k).card ∧
      ((nonnegSets x k).card = (n - 2).choose k ↔
        ∃ T : Finset (Fin n), T.card = 2 ∧ nonnegSets x k = avoiding T k)) ∧
    ∀ T : Finset (Fin n), T.card = 2 →
      ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ nonnegSets x k = avoiding T k

/-- The theorem for `n` slightly smaller than `2 k`, with `m` for `n - k`: the least number is
`C(n - 2, k - 2)`. Equality holds only for the families of all `k`-sets that contain a pair, and each of
these families occurs. -/
def BelowTwoTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n m : ℕ, k + m = n → k₀ ≤ m → 2 * m < n → (n : ℝ) ≤ (2 + η) * m →
    (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
      (n - 2).choose (k - 2) ≤ (nonnegSets x k).card ∧
      ((nonnegSets x k).card = (n - 2).choose (k - 2) ↔
        ∃ T : Finset (Fin n), T.card = 2 ∧ nonnegSets x k = containing T k)) ∧
    ∀ T : Finset (Fin n), T.card = 2 →
      ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ nonnegSets x k = containing T k

/-- The theorem for `n` slightly larger than `3 k`: the least number of nonnegative `k`-sums is
`C(n - 3, k)`. Equality holds only for the families of all `k`-sets that avoid a triple, and each of these
families occurs. -/
def AboveThreeTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → 3 * k < n → (n : ℝ) ≤ (3 + η) * k →
    (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
      (n - 3).choose k ≤ (nonnegSets x k).card ∧
      ((nonnegSets x k).card = (n - 3).choose k ↔
        ∃ T : Finset (Fin n), T.card = 3 ∧ nonnegSets x k = avoiding T k)) ∧
    ∀ T : Finset (Fin n), T.card = 3 →
      ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ nonnegSets x k = avoiding T k

/-- The theorem for `n` slightly smaller than `3 k`: the least number is
`3 C(n - 3, k - 2) + C(n - 3, k - 3)`. Equality holds only for the families of all `k`-sets with at least
two elements in a triple, and each of these families occurs. -/
def BelowThreeTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → n < 3 * k → (3 - η) * k ≤ (n : ℝ) →
    (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
      3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3) ≤ (nonnegSets x k).card ∧
      ((nonnegSets x k).card = 3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3) ↔
        ∃ T : Finset (Fin n), T.card = 3 ∧ nonnegSets x k = atLeastTwo T k)) ∧
    ∀ T : Finset (Fin n), T.card = 3 →
      ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ nonnegSets x k = atLeastTwo T k

/-- Nonnegative weights on the edges in `F` whose sum at every vertex is one. -/
def HasPerfectFractionalMatching {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Finset (Fin n) → ℝ, (∀ S ∈ F, 0 ≤ w S) ∧ ∀ i, ∑ S ∈ F.filter (fun S => i ∈ S), w S = 1

/-- For `n` slightly larger than `3 k`, a family of `k`-sets without a perfect fractional matching has at
most `C(n, k) - C(n - 3, k)` members, with equality exactly for the families of all `k`-sets that meet a
triple. -/
def AboveThreeMatchingTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → 3 * k < n → (n : ℝ) ≤ (3 + η) * k →
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)),
      (¬HasPerfectFractionalMatching F → F.card + (n - 3).choose k ≤ n.choose k) ∧
      (¬HasPerfectFractionalMatching F ∧ F.card + (n - 3).choose k = n.choose k ↔
        ∃ T : Finset (Fin n), T.card = 3 ∧ F = powersetCard k univ \ avoiding T k)

/-- For `n` slightly smaller than `3 k`, a family of `k`-sets without a perfect fractional matching has at
most `C(n, k) - 3 C(n - 3, k - 2) - C(n - 3, k - 3)` members, with equality exactly for the families of all
`k`-sets with at most one element in a triple. -/
def BelowThreeMatchingTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → n < 3 * k → (3 - η) * k ≤ (n : ℝ) →
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)),
      (¬HasPerfectFractionalMatching F →
        F.card + (3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3)) ≤ n.choose k) ∧
      (¬HasPerfectFractionalMatching F ∧
          F.card + (3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3)) = n.choose k ↔
        ∃ T : Finset (Fin n), T.card = 3 ∧ F = powersetCard k univ \ atLeastTwo T k)

end NonnegativeSums
