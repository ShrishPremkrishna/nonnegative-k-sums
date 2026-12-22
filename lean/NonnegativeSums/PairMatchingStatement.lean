import NonnegativeSums.Statement

/-!
# Perfect fractional matchings when `n` is close to `2 k`, statements only
-/

namespace NonnegativeSums

open Finset

/-- For `n` slightly larger than `2 k`, a family of `k`-sets without a perfect fractional matching has at
most `C(n, k) - C(n - 2, k)` members, with equality exactly for the families of all `k`-sets that meet a
pair. -/
def AboveTwoMatchingTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → 2 * k < n → (n : ℝ) ≤ (2 + η) * k →
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)),
      (¬HasPerfectFractionalMatching F → F.card + (n - 2).choose k ≤ n.choose k) ∧
      (¬HasPerfectFractionalMatching F ∧ F.card + (n - 2).choose k = n.choose k ↔
        ∃ T : Finset (Fin n), T.card = 2 ∧ F = powersetCard k univ \ avoiding T k)

/-- For `n` slightly smaller than `2 k`, with `m` for `n - k`, a family of `k`-sets without a perfect
fractional matching has at most `C(n, k) - C(n - 2, k - 2)` members, with equality exactly for the families
of all `k`-sets with at most one element in a pair. -/
def BelowTwoMatchingTheorem : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k n m : ℕ, k + m = n → k₀ ≤ m → 2 * m < n → (n : ℝ) ≤ (2 + η) * m →
    ∀ F ⊆ powersetCard k (univ : Finset (Fin n)),
      (¬HasPerfectFractionalMatching F → F.card + (n - 2).choose (k - 2) ≤ n.choose k) ∧
      (¬HasPerfectFractionalMatching F ∧ F.card + (n - 2).choose (k - 2) = n.choose k ↔
        ∃ T : Finset (Fin n), T.card = 2 ∧
          F = (powersetCard k univ).filter fun S => (S ∩ T).card ≤ 1)

end NonnegativeSums
