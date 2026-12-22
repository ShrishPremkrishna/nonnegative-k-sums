import NonnegativeSums.PairMatchingStatement
import NonnegativeSums.Theorems
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Perfect fractional matchings

A family of `k`-sets has no perfect fractional matching if and only if some population of nonnegative total
has a negative sum on each of its members.
-/

namespace NonnegativeSums

open Finset

/-- The indicator vector of a set. -/
def ind {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

lemma ind_injective {n : ℕ} : Function.Injective (ind (n := n)) := by
  intro S S' h
  ext i
  have := congrFun h i
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all [ind]

/-- Separation. -/
lemma exists_negative {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ powersetCard k univ) (h : ¬HasPerfectFractionalMatching F) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ ∀ S ∈ F, ∑ i ∈ S, x i < 0 := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let v : Fin n → ℝ := fun _ => k / n
  have hv : v ∉ convexHull ℝ ((F.image ind : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    intro hv
    obtain ⟨w, hw0, -, hw⟩ := Finset.mem_convexHull'.1 hv
    refine h ⟨fun S => n / k * w (ind S), fun S hS => ?_, fun i => ?_⟩
    · exact mul_nonneg (by positivity) (hw0 _ (mem_image_of_mem _ hS))
    · have h1 := congrFun hw i
      rw [sum_image fun _ _ _ _ h => ind_injective h, Finset.sum_apply] at h1
      have h2 : ∑ S ∈ F, (w (ind S) • ind S) i = ∑ S ∈ F with i ∈ S, w (ind S) := by
        rw [sum_filter]
        exact sum_congr rfl fun S _ => by simp [ind]
      rw [h2] at h1
      rw [← mul_sum, h1]
      simp only [v]; field_simp
  obtain ⟨f, u, hfv, hfS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((F.image ind).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hv
  let y : Fin n → ℝ := fun i => f (Pi.single i 1)
  have hf : ∀ z : Fin n → ℝ, f z = ∑ i, z i * y i := by
    intro z
    conv_lhs => rw [← univ_sum_single z]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (Pi.single i (z i) : Fin n → ℝ) = z i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  set μ := (∑ i, y i) / n
  refine ⟨fun i => μ - y i, ?_, fun S hS => ?_⟩
  · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ]; field_simp; ring
  · have h1 := hfS (ind S) (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hS)))
    rw [hf] at h1 hfv
    have h2 : ∑ i, ind S i * y i = ∑ i ∈ S, y i := by simp [ind]
    have h3 : ∑ i, v i * y i = k * μ := by
      simp only [v, μ]; rw [← mul_sum]; ring
    rw [sum_sub_distrib, sum_const, (mem_powersetCard.1 (hF hS)).2, nsmul_eq_mul]
    linarith

lemma no_matching {n : ℕ} (hn : 0 < n) {F : Finset (Finset (Fin n))} {x : Fin n → ℝ} (hx : 0 ≤ ∑ i, x i)
    (h : ∀ S ∈ F, ∑ i ∈ S, x i < 0) : ¬HasPerfectFractionalMatching F := by
  rintro ⟨w, hw0, hw⟩
  have h1 : ∑ S ∈ F, w S * ∑ i ∈ S, x i = ∑ i, x i := by
    calc ∑ S ∈ F, w S * ∑ i ∈ S, x i = ∑ S ∈ F, ∑ i, if i ∈ S then w S * x i else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [mul_sum, sum_ite_mem, univ_inter]
      _ = ∑ i, ∑ S ∈ F with i ∈ S, w S * x i := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_filter _ _).symm
      _ = ∑ i, x i := sum_congr rfl fun i _ => by rw [← sum_mul, hw i, one_mul]
  have h2 : ∀ S ∈ F, w S * ∑ i ∈ S, x i ≤ 0 := fun S hS =>
    mul_nonpos_of_nonneg_of_nonpos (hw0 S hS) (h S hS).le
  have h3 : ∑ S ∈ F, w S * ∑ i ∈ S, x i = 0 := le_antisymm (sum_nonpos h2) (by rw [h1]; exact hx)
  have h4 : ∀ S ∈ F, w S = 0 := by
    intro S hS
    have := (sum_eq_zero_iff_of_nonpos h2).1 h3 S hS
    exact (mul_eq_zero.1 this).resolve_right (h S hS).ne
  have h5 := hw ⟨0, hn⟩
  rw [sum_eq_zero fun S hS => h4 S (mem_filter.1 hS).1] at h5
  exact zero_ne_one h5

/-- The statement for matchings from the statement for sums. -/
lemma matching_of_sums {n k t c : ℕ} (hn : 0 < n) (hk : 0 < k) {G : ℕ → Prop} [DecidablePred G]
    (h1 : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → c ≤ #(nonnegSets x k) ∧ (#(nonnegSets x k) = c ↔
      ∃ T : Finset (Fin n), #T = t ∧ nonnegSets x k = family G T k))
    (h2 : ∀ T : Finset (Fin n), #T = t → ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ nonnegSets x k = family G T k)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ powersetCard k univ) :
    (¬HasPerfectFractionalMatching F → #F + c ≤ n.choose k) ∧
    (¬HasPerfectFractionalMatching F ∧ #F + c = n.choose k ↔
      ∃ T : Finset (Fin n), #T = t ∧ F = powersetCard k univ \ family G T k) := by
  have hall : #(powersetCard k (univ : Finset (Fin n))) = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hsub : ∀ x : Fin n → ℝ, nonnegSets x k ⊆ powersetCard k univ := fun x => filter_subset _ _
  have key : ¬HasPerfectFractionalMatching F → ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧
      F ⊆ powersetCard k univ \ nonnegSets x k := by
    intro h
    obtain ⟨x, hx, hneg⟩ := exists_negative hn hk hF h
    exact ⟨x, hx.ge, fun S hS => mem_sdiff.2 ⟨hF hS, fun h => absurd (mem_filter.1 h).2 (not_le.2 (hneg S hS))⟩⟩
  have hcard : ∀ x : Fin n → ℝ, #(powersetCard k (univ : Finset (Fin n)) \ nonnegSets x k) +
      #(nonnegSets x k) = n.choose k := by
    intro x
    rw [card_sdiff_add_card_eq_card (hsub x), hall]
  refine ⟨fun h => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hFx⟩ := key h
    have := card_le_card hFx
    have := hcard x
    have := (h1 x hx).1
    omega
  · rintro ⟨h, he⟩
    obtain ⟨x, hx, hFx⟩ := key h
    have h3 := card_le_card hFx
    have h4 := hcard x
    have h5 := (h1 x hx).1
    obtain ⟨T, hT, hfam⟩ := (h1 x hx).2.1 (by omega)
    refine ⟨T, hT, ?_⟩
    rw [← hfam]
    exact eq_of_subset_of_card_le hFx (by omega)
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨x, hx, hfam⟩ := h2 T hT
    have h3 := (h1 x hx).2.2 ⟨T, hT, hfam⟩
    have h4 := hcard x
    rw [hfam] at h3 h4
    refine ⟨no_matching hn hx fun S hS => ?_, by omega⟩
    obtain ⟨h5, h6⟩ := mem_sdiff.1 hS
    rw [← hfam] at h6
    by_contra hcon
    exact h6 (mem_filter.2 ⟨h5, not_lt.1 hcon⟩)

theorem aboveThreeMatchingTheorem : AboveThreeMatchingTheorem := by
  obtain ⟨η, hη, k₀, h⟩ := aboveThreeTheorem
  refine ⟨η, hη, max k₀ 1, fun k n hk hlt hle F hF => ?_⟩
  obtain ⟨h1, h2⟩ := h k n ((le_max_left _ _).trans hk) hlt hle
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  exact matching_of_sums (G := (· = 0)) (by omega) hk1 h1 h2 hF

theorem belowThreeMatchingTheorem : BelowThreeMatchingTheorem := by
  obtain ⟨η, hη, k₀, h⟩ := belowThreeTheorem
  refine ⟨min η 1, lt_min hη one_pos, max k₀ 1, fun k n hk hlt hle F hF => ?_⟩
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h3 := min_le_left η 1
  have h4 := min_le_right η 1
  obtain ⟨h1, h2⟩ := h k n ((le_max_left _ _).trans hk) hlt (by nlinarith)
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by nlinarith
    exact_mod_cast this
  exact matching_of_sums (G := (2 ≤ ·)) hn hk1 h1 h2 hF

theorem aboveTwoMatchingTheorem : AboveTwoMatchingTheorem := by
  obtain ⟨η, hη, k₀, h⟩ := aboveTwoTheorem
  refine ⟨η, hη, max k₀ 1, fun k n hk hlt hle F hF => ?_⟩
  obtain ⟨h1, h2⟩ := h k n ((le_max_left _ _).trans hk) hlt hle
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  exact matching_of_sums (G := (· = 0)) (by omega) hk1 h1 h2 hF

theorem belowTwoMatchingTheorem : BelowTwoMatchingTheorem := by
  obtain ⟨η, hη, k₀, h⟩ := belowTwoTheorem
  refine ⟨η, hη, k₀, fun k n m hkm hm hlt hle F hF => ?_⟩
  obtain ⟨h1, h2⟩ := h k n m hkm hm hlt hle
  have hfam : ∀ T : Finset (Fin n), #T = 2 → (powersetCard k univ).filter (fun S => #(S ∩ T) ≤ 1) =
      powersetCard k univ \ family (· = 2) T k := by
    intro T hT
    ext S
    have h3 : #(S ∩ T) ≤ 2 := hT ▸ card_le_card inter_subset_right
    simp only [family, mem_filter, mem_sdiff, not_and]
    refine and_congr_right fun hS => ⟨fun h4 _ => by omega, fun h4 => ?_⟩
    have := h4 hS
    omega
  obtain ⟨h3, h4⟩ := matching_of_sums (G := (· = 2)) (t := 2) (by omega) (by omega)
    (fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.trans (exists_congr fun T => and_congr_right fun hT => by
      rw [containing_eq hT])⟩)
    (fun T hT => by
      obtain ⟨x, hx, hxT⟩ := h2 T hT
      exact ⟨x, hx, by rw [hxT, containing_eq hT]⟩) hF
  exact ⟨h3, h4.trans (exists_congr fun T => and_congr_right fun hT => by rw [hfam T hT])⟩

end NonnegativeSums
