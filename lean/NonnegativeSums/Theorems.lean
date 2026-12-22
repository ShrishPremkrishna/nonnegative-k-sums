import NonnegativeSums.Main

/-!
# The theorems near two and three blocks
-/

namespace NonnegativeSums

open Finset Filter Topology Function

/-- Two values, one on `T` and one outside. -/
def twoValues {n : ℕ} (T : Finset (Fin n)) (α β : ℝ) (i : Fin n) : ℝ := if i ∈ T then α else β

lemma sum_twoValues {n : ℕ} (T S : Finset (Fin n)) (α β : ℝ) :
    ∑ i ∈ S, twoValues T α β i = #(S ∩ T) * α + (#S - #(S ∩ T)) * β := by
  have h1 : ∑ i ∈ S, twoValues T α β i = ∑ i ∈ S, ((if i ∈ T then α - β else 0) + β) :=
    sum_congr rfl fun i _ => by unfold twoValues; split_ifs <;> ring
  rw [h1, sum_add_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

lemma nonneg_twoValues {n k : ℕ} (T : Finset (Fin n)) (α β : ℝ) (G : ℕ → Prop) [DecidablePred G]
    (h : ∀ c ≤ #T, c ≤ k → (0 ≤ (c : ℝ) * α + (k - c) * β ↔ G c)) :
    nonnegSets (twoValues T α β) k = family G T k := by
  refine filter_congr fun S hS => ?_
  have hSk := (mem_powersetCard.1 hS).2
  rw [sum_twoValues, hSk]
  exact h _ (card_le_card inter_subset_right) (by rw [← hSk]; exact card_le_card inter_subset_left)

lemma total_twoValues {n : ℕ} (T : Finset (Fin n)) (α β : ℝ) :
    ∑ i, twoValues T α β i = #T * α + (n - #T) * β := by
  rw [sum_twoValues, univ_inter, card_univ, Fintype.card_fin]

/-- A family that misses some `k`-set is smaller than the family of all `k`-sets. -/
lemma family_lt {n k : ℕ} {G : ℕ → Prop} [DecidablePred G] {T S : Finset (Fin n)} (hS : #S = k)
    (hG : ¬G #(S ∩ T)) : #(family G T k) < n.choose k := by
  have : #(powersetCard k (univ : Finset (Fin n))) = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← this]
  refine card_lt_card (filter_ssubset.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, hG⟩)

lemma exists_card {n t : ℕ} (h : t ≤ n) : ∃ T : Finset (Fin n), #T = t := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t) (by simpa using h)
  exact ⟨T, hT⟩

lemma none_lt {n k t : ℕ} (ht : 0 < t) (htn : t ≤ n) (hk : 0 < k) (hkn : k ≤ n) :
    (n - t).choose k < n.choose k := by
  obtain ⟨T, hT⟩ := exists_card htn
  obtain ⟨i, hi⟩ := card_pos.1 (hT ▸ ht)
  obtain ⟨S, hS, hSk⟩ := exists_superset_card_eq (s := {i}) (n := k) (by rw [card_singleton]; exact hk) (by simpa using hkn)
  have h1 := card_none (k := k) T
  rw [hT] at h1
  rw [← h1]
  refine family_lt hSk ?_
  exact (card_pos.2 ⟨i, mem_inter.2 ⟨hS (mem_singleton_self i), hi⟩⟩).ne'

lemma exists_disjoint {n k : ℕ} (T : Finset (Fin n)) (h : k + #T ≤ n) :
    ∃ S : Finset (Fin n), #S = k ∧ S ∩ T = ∅ := by
  obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq (s := Tᶜ) (n := k)
    (by rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨S, hSk, ?_⟩
  rw [← disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  exact fun i hi => mem_compl.1 (hS hi)

/-! ### Two blocks -/

/-- The core for `n` slightly larger than `2 k`. -/
lemma core_two : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → 2 * k < n →
    |(n : ℝ) - 2 * k| ≤ η * k → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → x ≠ 0 →
      #(nonnegSets x k) ≤ (n - 2).choose k →
        ∃ T : Finset (Fin n), #T = 2 ∧ nonnegSets x k = family (· = 0) T k :=
  finite_of_sequences two_pos 2 (· = 0) (fun k n => 2 * k < n) (fun n k => (n - 2).choose k)
    fun l _ _ _ h0 h1 hN hb hlt hcount => two_blocks l h0 h1 hN hb hlt hcount

theorem aboveTwoTheorem : AboveTwoTheorem := by
  obtain ⟨η, hη, -, k₀, hcore⟩ := core_two
  refine ⟨η, hη, max k₀ 1, fun k n hk hlt hle => ⟨fun x hx => ?_, fun T hT => ?_⟩⟩
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    exact equality_cases (G := (· = 0)) (by omega) (fun T hT => by rw [card_none, hT])
      (none_lt two_pos (by omega) hk1 (by omega))
      (hcore k n ((le_max_left _ _).trans hk) hlt (by
        have : (2 * k : ℝ) < n := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith)) x hx
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hn : (2 * k : ℝ) < n := by exact_mod_cast hlt
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    refine ⟨twoValues T (-(n - 2)) 2, ?_, nonneg_twoValues T _ _ (· = 0) fun c hc _ => ?_⟩
    · rw [total_twoValues, hT]; push_cast; linarith
    · constructor
      · intro h
        by_contra h0
        have : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        nlinarith
      · rintro rfl; push_cast; linarith

lemma sum_compl_neg {n : ℕ} {x : Fin n → ℝ} (h : ∑ i, x i = 0) (S : Finset (Fin n)) :
    ∑ i ∈ Sᶜ, (-x) i = ∑ i ∈ S, x i := by
  have := sum_add_sum_compl S x
  simp only [Pi.neg_apply, sum_neg_distrib]; linarith

lemma containing_eq {n k : ℕ} {T : Finset (Fin n)} (hT : #T = 2) :
    containing T k = family (· = 2) T k := by
  refine filter_congr fun S _ => ?_
  constructor
  · intro h; rw [inter_eq_right.2 h, hT]
  · intro h
    exact inter_eq_right.1 (eq_of_subset_of_card_le inter_subset_right (by rw [h, hT]))

theorem belowTwoTheorem : BelowTwoTheorem := by
  obtain ⟨η, hη, -, k₀, hcore⟩ := core_two
  refine ⟨η, hη, max k₀ 2, fun k n m hkm hm hlt hle => ?_⟩
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  have hcont := fun (T : Finset (Fin n)) (hT : #T = 2) => containing_eq (k := k) hT
  refine ⟨fun x hx => ?_, fun T hT => ?_⟩
  · have hmain := equality_cases (n := n) (k := k) (t := 2) (c := (n - 2).choose (k - 2)) (G := (· = 2))
      (by omega) (fun T hT => by
        have := card_all (k := k) T (by omega)
        simp only [hT] at this; exact this) (by
        obtain ⟨T, hT⟩ := exists_card (n := n) (t := 2) (by omega)
        obtain ⟨S, hS, hST⟩ := exists_disjoint (k := k) T (by omega)
        have h1 := card_all (k := k) T (by omega)
        simp only [hT] at h1
        rw [← h1]
        exact family_lt hS (by rw [hST]; simp)) (by
        intro y hy hyne hcount
        have hbij : #(nonnegSets (-y) m) = #(nonnegSets y k) := by
          refine card_equiv (compl_involutive (α := Finset (Fin n))).toPerm fun S => ?_
          simp only [nonnegSets, mem_filter, mem_powersetCard, subset_univ, true_and, Involutive.coe_toPerm]
          have h2 := sum_compl_neg hy Sᶜ
          rw [compl_compl] at h2
          rw [h2, card_compl, Fintype.card_fin]
          have h3 : #S ≤ n := (card_le_univ S).trans (by simp)
          refine and_congr_left fun _ => ?_
          omega
        have h4 : (n - 2).choose (k - 2) = (n - 2).choose m := by
          rw [← Nat.choose_symm (by omega : m ≤ n - 2)]; congr 1; omega
        obtain ⟨T, hT, hfam⟩ := hcore m n ((le_max_left _ _).trans hm) hlt (by
            have : (2 * m : ℝ) < n := by exact_mod_cast hlt
            rw [abs_of_pos (by linarith)]; linarith) (-y) (by simp [hy]) (neg_ne_zero.2 hyne)
          (by rw [hbij, ← h4]; exact hcount)
        refine ⟨T, hT, ?_⟩
        ext S
        have h5 := Finset.ext_iff.1 hfam Sᶜ
        simp only [nonnegSets, family, mem_filter, mem_powersetCard, subset_univ, true_and] at h5 ⊢
        rw [sum_compl_neg hy, card_compl, Fintype.card_fin] at h5
        have h6 : #S ≤ n := (card_le_univ S).trans (by simp)
        refine and_congr_right fun hS => ?_
        have h7 : n - #S = m := by omega
        have h8 : #(Sᶜ ∩ T) + #(S ∩ T) = 2 := by
          have := card_sdiff_add_card_inter T S
          rw [hT, sdiff_eq_inter_compl, inter_comm T, inter_comm T] at this
          exact this
        have h9 := h5
        rw [h7] at h9
        simp only [true_and] at h9
        rw [h9]; omega) x hx
    refine ⟨hmain.1, hmain.2.trans ⟨?_, ?_⟩⟩
    · rintro ⟨T, hT, h⟩; exact ⟨T, hT, by rw [h, hcont T hT]⟩
    · rintro ⟨T, hT, h⟩; exact ⟨T, hT, by rw [h, hcont T hT]⟩
  · have hn : (2 * m : ℝ) < n := by exact_mod_cast hlt
    have hkmr : (k : ℝ) + m = n := by exact_mod_cast hkm
    have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    refine ⟨twoValues T (n - 2) (-2), ?_, ?_⟩
    · rw [total_twoValues, hT]; push_cast; linarith
    · rw [hcont T hT]
      refine nonneg_twoValues T _ _ (· = 2) fun c hc _ => ?_
      rw [hT] at hc
      have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
        constructor
        · intro h; exfalso; linarith
        · intro h; exact absurd h (by norm_num)
      · push_cast
        constructor
        · intro h; exfalso; linarith
        · intro h; exact absurd h (by norm_num)
      · push_cast
        exact ⟨fun _ => trivial, fun _ => by linarith⟩

/-! ### Three blocks -/

theorem aboveThreeTheorem : AboveThreeTheorem := by
  obtain ⟨η, hη, -, k₀, hcore⟩ := finite_of_sequences three_pos 3 (· = 0) (fun k n => 3 * k < n)
    (fun n k => (n - 3).choose k)
    fun l _ _ _ h0 h1 hN hb hlt hcount => three_blocks_above l h0 h1 hN hb hlt hcount
  refine ⟨η, hη, max k₀ 1, fun k n hk hlt hle => ⟨fun x hx => ?_, fun T hT => ?_⟩⟩
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    exact equality_cases (G := (· = 0)) (by omega) (fun T hT => by rw [card_none, hT])
      (none_lt three_pos (by omega) hk1 (by omega))
      (hcore k n ((le_max_left _ _).trans hk) hlt (by
        have : (3 * k : ℝ) < n := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith)) x hx
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hn : (3 * k : ℝ) < n := by exact_mod_cast hlt
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    refine ⟨twoValues T (-(n - 3)) 3, ?_, nonneg_twoValues T _ _ (· = 0) fun c hc _ => ?_⟩
    · rw [total_twoValues, hT]; push_cast; linarith
    · constructor
      · intro h
        by_contra h0
        have : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        nlinarith
      · rintro rfl; push_cast; linarith

theorem belowThreeTheorem : BelowThreeTheorem := by
  obtain ⟨η, hη, hη1, k₀, hcore⟩ := finite_of_sequences three_pos 3 (2 ≤ ·) (fun k n => n < 3 * k)
    (fun n k => 3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3))
    fun l _ _ _ h0 h1 hN hb _ hcount => three_blocks_below l h0 h1 hN hb (hcount.mono fun j h => by
      refine h.trans (le_of_eq ?_)
      unfold weight; push_cast; ring)
  refine ⟨η, hη, max k₀ 4, fun k n hk hlt hle => ?_⟩
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hn2 : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine ⟨fun x hx => ?_, fun T hT => ?_⟩
  · exact equality_cases (G := (2 ≤ ·)) (by omega) (fun T hT => card_two_of_three T hT (by omega)) (by
        obtain ⟨T, hT⟩ := exists_card (n := n) (t := 3) (by omega)
        obtain ⟨S, hS, hST⟩ := exists_disjoint (k := k) T (by omega)
        rw [← card_two_of_three T hT (by omega)]
        exact family_lt hS (by rw [hST]; simp))
      (hcore k n ((le_max_left _ _).trans hk) hlt (by
        have : (n : ℝ) < 3 * k := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith)) x hx
  · have hn : (n : ℝ) < 3 * k := by exact_mod_cast hlt
    have hn2r : (2 * k : ℝ) ≤ n := by exact_mod_cast hn2
    refine ⟨twoValues T (n - 3) (-3), ?_, nonneg_twoValues T _ _ (2 ≤ ·) fun c hc _ => ?_⟩
    · rw [total_twoValues, hT]; push_cast; linarith
    · constructor
      · intro h
        by_contra h0
        have : (c : ℝ) ≤ 1 := by exact_mod_cast (by omega : c ≤ 1)
        have h0c := Nat.cast_nonneg (α := ℝ) c
        nlinarith
      · intro h
        have : (2 : ℝ) ≤ c := by exact_mod_cast h
        nlinarith

end NonnegativeSums
