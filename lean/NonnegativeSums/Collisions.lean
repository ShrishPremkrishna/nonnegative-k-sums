import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Colourings with prescribed colour sums

Each entry of a list of nonzero reals gets one of three colours. We bound the number of colourings that
give prescribed sums in the three colours, by counting pairs of colourings with equal sums.
-/

namespace NonnegativeSums

open Finset

/-- The number `a` in colour `c`. -/
def pt (a : ℝ) (c : Fin 3) : Fin 3 → ℝ := fun j => if j = c then a else 0

/-- The sums in the three colours. -/
def colourSums {m : ℕ} (a : Fin m → ℝ) (s : Fin m → Fin 3) : Fin 3 → ℝ := fun j => ∑ i, pt (a i) (s i) j

/-- The number of colourings with sums `t`. -/
noncomputable def hits {m : ℕ} (a : Fin m → ℝ) (t : Fin 3 → ℝ) : ℕ := #{s | colourSums a s = t}

/-- The number of pairs of colourings with equal sums. -/
noncomputable def collisions {m : ℕ} (a : Fin m → ℝ) : ℕ :=
  #{p : (Fin m → Fin 3) × (Fin m → Fin 3) | colourSums a p.1 = colourSums a p.2}

lemma collisions_eq {A G : Type*} [Fintype A] [DecidableEq A] [DecidableEq G] (f : A → G) (I : Finset G)
    (hI : ∀ x, f x ∈ I) :
    #{p : A × A | f p.1 = f p.2} = ∑ u ∈ I, #{x | f x = u} ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := I) fun p _ => hI p.1]
  refine sum_congr rfl fun u _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_product]
  exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩

/-- Cauchy's inequality for the number of solutions of `f x + g y = t`. -/
lemma card_add_eq_sq_le {A B G : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [AddCommGroup G] [DecidableEq G] (f : A → G) (g : B → G) (t : G) :
    #{p : A × B | f p.1 + g p.2 = t} ^ 2 ≤
      #{p : A × A | f p.1 = f p.2} * #{p : B × B | g p.1 = g p.2} := by
  let I : Finset G := univ.image f ∪ univ.image fun y => t - g y
  have h1 : #{p : A × B | f p.1 + g p.2 = t} = ∑ u ∈ I, #{x | f x = u} * #{y | t - g y = u} := by
    rw [card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := I)
      fun p _ => mem_union_left _ (mem_image_of_mem f (mem_univ _))]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h', by rw [← h, ← h']; abel⟩
    · rintro ⟨h, h'⟩; exact ⟨by rw [h, ← h']; abel, h⟩
  have h2 : #{p : B × B | g p.1 = g p.2} = #{p : B × B | t - g p.1 = t - g p.2} := by simp
  rw [h1, h2, collisions_eq f I fun x => mem_union_left _ (mem_image_of_mem f (mem_univ _)),
    collisions_eq (fun y => t - g y) I
      fun x => mem_union_right _ (mem_image_of_mem (fun y => t - g y) (mem_univ _))]
  have := sum_mul_sq_le_sq_mul_sq I (fun u => (#{x | f x = u} : ℝ)) fun u => (#{y | t - g y = u} : ℝ)
  exact_mod_cast this

lemma colourSums_append {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (s : Fin m → Fin 3)
    (s' : Fin n → Fin 3) :
    colourSums (Fin.append a b) (Fin.append s s') = colourSums a s + colourSums b s' := by
  funext j
  simp [colourSums, Fin.sum_univ_add]

lemma hits_append_sq_le {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (t : Fin 3 → ℝ) :
    hits (Fin.append a b) t ^ 2 ≤ collisions a * collisions b := by
  refine le_trans (le_of_eq ?_) (card_add_eq_sq_le (colourSums a) (colourSums b) t)
  congr 1
  refine (card_equiv (Fin.appendEquiv m n) fun p => ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  rw [← colourSums_append]; rfl

/-! ### Two numbers -/

/-- The change of the colour sums, in units of one number, when its colour goes from `d` to `c`. -/
def move (c d j : Fin 3) : ℤ := (if j = c then 1 else 0) - if j = d then 1 else 0

/-- Pairs of colourings of two numbers. -/
abbrev Quad := (Fin 3 × Fin 3) × Fin 3 × Fin 3

/-- The change of the colour sums for the numbers `p` and `q`. -/
def jump (p q : ℤ) (x : Quad) (j : Fin 3) : ℤ := p * move x.1.1 x.1.2 j + q * move x.2.1 x.2.2 j

/-- The same change for real numbers. -/
def realJump (a b : ℝ) (x : Quad) (j : Fin 3) : ℝ := a * move x.1.1 x.1.2 j + b * move x.2.1 x.2.2 j

/-- The ratios at which two different choices can lead to the same change. -/
def ratios : List (ℤ × ℤ) := [(1, 1), (1, -1), (2, 1), (2, -1), (1, 2), (1, -2)]

lemma ratio_cases : ∀ x y : Quad, ∀ j, (move x.1.1 x.1.2 j - move y.1.1 y.1.2 j = 0 ∧
      move x.2.1 x.2.2 j - move y.2.1 y.2.2 j = 0) ∨
    ((move x.1.1 x.1.2 j - move y.1.1 y.1.2 j = 0) ≠ (move x.2.1 x.2.2 j - move y.2.1 y.2.2 j = 0)) ∨
    ∃ r ∈ ratios, r.1 * (move x.1.1 x.1.2 j - move y.1.1 y.1.2 j) =
      -r.2 * (move x.2.1 x.2.2 j - move y.2.1 y.2.2 j) ∧
      move x.2.1 x.2.2 j - move y.2.1 y.2.2 j ≠ 0 := by
  have key : ∀ A B : ℤ, A ∈ Finset.Icc (-2) 2 → B ∈ Finset.Icc (-2) 2 → (A = 0 ∧ B = 0) ∨
      ((A = 0) ≠ (B = 0)) ∨ ∃ r ∈ ratios, r.1 * A = -r.2 * B ∧ B ≠ 0 := by
    intro A B hA hB
    fin_cases hA <;> fin_cases hB <;> simp [ratios]
  have hm : ∀ c d c' d' j : Fin 3, move c d j - move c' d' j ∈ Finset.Icc (-2 : ℤ) 2 := by decide
  exact fun x y j => key _ _ (hm _ _ _ _ _) (hm _ _ _ _ _)

/-- Finite check: at each ratio, few choices lead to the same change. -/
lemma jump_count : ∀ r ∈ ratios, ∀ y : Quad,
    #{x : Quad | jump r.1 r.2 x = jump r.1 r.2 y} ≤
      if jump r.1 r.2 y = 0 then (if r.1 ^ 2 = r.2 ^ 2 then 15 else 9)
      else if r.1 ^ 2 = r.2 ^ 2 then 8 else 4 := by
  decide +kernel

/-- Finite check: pairs of choices that lead to the same change. -/
lemma jump_pairs : ∀ r ∈ ratios,
    ∑ y : Quad, #{x : Quad | jump r.1 r.2 x = jump r.1 r.2 y} ≤ 639 := by
  decide +kernel

/-- Every pair of nonzero reals behaves like one of the six ratios. -/
lemma exists_ratio {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ r ∈ ratios, (r.1 ^ 2 = r.2 ^ 2 → |a| = |b|) ∧
      (∀ x y : Quad, realJump a b x = realJump a b y → jump r.1 r.2 x = jump r.1 r.2 y) ∧
      ∀ x : Quad, realJump a b x ≠ 0 → jump r.1 r.2 x ≠ 0 := by
  by_cases h : ∃ r ∈ ratios, (r.2 : ℝ) * a = r.1 * b
  · obtain ⟨r, hr, he⟩ := h
    have hr0 : (r.1 : ℝ) ≠ 0 ∧ (r.2 : ℝ) ≠ 0 := by
      have : ∀ r ∈ ratios, r.1 ≠ 0 ∧ r.2 ≠ 0 := by decide
      exact ⟨by exact_mod_cast (this r hr).1, by exact_mod_cast (this r hr).2⟩
    have hj : ∀ x j, (r.2 : ℝ) * realJump a b x j = b * (jump r.1 r.2 x j : ℤ) := by
      intro x j
      simp only [realJump, jump]
      push_cast
      linear_combination (move x.1.1 x.1.2 j : ℝ) * he
    refine ⟨r, hr, fun h => ?_, fun x y hxy => ?_, fun x hx h0 => hx ?_⟩
    · have h1 : (r.1 : ℝ) ^ 2 = (r.2 : ℝ) ^ 2 := by exact_mod_cast h
      have h2 : (r.2 : ℝ) ^ 2 * a ^ 2 = (r.2 : ℝ) ^ 2 * b ^ 2 := by
        rw [← mul_pow, he, mul_pow, h1]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (mul_left_cancel₀ (pow_ne_zero 2 hr0.2) h2)
    · funext j
      have h1 := hj x j
      rw [hxy, hj y j] at h1
      exact_mod_cast (mul_left_cancel₀ hb h1).symm
    · funext j
      have h1 := hj x j
      rw [h0] at h1
      simpa [hr0.2] using h1
  · push Not at h
    have hsame : ∀ x y : Quad, realJump a b x = realJump a b y →
        ∀ j, move x.1.1 x.1.2 j = move y.1.1 y.1.2 j ∧ move x.2.1 x.2.2 j = move y.2.1 y.2.2 j := by
      intro x y hxy j
      have h1 := congrFun hxy j
      simp only [realJump] at h1
      set A := move x.1.1 x.1.2 j - move y.1.1 y.1.2 j with hA
      set B := move x.2.1 x.2.2 j - move y.2.1 y.2.2 j with hB
      have h2 : a * (A : ℝ) + b * (B : ℝ) = 0 := by
        rw [hA, hB]; push_cast; linear_combination h1
      rcases ratio_cases x y j with h0 | h0 | ⟨r, hr, h0, hB0⟩
      · constructor
        · have := h0.1; omega
        · have := h0.2; omega
      · exfalso
        apply h0
        rw [← hA, ← hB]
        refine propext ⟨fun hA0 => ?_, fun hB0 => ?_⟩
        · rw [hA0] at h2; simpa [hb] using h2
        · rw [hB0] at h2; simpa [ha] using h2
      · exfalso
        apply h r hr
        have h3 : (r.1 : ℝ) * A = -r.2 * B := by exact_mod_cast h0
        have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB0
        apply mul_right_cancel₀ hB'
        linear_combination a * h3 - (r.1 : ℝ) * h2
    refine ⟨(2, 1), by decide, by norm_num, fun x y hxy => ?_, fun x hx h0 => hx ?_⟩
    · funext j
      simp only [jump, (hsame x y hxy j).1, (hsame x y hxy j).2]
    · have : ∀ x : Quad, jump 2 1 x = 0 → ∀ j, move x.1.1 x.1.2 j = 0 ∧ move x.2.1 x.2.2 j = 0 := by
        decide +kernel
      funext j
      simp [realJump, (this x h0 j).1, (this x h0 j).2]

lemma pair_count {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : Fin 3 → ℝ) :
    #{x : Quad | realJump a b x = v} ≤ (if v = 0 then 15 else 8) ∧
    (|a| ≠ |b| → #{x : Quad | realJump a b x = v} ≤ if v = 0 then 9 else 4) := by
  rcases (univ.filter fun x : Quad => realJump a b x = v).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he]; simp
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_ratio ha hb
  have hy : realJump a b y = v := (mem_filter.1 hy).2
  have hle : #{x : Quad | realJump a b x = v} ≤ #{x : Quad | jump r.1 r.2 x = jump r.1 r.2 y} :=
    card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h2 x y ((mem_filter.1 hx).2.trans hy.symm)⟩
  have hc := hle.trans (jump_count r hr y)
  by_cases hv : v = 0
  · simp only [hv, ite_true] at hc ⊢
    refine ⟨hc.trans (by split_ifs <;> norm_num), fun hab => hc.trans ?_⟩
    have : ¬r.1 ^ 2 = r.2 ^ 2 := fun h => hab (h1 h)
    split_ifs <;> norm_num
  · have hj : jump r.1 r.2 y ≠ 0 := h3 y (by rwa [hy])
    simp only [hv, hj, ite_false] at hc ⊢
    refine ⟨hc.trans (by split_ifs <;> norm_num), fun hab => hc.trans ?_⟩
    have : ¬r.1 ^ 2 = r.2 ^ 2 := fun h => hab (h1 h)
    split_ifs; norm_num

lemma card_pairs_eq {X : Type*} [Fintype X] [DecidableEq X] (P : X → X → Prop)
    [∀ x y, Decidable (P x y)] : #{p : X × X | P p.1 p.2} = ∑ y, #{x | P x y} := by
  simp only [card_filter]
  rw [Fintype.sum_prod_type_right]

lemma pair_energy {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    #{p : Quad × Quad | realJump a b p.1 = realJump a b p.2} ≤ 639 := by
  obtain ⟨r, hr, -, h2, -⟩ := exists_ratio ha hb
  rw [card_pairs_eq fun x y => realJump a b x = realJump a b y]
  exact (sum_le_sum fun y _ => card_le_card (monotone_filter_right _ fun x _ => h2 x y)).trans
    (jump_pairs r hr)

end NonnegativeSums
