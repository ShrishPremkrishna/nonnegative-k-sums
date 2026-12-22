import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Uniform random subsets of a given size
-/

namespace NonnegativeSums

open Finset

variable {α : Type*}

open Classical in
/-- The probability that a uniform `b`-subset of `R` satisfies `Q`. -/
noncomputable def pr (R : Finset α) (b : ℕ) (Q : Finset α → Prop) : ℝ :=
  #{T ∈ powersetCard b R | Q T} / (#R).choose b

lemma pr_nonneg (R : Finset α) (b : ℕ) (Q : Finset α → Prop) : 0 ≤ pr R b Q := by
  unfold pr; positivity

lemma choose_pos' {R : Finset α} {b : ℕ} (hb : b ≤ #R) : (0 : ℝ) < (#R).choose b := by
  exact_mod_cast Nat.choose_pos hb

lemma pr_le_one (R : Finset α) (b : ℕ) (Q : Finset α → Prop) : pr R b Q ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (card_filter_le _ _).trans (card_powersetCard b R).le

lemma pr_mono {R : Finset α} {b : ℕ} {P Q : Finset α → Prop}
    (h : ∀ T ⊆ R, #T = b → P T → Q T) : pr R b P ≤ pr R b Q := by
  classical
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun T hT => ?_)) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
  exact mem_filter.2 ⟨h1, h T h3 h4 h2⟩

lemma pr_or (R : Finset α) (b : ℕ) (P Q : Finset α → Prop) :
    pr R b (fun T => P T ∨ Q T) ≤ pr R b P + pr R b Q := by
  classical
  unfold pr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h : (powersetCard b R).filter (fun T => P T ∨ Q T) ⊆
      (powersetCard b R).filter P ∪ (powersetCard b R).filter Q := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    exact mem_union.2 (h2.imp (fun h => mem_filter.2 ⟨h1, h⟩) fun h => mem_filter.2 ⟨h1, h⟩)
  have h' := (card_le_card h).trans (card_union_le _ _)
  calc _ ≤ ((#((powersetCard b R).filter P) + #((powersetCard b R).filter Q) : ℕ) : ℝ) := by
        refine Nat.cast_le.2 (le_trans (le_of_eq ?_) h')
        congr!
    _ = _ := by push_cast; congr!

lemma pr_not {R : Finset α} {b : ℕ} (hb : b ≤ #R) (Q : Finset α → Prop) :
    pr R b (fun T => ¬Q T) = 1 - pr R b Q := by
  classical
  have h := choose_pos' hb
  unfold pr
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.ne']
  have := card_filter_add_card_filter_not (s := powersetCard b R) Q
  rw [card_powersetCard] at this
  rw [add_comm, ← this]; push_cast; congr!

/-! ### The second moment -/

variable [DecidableEq α]

lemma card_mem_powersetCard {R : Finset α} {i : α} (hi : i ∈ R) (b : ℕ) :
    #{T ∈ powersetCard (b + 1) R | i ∈ T} = (#R - 1).choose b := by
  rw [← card_erase_of_mem hi, ← card_powersetCard]
  refine card_bij (fun T _ => T.erase i) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    exact mem_powersetCard.2 ⟨erase_subset_erase _ h3, by rw [card_erase_of_mem h2, h4]; rfl⟩
  · intro T hT T' hT' h
    rw [← insert_erase (mem_filter.1 hT).2, ← insert_erase (mem_filter.1 hT').2, h]
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have hiS : i ∉ S := fun h => by simpa using h1 h
    refine ⟨insert i S, mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hi (h1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hiS, h2]⟩, mem_insert_self _ _⟩, erase_insert hiS⟩

lemma card_mem_mem_powersetCard {R : Finset α} {i j : α} (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j)
    (b : ℕ) : #{T ∈ powersetCard (b + 2) R | i ∈ T ∧ j ∈ T} = (#R - 2).choose b := by
  have hj' : j ∈ R.erase i := mem_erase.2 ⟨hij.symm, hj⟩
  have h0 := card_mem_powersetCard hj' b
  rw [card_erase_of_mem hi, Nat.sub_sub] at h0
  rw [← h0]
  refine card_bij (fun T _ => T.erase i) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2, h2'⟩ := mem_filter.1 hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset_erase _ h3,
      by rw [card_erase_of_mem h2, h4]; rfl⟩, mem_erase.2 ⟨hij.symm, h2'⟩⟩
  · intro T hT T' hT' h
    rw [← insert_erase (mem_filter.1 hT).2.1, ← insert_erase (mem_filter.1 hT').2.1, h]
  · intro S hS
    obtain ⟨h1, h3⟩ := mem_filter.1 hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 h1
    have hiS : i ∉ S := fun h => by simpa using h1 h
    refine ⟨insert i S, mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hi (h1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hiS, h2]⟩, mem_insert_self _ _, mem_insert_of_mem h3⟩, erase_insert hiS⟩

/-- The second moment of a sum over a random `b`-set, for a population of total zero. -/
lemma sum_sq_le {R : Finset α} {y : α → ℝ} (h0 : ∑ i ∈ R, y i = 0) (b : ℕ) :
    ∑ T ∈ powersetCard b R, (∑ i ∈ T, y i) ^ 2 ≤
      (#R).choose b * (b / #R * ∑ i ∈ R, y i ^ 2) := by
  have hE : 0 ≤ ∑ i ∈ R, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases b with _ | b
  · simp
  rcases R.eq_empty_or_nonempty with rfl | hne
  · rw [powersetCard_eq_empty.2 (by simp)]; simp
  have hsq : ∀ T ∈ powersetCard (b + 1) R, (∑ i ∈ T, y i) ^ 2 =
      ∑ i ∈ R, ∑ j ∈ R, if i ∈ T ∧ j ∈ T then y i * y j else 0 := by
    intro T hT
    have hsub := (mem_powersetCard.1 hT).1
    have h1 : ∑ i ∈ T, y i = ∑ i ∈ R, if i ∈ T then y i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub]
    rw [sq, h1, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  rw [sum_congr rfl hsq, sum_comm]
  have hin : ∀ i ∈ R, ∑ T ∈ powersetCard (b + 1) R, ∑ j ∈ R, (if i ∈ T ∧ j ∈ T then y i * y j else 0) =
      ∑ j ∈ R, (#{T ∈ powersetCard (b + 1) R | i ∈ T ∧ j ∈ T} : ℝ) * (y i * y j) := by
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hin]
  set A : ℝ := (((#R - 1).choose b : ℕ) : ℝ)
  -- the number of sets that contain two given elements
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      (#{T ∈ powersetCard (b + 1) R | i ∈ T ∧ j ∈ T} : ℝ) = B := by
    rcases b with _ | b
    · refine ⟨0, le_rfl, fun i _ j _ hij => ?_⟩
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro T hT ⟨h1, h2⟩
      exact hij (card_le_one.1 (mem_powersetCard.1 hT).2.le i h1 j h2)
    · exact ⟨(#R - 2).choose b, Nat.cast_nonneg _, fun i hi j hj hij => by
        rw [card_mem_mem_powersetCard hi hj hij]⟩
  have hdiag : ∀ i ∈ R, ∑ j ∈ R, (#{T ∈ powersetCard (b + 1) R | i ∈ T ∧ j ∈ T} : ℝ) * (y i * y j) =
      (A - B) * y i ^ 2 := by
    intro i hi
    have h1 : ∀ j ∈ R, (#{T ∈ powersetCard (b + 1) R | i ∈ T ∧ j ∈ T} : ℝ) * (y i * y j) =
        B * (y i * y j) + if i = j then (A - B) * y i ^ 2 else 0 := by
      intro j hj
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ite_true]
        rw [card_mem_powersetCard hi]; ring
      · rw [hB i hi j hj hij, ite_eq_right hij, add_zero]
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, h0, sum_ite_eq, ite_eq_left hi]; ring
  rw [sum_congr rfl hdiag, ← mul_sum, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hE
  have hA : A = (#R).choose (b + 1) * ((b + 1 : ℕ) / #R) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
    have h1 := Nat.add_one_mul_choose_eq r b
    have h2 : ((r + 1 : ℕ) : ℝ) * r.choose b = (r + 1).choose (b + 1) * (b + 1 : ℕ) := by exact_mod_cast h1
    simp only [A, hr, Nat.succ_sub_one]
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    rw [Nat.succ_eq_add_one]; linarith
  linarith

/-- Chebyshev's inequality for the sum over a random `b`-set. -/
theorem chebyshev_ratio {R : Finset α} (hR : R.Nonempty) (x : α → ℝ) {b : ℕ} (hb : b ≤ #R) {δ : ℝ} (hδ : 0 < δ) :
    pr R b (fun T => δ ≤ |∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i|) ≤
      b / #R * (∑ i ∈ R, x i ^ 2) / δ ^ 2 := by
  classical
  have hN : (0 : ℝ) < #R := by exact_mod_cast hR.card_pos
  set c := (∑ i ∈ R, x i) / #R
  have hcN : #R * c = ∑ i ∈ R, x i := by simp only [c]; field_simp
  have h0 : ∑ i ∈ R, (x i - c) = 0 := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcN, sub_self]
  have hE : ∑ i ∈ R, (x i - c) ^ 2 ≤ ∑ i ∈ R, x i ^ 2 := by
    have : ∑ i ∈ R, (x i - c) ^ 2 = ∑ i ∈ R, x i ^ 2 - #R * c ^ 2 := by
      calc ∑ i ∈ R, (x i - c) ^ 2 = ∑ i ∈ R, (x i ^ 2 - 2 * c * x i + c ^ 2) :=
            sum_congr rfl fun i _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hcN]; ring
    rw [this]; nlinarith [sq_nonneg c]
  have hs : ∀ T ∈ powersetCard b R, ∑ i ∈ T, (x i - c) = ∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i := by
    intro T hT
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.1 hT).2]
    simp only [c]; ring
  have key : (#{T ∈ powersetCard b R | δ ≤ |∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i|} : ℝ) * δ ^ 2 ≤
      (#R).choose b * (b / #R * ∑ i ∈ R, x i ^ 2) := by
    calc _ = ∑ T ∈ powersetCard b R with δ ≤ |∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i|, δ ^ 2 := by simp
      _ ≤ ∑ T ∈ powersetCard b R with δ ≤ |∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i|,
          (∑ i ∈ T, (x i - c)) ^ 2 := by
          refine sum_le_sum fun T hT => ?_
          obtain ⟨h1, h2⟩ := mem_filter.1 hT
          rw [hs T h1, ← sq_abs (∑ i ∈ T, x i - _)]
          exact pow_le_pow_left₀ hδ.le h2 2
      _ ≤ ∑ T ∈ powersetCard b R, (∑ i ∈ T, (x i - c)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := (sum_sq_le h0 b).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE (by positivity)) (Nat.cast_nonneg _))
  unfold pr
  rw [div_le_div_iff₀ (choose_pos' hb) (by positivity)]
  calc _ ≤ _ := by convert key
    _ = _ := mul_comm _ _

theorem chebyshev {R : Finset α} (hR : R.Nonempty) (x : α → ℝ) {b : ℕ} (hb : b ≤ #R) {δ : ℝ} (hδ : 0 < δ) :
    pr R b (fun T => δ ≤ |∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i|) ≤ (∑ i ∈ R, x i ^ 2) / δ ^ 2 := by
  refine (chebyshev_ratio hR x hb hδ).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ?_
  exact div_le_one_of_le₀ (by exact_mod_cast hb) (Nat.cast_nonneg _)

/-- Complements of random sets are random sets. -/
lemma pr_compl {R : Finset α} {b : ℕ} (hb : b ≤ #R) (Q : Finset α → Prop) :
    pr R b Q = pr R (#R - b) fun S => Q (R \ S) := by
  classical
  unfold pr
  rw [Nat.choose_symm hb]
  congr 1
  rw [Nat.cast_inj]
  refine card_bij (fun T _ => R \ T) (fun T hT => ?_) (fun T hT T' hT' h => ?_) fun S hS => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset h3, h4]⟩, ?_⟩
    change Q (R \ (R \ T)); rwa [Finset.sdiff_sdiff_eq_self h3]
  · rw [← Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 (mem_filter.1 hT).1).1, h,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 (mem_filter.1 hT').1).1]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    refine ⟨R \ S, mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, ?_⟩, h2⟩, Finset.sdiff_sdiff_eq_self h3⟩
    rw [card_sdiff_of_subset h3, h4]; omega

omit [DecidableEq α] in
/-- Random subsets of `R` as sets of elements of the subtype. -/
lemma pr_subtype (R : Finset α) (b : ℕ) (Q : Finset α → Prop) :
    pr (univ : Finset R) b (fun T => Q (T.map (Function.Embedding.subtype _))) = pr R b Q := by
  classical
  unfold pr
  rw [card_univ, Fintype.card_coe]
  congr 1
  rw [Nat.cast_inj]
  refine card_bij (fun T _ => T.map (Function.Embedding.subtype _)) (fun T hT => ?_)
    (fun T _ T' _ h => map_injective _ h) fun S hS => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun i hi => ?_, ?_⟩, h2⟩
    · obtain ⟨p, -, rfl⟩ := mem_map.1 hi; exact p.2
    · rw [card_map]; exact (mem_powersetCard.1 h1).2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    have h5 : (S.subtype (· ∈ R)).map (Function.Embedding.subtype _) = S := by
      rw [subtype_map]; exact filter_true_of_mem fun i hi => h3 hi
    refine ⟨S.subtype (· ∈ R), mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, h5⟩
    · rw [← h4, ← card_map (Function.Embedding.subtype (· ∈ R)), h5]
    · change Q _; rwa [h5]

/-! ### Two disjoint random sets -/

lemma sum_disjoint_comm (R : Finset α) (a b : ℕ) (F : Finset α → Finset α → ℝ) :
    ∑ S ∈ powersetCard a R, ∑ T ∈ powersetCard b (R \ S), F S T =
      ∑ T ∈ powersetCard b R, ∑ S ∈ powersetCard a (R \ T), F S T := by
  refine sum_comm' fun S T => ?_
  simp only [mem_powersetCard, subset_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3, h5⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩; exact ⟨⟨h1, h3⟩, ⟨h4, h2.symm⟩, h5⟩

lemma choose_mul_choose_comm {N a b : ℕ} (h : a + b ≤ N) :
    N.choose a * (N - a).choose b = N.choose b * (N - b).choose a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ N by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ N - a by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show b ≤ N by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show a ≤ N - b by omega)
  have e : N - b - a = N - a - b := by omega
  rw [e] at h4
  rw [← h2] at h1
  rw [← h4] at h3
  have hp : 0 < a.factorial * b.factorial * (N - a - b).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hp ?_
  calc _ = N.choose a * a.factorial * ((N - a).choose b * b.factorial * (N - a - b).factorial) := by ring
    _ = N.choose b * b.factorial * ((N - b).choose a * a.factorial * (N - a - b).factorial) := by
        rw [h1, h3]
    _ = _ := by ring

/-- If a random `b`-set outside `S` has property `Q` with probability at least `ρ` for all `S` with
property `P`, then `Q` is at least `ρ` times as likely as `P`. -/
theorem transfer {R : Finset α} {a b : ℕ} (hab : a + b ≤ #R) {P Q : Finset α → Prop} {ρ : ℝ}
    (h : ∀ S ⊆ R, #S = a → P S → ρ ≤ pr (R \ S) b Q) : ρ * pr R a P ≤ pr R b Q := by
  classical
  have hcard : ∀ S ∈ powersetCard a R, #(R \ S) = #R - a := fun S hS => by
    rw [card_sdiff_of_subset (mem_powersetCard.1 hS).1, (mem_powersetCard.1 hS).2]
  have hcard' : ∀ S ∈ powersetCard b R, #(R \ S) = #R - b := fun S hS => by
    rw [card_sdiff_of_subset (mem_powersetCard.1 hS).1, (mem_powersetCard.1 hS).2]
  set A : ℝ := (((#R).choose a : ℕ) : ℝ)
  set B : ℝ := (((#R).choose b : ℕ) : ℝ)
  set A' : ℝ := (((#R - b).choose a : ℕ) : ℝ)
  set B' : ℝ := (((#R - a).choose b : ℕ) : ℝ)
  have hA : 0 < A := by simp only [A]; exact_mod_cast Nat.choose_pos (by omega)
  have hB : 0 < B := by simp only [B]; exact_mod_cast Nat.choose_pos (by omega)
  have hB' : 0 < B' := by simp only [B']; exact_mod_cast Nat.choose_pos (by omega)
  have hA' : 0 < A' := by simp only [A']; exact_mod_cast Nat.choose_pos (by omega)
  have hAB : A * B' = B * A' := by simp only [A, B, A', B']; exact_mod_cast choose_mul_choose_comm hab
  have h1 : (#{S ∈ powersetCard a R | P S} : ℝ) * (ρ * B') ≤ #{T ∈ powersetCard b R | Q T} * A' := by
    calc _ = ∑ S ∈ powersetCard a R with P S, ρ * B' := by simp
      _ ≤ ∑ S ∈ powersetCard a R with P S, (#{T ∈ powersetCard b (R \ S) | Q T} : ℝ) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
          have h2 := h S (mem_powersetCard.1 hS1).1 (mem_powersetCard.1 hS1).2 hS2
          unfold pr at h2
          rw [hcard S hS1, le_div_iff₀ hB'] at h2
          convert h2
      _ ≤ ∑ S ∈ powersetCard a R, (#{T ∈ powersetCard b (R \ S) | Q T} : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ S ∈ powersetCard a R, ∑ T ∈ powersetCard b (R \ S), if Q T then (1 : ℝ) else 0 := by
          simp only [card_filter]; push_cast; rfl
      _ = ∑ T ∈ powersetCard b R, ∑ S ∈ powersetCard a (R \ T), if Q T then (1 : ℝ) else 0 :=
          sum_disjoint_comm R a b _
      _ = ∑ T ∈ powersetCard b R, (if Q T then 1 else 0) * A' := by
          refine sum_congr rfl fun T hT => ?_
          rw [sum_const, card_powersetCard, hcard' T hT, nsmul_eq_mul, mul_comm]
      _ = _ := by rw [← sum_mul]; simp
  unfold pr
  rw [← mul_div_assoc, div_le_div_iff₀ hA hB]
  have h2 : ρ * (#{S ∈ powersetCard a R | P S} : ℝ) * B * A' ≤ #{T ∈ powersetCard b R | Q T} * A * A' := by
    calc _ = (#{S ∈ powersetCard a R | P S} : ℝ) * (ρ * B') * A := by rw [mul_assoc, ← hAB]; ring
      _ ≤ #{T ∈ powersetCard b R | Q T} * A' * A := mul_le_mul_of_nonneg_right h1 hA.le
      _ = _ := by ring
  have := le_of_mul_le_mul_right h2 hA'
  convert this

/-! ### Patterns on a few elements -/

/-- The sets with a given trace `D` on `H`. -/
lemma card_pattern {R H D : Finset α} (hH : H ⊆ R) (hD : D ⊆ H) {b : ℕ} (hb : #D ≤ b)
    (Q : Finset α → Prop) [DecidablePred Q] :
    #{T ∈ powersetCard b R | T ∩ H = D ∧ Q (T \ H)} = #{T ∈ powersetCard (b - #D) (R \ H) | Q T} := by
  refine card_bij (fun T _ => T \ H) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hT
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h1
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset_sdiff h4 subset_rfl, ?_⟩, h3⟩
    have := card_sdiff_add_card_inter T H
    rw [h2] at this; omega
  · intro T hT T' hT' h
    rw [← sdiff_union_inter T H, ← sdiff_union_inter T' H, (mem_filter.1 hT).2.1, (mem_filter.1 hT').2.1]
    exact congrArg (· ∪ D) h
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    have hdis : Disjoint S H := (subset_sdiff.1 h3).2
    have e1 : (S ∪ D) \ H = S := by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hD, union_empty, sdiff_eq_self_of_disjoint hdis]
    have e2 : (S ∪ D) ∩ H = D := by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hdis, empty_union, inter_eq_left.2 hD]
    refine ⟨S ∪ D, mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset (h3.trans sdiff_subset) (hD.trans hH), ?_⟩,
      e2, by rw [e1]; exact h2⟩, e1⟩
    rw [card_union_of_disjoint (disjoint_of_subset_right hD hdis), h4]; omega

end NonnegativeSums
