import NonnegativeSums.Classification

/-!
# The classification of the weights
-/

namespace NonnegativeSums

open Finset

/-- The number of colourings of integers in which three times the sum in colour zero exceeds `x`. -/
def winCount : (m : ℕ) → (Fin m → ℤ) → ℤ → ℕ
  | 0, _, x => if x < 0 then 1 else 0
  | m + 1, z, x => winCount m (fun i => z i.succ) (x - 3 * z 0) + 2 * winCount m (fun i => z i.succ) x

lemma winCount_eq (m : ℕ) (z : Fin m → ℤ) (x : ℤ) :
    winCount m z x = #{s : Fin m → Fin 3 | x < 3 * ∑ i, if 0 = s i then z i else 0} := by
  induction m generalizing x with
  | zero => by_cases h : x < 0 <;> simp [winCount, h]
  | succ m ih =>
    have split : #{s : Fin (m + 1) → Fin 3 | x < 3 * ∑ i, if 0 = s i then z i else 0} =
        ∑ c : Fin 3, #{s : Fin m → Fin 3 |
          x < 3 * ((if 0 = c then z 0 else 0) + ∑ i, if 0 = s i then z i.succ else 0)} := by
      simp only [card_filter]
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ fun q => ?_).symm
      simp [Fin.consEquiv, Fin.sum_univ_succ]
    rw [split, Fin.sum_univ_three, winCount, ih, ih]
    have h0 : ∀ y : ℤ, x - 3 * z 0 < 3 * y ↔ x < 3 * (z 0 + y) := fun y => by constructor <;> intro <;> linarith
    simp [h0, two_mul, add_assoc]

lemma wins_eq {m : ℕ} {a : Fin m → ℝ} {c : ℝ} (hc : 0 < c) (z : Fin m → ℤ) (h : ∀ i, a i = c * z i) :
    wins a = winCount m z (∑ i, z i) := by
  rw [winCount_eq]
  unfold wins
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  have h1 : ∑ i, a i = c * ((∑ i, z i : ℤ) : ℝ) := by
    push_cast; rw [mul_sum]; exact sum_congr rfl fun i _ => h i
  have h2 : colourSums a s 0 = c * ((∑ i, if 0 = s i then z i else 0 : ℤ) : ℝ) := by
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [pt]; split_ifs <;> simp [h]
  rw [h1, h2, mul_left_comm, mul_lt_mul_iff_right₀ hc]
  exact_mod_cast Iff.rfl

/-- One entry `e` and otherwise `1` and `-1`. -/
def oneOdd {m : ℕ} (e : ℤ) (ε : Fin m → Bool) : Fin (m + 1) → ℤ :=
  Fin.cons e fun i => if ε i then 1 else -1

lemma check_four : ∀ ε : Fin 3 → Bool, ∀ e ∈ Icc (-3 : ℤ) 3, e ≠ 0 →
    27 * winCount 4 (oneOdd e ε) (∑ i, oneOdd e ε i) ≤ 8 * 3 ^ 4 →
      ∑ i, oneOdd e ε i = 0 ∧ 8 * 3 ^ 4 ≤ 27 * winCount 4 (oneOdd e ε) (∑ i, oneOdd e ε i) := by
  decide +kernel

lemma check_five : ∀ ε : Fin 4 → Bool, ∀ e ∈ Icc (-4 : ℤ) 4, e ≠ 0 →
    8 * 3 ^ 5 < 27 * winCount 5 (oneOdd e ε) (∑ i, oneOdd e ε i) := by decide +kernel

lemma check_six : ∀ ε : Fin 5 → Bool, ∀ e ∈ ({1, -1} : Finset ℤ),
    8 * 3 ^ 6 < 27 * winCount 6 (oneOdd e ε) (∑ i, oneOdd e ε i) := by decide +kernel

lemma check_seven : ∀ ε : Fin 6 → Bool, ∀ e ∈ ({1, -1} : Finset ℤ),
    8 * 3 ^ 7 < 27 * winCount 7 (oneOdd e ε) (∑ i, oneOdd e ε i) := by decide +kernel

lemma pow_le_ties {m : ℕ} {a : Fin m → ℝ} (h : 27 * wins a ≤ 8 * 3 ^ m) : 3 ^ m ≤ 9 * ties a := by
  have := pow_le_ties_add_wins a
  omega

lemma append_self {m n : ℕ} (a : Fin (m + n) → ℝ) :
    Fin.append (fun i => a (Fin.castAdd n i)) (fun i => a (Fin.natAdd m i)) = a := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

lemma collisions_four' {a : Fin (2 + 2) → ℝ} (h : ∀ i, a i ≠ 0) : collisions a ≤ 639 := by
  rw [← append_self a]; exact collisions_four (fun i => h _) fun i => h _

lemma collisions_three' {a : Fin (2 + 1) → ℝ} (h : ∀ i, a i ≠ 0) :
    collisions a ≤ 93 ∧ (|a 0| ≠ |a 1| → collisions a ≤ 57) := by
  have := collisions_three (a := fun i => a (Fin.castAdd 1 i)) (b := fun i => a (Fin.natAdd 2 i))
    (fun i => h _) (h _)
  rw [append_self a] at this
  exact this

lemma hits_sq_le {m n : ℕ} (a : Fin (m + n) → ℝ) (t : Fin 3 → ℝ) :
    hits a t ^ 2 ≤ collisions (fun i => a (Fin.castAdd n i)) * collisions fun i => a (Fin.natAdd m i) := by
  conv_lhs => rw [← append_self a]
  exact hits_append_sq_le _ _ t

lemma le_of_sq_lt {x y : ℕ} (h : x ^ 2 < y ^ 2) : x < y := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h

lemma hits_eight {a : Fin (2 + 2 + (2 + 2)) → ℝ} (h : ∀ i, a i ≠ 0) (t : Fin 3 → ℝ) : hits a t ≤ 700 := by
  have h1 := hits_sq_le a t
  have h2 := collisions_four' (a := fun i => a (Fin.castAdd (2 + 2) i)) fun i => h _
  have h3 := collisions_four' (a := fun i => a (Fin.natAdd (2 + 2) i)) fun i => h _
  generalize hits a t = x at h1 ⊢
  generalize collisions (fun i => a (Fin.castAdd (2 + 2) i)) = y at h1 h2
  generalize collisions (fun i => a (Fin.natAdd (2 + 2) i)) = z at h1 h3
  nlinarith

lemma hits_six {a : Fin (2 + 1 + (2 + 1)) → ℝ} (h : ∀ i, a i ≠ 0) (h01 : |a 0| ≠ |a 1|)
    (t : Fin 3 → ℝ) : hits a t ≤ 72 := by
  have h1 := hits_sq_le a t
  have h2 := (collisions_three' (a := fun i => a (Fin.castAdd (2 + 1) i)) fun i => h _).2 h01
  have h3 := (collisions_three' (a := fun i => a (Fin.natAdd (2 + 1) i)) fun i => h _).1
  generalize hits a t = x at h1 ⊢
  generalize collisions (fun i => a (Fin.castAdd (2 + 1) i)) = y at h1 h2
  generalize collisions (fun i => a (Fin.natAdd (2 + 1) i)) = z at h1 h3
  nlinarith

lemma hits_five {a : Fin (2 + (2 + 1)) → ℝ} (h : ∀ i, a i ≠ 0) (h01 : |a 0| ≠ |a 1|)
    (h23 : |a 2| ≠ |a 3|) (t : Fin 3 → ℝ) : hits a t ≤ 22 := by
  have h1 := hits_sq_le a t
  have h2 := collisions_pair (a := fun i => a (Fin.castAdd (2 + 1) i)) (fun i => h _) h01
  have h3 := (collisions_three' (a := fun i => a (Fin.natAdd 2 i)) fun i => h _).2 h23
  generalize hits a t = x at h1 ⊢
  generalize collisions (fun i => a (Fin.castAdd (2 + 1) i)) = y at h1 h2
  generalize collisions (fun i => a (Fin.natAdd 2 i)) = z at h1 h3
  nlinarith

/-- Eight or more entries have few ties. -/
lemma few_of_eight {n : ℕ} {a : Fin (2 + 2 + (2 + 2) + n) → ℝ} (h : ∀ i, a i ≠ 0) :
    ¬27 * wins a ≤ 8 * 3 ^ (2 + 2 + (2 + 2) + n) := by
  intro hw
  have h1 := pow_le_ties hw
  have h2 : ties a ≤ 3 ^ n * 700 :=
    ties_le (Fin.castAdd n) (Fin.castAdd_injective _ n) fun t => hits_eight (fun i => h _) t
  rw [pow_add] at h1
  have : 0 < 3 ^ n := by positivity
  norm_num at h1
  nlinarith

lemma exists_two {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin m), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨σ, hσ⟩ := exists_reorder (m := 2) (n := r) ![i, j] (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all)
  exact ⟨σ, hσ 0, hσ 1⟩

/-- Six or seven entries: all absolute values agree. -/
lemma equal_of_six {n : ℕ} {a : Fin (2 + 1 + (2 + 1) + n) → ℝ} (h : ∀ i, a i ≠ 0)
    (hw : 27 * wins a ≤ 8 * 3 ^ (2 + 1 + (2 + 1) + n)) : ∀ i j, |a i| = |a j| := by
  intro i j
  by_contra hij
  have hne : i ≠ j := fun e => hij (by rw [e])
  obtain ⟨σ, s0, s1⟩ := exists_two (by omega) hne
  have h2 : ties a ≤ 3 ^ n * 72 := by
    refine ties_le (fun x => σ (Fin.castAdd n x)) (σ.injective.comp (Fin.castAdd_injective _ n)) fun t => ?_
    refine hits_six (fun i => h _) ?_ t
    change |a (σ ⟨0, _⟩)| ≠ |a (σ ⟨1, _⟩)|
    rw [s0, s1]; exact hij
  have h1 := pow_le_ties hw
  rw [pow_add] at h1
  have : 0 < 3 ^ n := by positivity
  norm_num at h1
  nlinarith

/-- Unless two disjoint pairs differ, all but one of the entries have the same absolute value. -/
lemma nearly_equal {m : ℕ} (hm : 4 ≤ m) (f : Fin m → ℝ)
    (h : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → f i ≠ f j → f k = f l) :
    ∃ i₀, ∀ i j, i ≠ i₀ → j ≠ i₀ → f i = f j := by
  classical
  by_cases hall : ∀ i j, f i = f j
  · exact ⟨⟨0, by omega⟩, fun i j _ _ => hall i j⟩
  push Not at hall
  obtain ⟨i, j, hij⟩ := hall
  have hne : i ≠ j := fun e => hij (by rw [e])
  have hcard : 2 ≤ #(({i, j} : Finset (Fin m))ᶜ) := by
    rw [card_compl, Fintype.card_fin, card_pair hne]; omega
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.1 hcard
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hk hl
  have hout : ∀ x, x ≠ i → x ≠ j → f x = f k := by
    intro x hxi hxj
    by_cases hxk : x = k
    · rw [hxk]
    · exact h i j x k hne hxi.symm (Ne.symm hk.1) hxj.symm (Ne.symm hk.2) hxk hij
  by_cases hik : f i = f k
  · refine ⟨j, fun x y hx hy => ?_⟩
    have : ∀ x, x ≠ j → f x = f k := fun x hx => by
      by_cases hxi : x = i
      · rw [hxi, hik]
      · exact hout x hxi hx
    rw [this x hx, this y hy]
  · have hjk : f j = f k := by
      have := h i k j l (Ne.symm hk.1) hne (Ne.symm hl.1) hk.2 hkl (Ne.symm hl.2) hik
      rw [this, hout l hl.1 hl.2]
    refine ⟨i, fun x y hx hy => ?_⟩
    have : ∀ x, x ≠ i → f x = f k := fun x hx => by
      by_cases hxj : x = j
      · rw [hxj, hjk]
      · exact hout x hx hxj
    rw [this x hx, this y hy]

lemma exists_four {n : ℕ} {i j k l : Fin (4 + n)} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k)
    (h5 : j ≠ l) (h6 : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin (4 + n)), σ (Fin.castAdd n 0) = i ∧ σ (Fin.castAdd n 1) = j ∧
      σ (Fin.castAdd n 2) = k ∧ σ (Fin.castAdd n 3) = l := by
  obtain ⟨σ, hσ⟩ := exists_reorder (m := 4) (n := n) ![i, j, k, l] (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all)
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

lemma equal_of_five {a : Fin (4 + 1) → ℝ} (h : ∀ i, a i ≠ 0) (hw : 27 * wins a ≤ 8 * 3 ^ (4 + 1)) :
    ∃ i₀, ∀ i j, i ≠ i₀ → j ≠ i₀ → |a i| = |a j| := by
  refine nearly_equal (by norm_num) (fun i => |a i|) fun i j k l h1 h2 h3 h4 h5 h6 hij => ?_
  by_contra hkl
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_four (n := 1) h1 h2 h3 h4 h5 h6
  have hp := pow_le_ties hw
  have ht : ties a ≤ 22 := by
    unfold ties
    rw [← ties_perm a σ]
    refine hits_five (a := a ∘ σ) (fun i => h _) ?_ ?_ _
    · change |a (σ (Fin.castAdd 1 0))| ≠ |a (σ (Fin.castAdd 1 1))|
      rw [s0, s1]; exact hij
    · change |a (σ (Fin.castAdd 1 2))| ≠ |a (σ (Fin.castAdd 1 3))|
      rw [s2, s3]; exact hkl
  norm_num at hp
  omega

/-- A pair with different absolute values has different sums for different colourings. -/
lemma colourSums_injective {a : Fin 2 → ℝ} (h : ∀ i, a i ≠ 0) (hne : |a 0| ≠ |a 1|) :
    Function.Injective (colourSums a) := by
  intro s s' hs
  by_contra hss
  have h1 := collisions_pair h hne
  have h2 : insert (s, s') ((univ : Finset (Fin 2 → Fin 3)).image fun s => (s, s)) ⊆
      univ.filter fun p : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) => colourSums a p.1 = colourSums a p.2 := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · simpa using hs
    · obtain ⟨u, -, rfl⟩ := mem_image.1 hp; simp
  have h3 := card_le_card h2
  rw [card_insert_of_notMem (by
    intro hm
    obtain ⟨u, -, hu⟩ := mem_image.1 hm
    exact hss ((congrArg Prod.fst hu).symm.trans (congrArg Prod.snd hu))),
    card_image_of_injective _ fun x y h => congrArg Prod.fst h] at h3
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h3
  unfold collisions at h1
  omega

/-- Four entries in two pairs with different absolute values: the total is zero. -/
lemma total_of_pairs {a : Fin (2 + 2) → ℝ} (h : ∀ i, a i ≠ 0) (h01 : |a 0| ≠ |a 1|) (h23 : |a 2| ≠ |a 3|)
    (ht : 9 ≤ ties a) : ∑ i, a i = 0 := by
  set u : Fin 2 → ℝ := fun i => a (Fin.castAdd 2 i)
  set v : Fin 2 → ℝ := fun i => a (Fin.natAdd 2 i)
  have hu := colourSums_injective (a := u) (fun i => h _) h01
  have hv := colourSums_injective (a := v) (fun i => h _) h23
  have hav : a = Fin.append u v := (append_self a).symm
  set t : Fin 3 → ℝ := fun _ => (∑ i, a i) / 3 with htd
  -- every colouring of the first pair extends to a tie
  let P := univ.filter fun p : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) => colourSums u p.1 + colourSums v p.2 = t
  have hP : 9 ≤ #P := by
    refine ht.trans (le_of_eq ?_)
    unfold ties
    conv_lhs => rw [hav]
    refine (card_equiv (Fin.appendEquiv 2 2) fun p => ?_).symm
    simp only [P, mem_filter, mem_univ, true_and]
    rw [← colourSums_append, htd, ← hav]; rfl
  have hinj : Set.InjOn Prod.fst (P : Set ((Fin 2 → Fin 3) × (Fin 2 → Fin 3))) := by
    intro p hp q hq hpq
    have h1 := (mem_filter.1 (mem_coe.1 hp)).2
    have h2 := (mem_filter.1 (mem_coe.1 hq)).2
    rw [hpq] at h1
    exact Prod.ext hpq (hv (add_left_cancel (h1.trans h2.symm)))
  have hall : P.image Prod.fst = univ := by
    refine eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)
    rw [card_image_of_injOn hinj]; simpa using hP
  have h0 : (fun _ => 0 : Fin 2 → Fin 3) ∈ P.image Prod.fst := by rw [hall]; exact mem_univ _
  obtain ⟨⟨s, s'⟩, hs, hs0⟩ := mem_image.1 h0
  have hs := (mem_filter.1 hs).2
  have hs0 : s = fun _ => 0 := hs0
  subst hs0
  have e1 := congrFun hs 1
  have e2 := congrFun hs 2
  simp only [colourSums, pt, Pi.add_apply, Fin.sum_univ_two, htd] at e1 e2
  have hv0 := h (Fin.natAdd 2 0)
  have hv1 := h (Fin.natAdd 2 1)
  have h23' : v 0 ≠ v 1 := fun e => h23 (by
    change |v 0| = |v 1|
    rw [e])
  generalize s' 0 = c at e1 e2
  generalize s' 1 = d at e1 e2
  fin_cases c <;> fin_cases d <;> simp at e1 e2 <;> first | linarith | (exfalso; apply h23'; linarith)

/-- From equal absolute values to integers: apart from one entry, which is an integer multiple. -/
lemma exists_integers {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ} (h : ∀ i, a i ≠ 0) (i₀ : Fin (m + 1))
    (heq : ∀ i j, i ≠ i₀ → j ≠ i₀ → |a i| = |a j|) (ht : 0 < ties a) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), ∃ c : ℝ, 0 < c ∧ ∃ ε : Fin m → Bool, ∃ e ∈ Icc (-m : ℤ) m, e ≠ 0 ∧
      ∀ i, (a ∘ σ) i = c * oneOdd e ε i := by
  set σ := Equiv.swap 0 i₀
  set b := a ∘ σ
  have hb : ∀ i, b i ≠ 0 := fun i => h _
  have hbeq : ∀ i j : Fin m, |b i.succ| = |b j.succ| := by
    have key : ∀ i : Fin m, σ i.succ ≠ i₀ := by
      intro i hi
      have : i.succ = σ i₀ := by rw [← hi]; simp [σ]
      rw [show σ i₀ = 0 by simp [σ]] at this
      exact Fin.succ_ne_zero _ this
    exact fun i j => heq _ _ (key i) (key j)
  let z₀ : Fin m := ⟨0, hm⟩
  set c := |b z₀.succ|
  have hc : 0 < c := abs_pos.2 (hb _)
  let ε : Fin m → Bool := fun i => decide (0 < b i.succ)
  let δ : Fin m → ℤ := fun i => if ε i then 1 else -1
  have hδ : ∀ i : Fin m, b i.succ = c * δ i := by
    intro i
    have h1 : |b i.succ| = c := hbeq i z₀
    by_cases hpos : 0 < b i.succ
    · have hεt : ε i = true := decide_eq_true hpos
      rw [abs_of_pos hpos] at h1
      simp only [δ, hεt, ite_true]; push_cast; linarith
    · have : b i.succ < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hb _)
      have hεf : ε i = false := decide_eq_false hpos
      rw [abs_of_neg this] at h1
      simp only [δ, hεf, Bool.false_eq_true, ite_false]; push_cast; linarith
  have ht' : 0 < ties b := by
    unfold ties at ht ⊢
    have : ∑ i, b i = ∑ i, a i := Fintype.sum_equiv σ _ _ fun i => rfl
    rw [this, ties_perm]; exact ht
  obtain ⟨s, hs⟩ := card_pos.1 ht'
  have hs := (mem_filter.1 hs).2
  -- compare the colour of the exceptional entry with another colour
  obtain ⟨d, hd⟩ : ∃ d : Fin 3, d ≠ s 0 := exists_ne _
  have hcmp : colourSums b s (s 0) = colourSums b s d := by rw [hs]
  simp only [colourSums, Fin.sum_univ_succ, pt, ite_true, hd, ite_false, zero_add] at hcmp
  set e : ℤ := ∑ i : Fin m, ((if d = s i.succ then δ i else 0) - if s 0 = s i.succ then δ i else 0)
  have he : b 0 = c * e := by
    have h1 : b 0 = ∑ i : Fin m, ((if d = s i.succ then b i.succ else 0) -
        if s 0 = s i.succ then b i.succ else 0) := by
      rw [sum_sub_distrib]; linarith
    rw [h1]
    simp only [e]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hδ]
  have hebound : |e| ≤ m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin m, (1 : ℤ) := sum_le_sum fun i _ => by
          have : δ i = 1 ∨ δ i = -1 := by simp only [δ]; split_ifs <;> simp
          by_cases h1 : d = s i.succ
          · have h2 : ¬s 0 = s i.succ := fun h => hd (h1.trans h.symm)
            rcases this with h | h <;> simp [h1, h2, h]
          · rcases this with h | h <;> simp only [h1, h, ite_false] <;> split_ifs <;> simp
      _ = m := by simp
  refine ⟨σ, c, hc, ε, e, mem_Icc.2 (abs_le.1 hebound), fun h0 => hb 0 (by rw [he, h0]; simp), fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact he
  · have := hδ i
    simp only [oneOdd, Fin.cons_succ]
    exact this

lemma total_eq {m : ℕ} {a : Fin m → ℝ} {σ : Equiv.Perm (Fin m)} {c : ℝ} {z : Fin m → ℤ}
    (h : ∀ i, (a ∘ σ) i = c * z i) : ∑ i, a i = c * ((∑ i, z i : ℤ) : ℝ) := by
  rw [← Fintype.sum_equiv σ (a ∘ σ) a fun i => rfl, sum_congr rfl fun i _ => h i, ← mul_sum]
  push_cast; rfl

lemma exists_tie {m : ℕ} {a : Fin m → ℝ} (hw : 27 * wins a ≤ 8 * 3 ^ m) :
    ∃ s, colourSums a s = fun _ => (∑ i, a i) / 3 := by
  have h1 := pow_le_ties hw
  have h2 : 0 < 3 ^ m := by positivity
  obtain ⟨s, hs⟩ := card_pos.1 (show 0 < ties a by omega)
  exact ⟨s, (mem_filter.1 hs).2⟩

lemma unit_of_equal {m : ℕ} {b : Fin (m + 2) → ℝ} {c : ℝ} (hc : 0 < c) {ε : Fin (m + 1) → Bool} {e : ℤ}
    (hz : ∀ i, b i = c * oneOdd e ε i) (heq : |b 0| = |b 1|) : e ∈ ({1, -1} : Finset ℤ) := by
  have h1 : b 0 = c * e := hz 0
  have h2 : b 1 = c * ((if ε 0 then 1 else -1 : ℤ) : ℝ) := hz 1
  rw [h1, h2, abs_mul, abs_mul] at heq
  have h3 := mul_left_cancel₀ (abs_pos.2 hc.ne').ne' heq
  have h4 : |((if ε 0 then 1 else -1 : ℤ) : ℝ)| = 1 := by split_ifs <;> simp
  rw [h4] at h3
  have h5 : |e| = 1 := by exact_mod_cast h3
  rcases (abs_eq (by norm_num)).1 h5 with h | h <;> simp [h]

/-- A triple of total zero. -/
lemma wins_three {a : Fin 3 → ℝ} (h : ∀ i, a i ≠ 0) (h0 : ∑ i, a i = 0) : 8 ≤ wins a := by
  rw [Fin.sum_univ_three] at h0
  have key : ∀ z : Fin 3 → ℤ, 8 ≤ #{s : Fin 3 → Fin 3 | 0 < ∑ i, if 0 = s i then z i else 0} →
      (∀ s : Fin 3 → Fin 3, 0 < (∑ i, if 0 = s i then z i else 0) → 0 < ∑ i, if 0 = s i then a i else 0) →
      8 ≤ wins a := by
    intro z hz himp
    refine hz.trans (card_le_card fun s hs => mem_filter.2 ⟨mem_univ _, ?_⟩)
    have := himp s (mem_filter.1 hs).2
    rw [Fin.sum_univ_three, h0]
    simp only [colourSums, pt]
    linarith
  have hor : ∀ i, a i < 0 ∨ 0 < a i := fun i => lt_or_gt_of_ne (h i)
  rcases hor 0 with x | x <;> rcases hor 1 with y | y <;> rcases hor 2 with w | w
  · linarith
  · refine key ![-1, -1, 2] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · refine key ![-1, 2, -1] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · refine key ![-2, 1, 1] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · refine key ![2, -1, -1] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · refine key ![1, -2, 1] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · refine key ![1, 1, -2] (by decide) fun s => ?_
    simp only [Fin.sum_univ_three]
    split_ifs <;> first | (norm_num; done) | (norm_num; linarith)
  · linarith

/-- The classification. -/
theorem classification {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} (h : ∀ i, a i ≠ 0)
    (hw : 27 * wins a ≤ 8 * 3 ^ m) :
    (m = 2 ∧ ∑ i, a i = 0) ∨ (m = 3 ∧ ∀ i j, a i = a j) ∨
      (∑ i, a i = 0 ∧ 8 * 3 ^ m ≤ 27 * wins a) := by
  obtain ⟨s, hs⟩ := exists_tie hw
  have hpt : 0 < ties a := card_pos.2 ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩
  by_cases h8 : 8 ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h8
    exact absurd hw (few_of_eight (n := n) h)
  push Not at h8
  interval_cases m
  · -- one entry
    exfalso
    have h1 := congrFun hs (s 0)
    have h2 := congrFun hs (s 0 + 1)
    have : ¬s 0 + 1 = s 0 := by generalize s 0 = c; revert c; decide
    simp [colourSums, pt, this] at h1 h2
    exact h 0 (by linarith)
  · -- two entries
    refine Or.inl ⟨rfl, ?_⟩
    obtain ⟨c, hc0, hc1⟩ : ∃ c : Fin 3, c ≠ s 0 ∧ c ≠ s 1 := by
      generalize s 0 = x; generalize s 1 = y; revert x y; decide
    have h1 := congrFun hs c
    simp only [colourSums, pt, Fin.sum_univ_two, hc0, hc1, ite_false, add_zero] at h1 ⊢
    linarith
  · -- three entries
    by_cases hc : ∃ c : Fin 3, c ≠ s 0 ∧ c ≠ s 1 ∧ c ≠ s 2
    · obtain ⟨c, h1, h2, h3⟩ := hc
      have h4 := congrFun hs c
      have h0 : ∑ i, a i = 0 := by
        simp only [colourSums, pt, Fin.sum_univ_three, h1, h2, h3, ite_false, add_zero] at h4 ⊢
        linarith
      exact Or.inr (Or.inr ⟨h0, by have := wins_three h h0; omega⟩)
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hdis : s 0 ≠ s 1 ∧ s 0 ≠ s 2 ∧ s 1 ≠ s 2 := by
        revert hc
        generalize s 0 = x; generalize s 1 = y; generalize s 2 = z; revert x y z; decide
      obtain ⟨d1, d2, d3⟩ := hdis
      have key : ∀ i, a i = (∑ i, a i) / 3 := by
        intro i
        have h4 := congrFun hs (s i)
        rw [← h4]
        fin_cases i <;> simp [colourSums, pt, Fin.sum_univ_three, d1, d2, d3, d1.symm, d2.symm, d3.symm]
      exact fun i j => (key i).trans (key j).symm
  · -- four entries
    refine Or.inr (Or.inr ?_)
    by_cases hp : ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ |a i| ≠ |a j| ∧
        |a k| ≠ |a l|
    · obtain ⟨i, j, k, l, h1, h2, h3, h4, h5, h6, hij, hkl⟩ := hp
      obtain ⟨σ, s0, s1, s2, s3⟩ := exists_four (n := 0) h1 h2 h3 h4 h5 h6
      let b : Fin (2 + 2) → ℝ := a ∘ σ
      have hb : ∀ i, b i ≠ 0 := fun i => h _
      have hb01 : |b 0| ≠ |b 1| := by
        change |a (σ (Fin.castAdd 0 0))| ≠ |a (σ (Fin.castAdd 0 1))|
        rw [s0, s1]; exact hij
      have hb23 : |b 2| ≠ |b 3| := by
        change |a (σ (Fin.castAdd 0 2))| ≠ |a (σ (Fin.castAdd 0 3))|
        rw [s2, s3]; exact hkl
      have hsum : ∑ i, b i = ∑ i, a i := Fintype.sum_equiv σ _ _ fun i => rfl
      have hties : ties b = ties a := by
        unfold ties; rw [hsum]; exact ties_perm a σ _
      have ht := pow_le_ties hw
      have hle : ties b ≤ 9 := by
        have h1 := hits_sq_le b fun _ => (∑ i, b i) / 3
        have h2 := collisions_pair (a := fun i => b (Fin.castAdd 2 i)) (fun i => hb _) hb01
        have h3 := collisions_pair (a := fun i => b (Fin.natAdd 2 i)) (fun i => hb _) hb23
        have h4 : ties b ^ 2 ≤ 9 * 9 := h1.trans (Nat.mul_le_mul h2 h3)
        generalize ties b = x at h4 ⊢
        nlinarith
      refine ⟨hsum ▸ total_of_pairs hb hb01 hb23 (by rw [hties]; omega), ?_⟩
      have := pow_le_ties_add_wins a
      omega
    · push Not at hp
      obtain ⟨i₀, hi₀⟩ := nearly_equal (by norm_num) (fun i => |a i|)
        fun i j k l h1 h2 h3 h4 h5 h6 hij => hp i j k l h1 h2 h3 h4 h5 h6 hij
      obtain ⟨σ, c, hc, ε, e, he, he0, hz⟩ := exists_integers (m := 3) (by norm_num) h i₀ hi₀ hpt
      have h1 : wins a = _ := (wins_perm a σ).symm.trans (wins_eq hc _ hz)
      rw [h1] at hw ⊢
      obtain ⟨h2, h3⟩ := check_four ε e (by simpa using he) he0 hw
      exact ⟨by rw [total_eq hz, h2]; simp, h3⟩
  · -- five entries
    exfalso
    obtain ⟨i₀, hi₀⟩ := equal_of_five h hw
    obtain ⟨σ, c, hc, ε, e, he, he0, hz⟩ := exists_integers (m := 4) (by norm_num) h i₀ hi₀ hpt
    have h1 : wins a = winCount 5 (oneOdd e ε) (∑ i, oneOdd e ε i) := (wins_perm a σ).symm.trans (wins_eq hc _ hz)
    rw [h1] at hw
    have := check_five ε e (by simpa using he) he0
    omega
  · -- six entries
    exfalso
    have heq := equal_of_six (n := 0) h hw
    obtain ⟨σ, c, hc, ε, e, he, he0, hz⟩ := exists_integers (m := 5) (by norm_num) h 0
      (fun i j _ _ => heq i j) hpt
    have h1 : wins a = winCount 6 (oneOdd e ε) (∑ i, oneOdd e ε i) := (wins_perm a σ).symm.trans (wins_eq hc _ hz)
    rw [h1] at hw
    have := check_six ε e (unit_of_equal hc hz (heq _ _))
    omega
  · -- seven entries
    exfalso
    have heq := equal_of_six (n := 1) h hw
    obtain ⟨σ, c, hc, ε, e, he, he0, hz⟩ := exists_integers (m := 6) (by norm_num) h 0
      (fun i j _ _ => heq i j) hpt
    have h1 : wins a = winCount 7 (oneOdd e ε) (∑ i, oneOdd e ε i) := (wins_perm a σ).symm.trans (wins_eq hc _ hz)
    rw [h1] at hw
    have := check_seven ε e (unit_of_equal hc hz (heq _ _))
    omega

end NonnegativeSums
