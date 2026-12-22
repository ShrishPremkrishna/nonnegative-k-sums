import NonnegativeSums.Collisions

/-!
# Weights whose centred sum is rarely positive

Every index is chosen with probability one third. If a list of nonzero weights has a sum above its mean
with probability at most `8 / 27`, it is a pair `(c, -c)`, a triple `(c, c, c)`, or it has total zero.
-/

namespace NonnegativeSums

open Finset

/-- The number of colourings in which the sum in colour zero exceeds a third of the total. -/
noncomputable def wins {m : ℕ} (a : Fin m → ℝ) : ℕ := #{s | ∑ i, a i < 3 * colourSums a s 0}

/-- The number of colourings with equal sums in the three colours. -/
noncomputable def ties {m : ℕ} (a : Fin m → ℝ) : ℕ := hits a fun _ => (∑ i, a i) / 3

lemma sum_colourSums {m : ℕ} (a : Fin m → ℝ) (s : Fin m → Fin 3) :
    ∑ j, colourSums a s j = ∑ i, a i := by
  simp only [colourSums]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [pt]

lemma colourSums_comp {m : ℕ} (a : Fin m → ℝ) (s : Fin m → Fin 3) (π : Equiv.Perm (Fin 3)) (j : Fin 3) :
    colourSums a (π ∘ s) (π j) = colourSums a s j := by
  simp [colourSums, pt]

lemma pow_le_ties_add_wins {m : ℕ} (a : Fin m → ℝ) : 3 ^ m ≤ ties a + 3 * wins a := by
  have hc : ∀ c : Fin 3, #{s | ∑ i, a i < 3 * colourSums a s c} = wins a := by
    intro c
    refine card_equiv ((Equiv.refl (Fin m)).arrowCongr (Equiv.swap c 0)) fun s => ?_
    have h := colourSums_comp a s (Equiv.swap c 0) c
    rw [Equiv.swap_apply_left] at h
    simp only [mem_filter, mem_univ, true_and]
    rw [← h]; rfl
  have hcov : (univ : Finset (Fin m → Fin 3)) ⊆
      (univ.filter fun s => colourSums a s = fun _ => (∑ i, a i) / 3) ∪
        univ.biUnion fun c : Fin 3 => univ.filter fun s => ∑ i, a i < 3 * colourSums a s c := by
    intro s _
    by_cases h : ∃ c : Fin 3, ∑ i, a i < 3 * colourSums a s c
    · obtain ⟨c, hc⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩)
    · push Not at h
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, funext fun j => ?_⟩)
      have h1 := sum_colourSums a s
      rw [Fin.sum_univ_three] at h1
      have h2 := h 0
      have h3 := h 1
      have h4 := h 2
      fin_cases j <;> simp <;> linarith
  have := (card_le_card hcov).trans (card_union_le _ _)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  refine this.trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  rw [sum_congr rfl fun c _ => hc c]; simp

lemma ties_perm {m : ℕ} (a : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (t : Fin 3 → ℝ) :
    hits (a ∘ σ) t = hits a t := by
  refine card_equiv (σ.arrowCongr (Equiv.refl _)) fun s => ?_
  have : colourSums a (s ∘ σ.symm) = colourSums (a ∘ σ) s := by
    funext j
    simp only [colourSums]
    exact (Fintype.sum_equiv σ _ _ fun i => by simp).symm
  simp only [mem_filter, mem_univ, true_and]
  rw [← this]; rfl

lemma wins_perm {m : ℕ} (a : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : wins (a ∘ σ) = wins a := by
  refine card_equiv (σ.arrowCongr (Equiv.refl _)) fun s => ?_
  have h1 : colourSums a (s ∘ σ.symm) = colourSums (a ∘ σ) s := by
    funext j
    simp only [colourSums]
    exact (Fintype.sum_equiv σ _ _ fun i => by simp).symm
  have h2 : ∑ i, (a ∘ σ) i = ∑ i, a i := Fintype.sum_equiv σ _ _ fun i => rfl
  simp only [mem_filter, mem_univ, true_and]
  rw [h2, ← h1]; rfl

/-! ### Bounds for the number of ties -/

lemma colourSums_sub (a : Fin 2 → ℝ) (s s' : Fin 2 → Fin 3) :
    colourSums a s - colourSums a s' = realJump (a 0) (a 1) ((s 0, s' 0), (s 1, s' 1)) := by
  funext j
  simp only [colourSums, realJump, move, pt, Fin.sum_univ_two, Pi.sub_apply]
  push_cast
  split_ifs <;> ring

/-- Pairs of colourings of two entries, entry by entry. -/
def quadEquiv : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) ≃ Quad where
  toFun p := ((p.1 0, p.2 0), (p.1 1, p.2 1))
  invFun q := (![q.1.1, q.2.1], ![q.1.2, q.2.2])
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  right_inv q := rfl

lemma collisions_pair {a : Fin 2 → ℝ} (h : ∀ i, a i ≠ 0) (hne : |a 0| ≠ |a 1|) : collisions a ≤ 9 := by
  have h1 := (pair_count (h 0) (h 1) 0).2 hne
  rw [ite_eq_left rfl] at h1
  refine le_trans (le_of_eq (card_equiv quadEquiv fun p => ?_)) h1
  simp only [mem_filter, mem_univ, true_and]
  rw [← sub_eq_zero, colourSums_sub]; rfl

lemma collisions_four {a b : Fin 2 → ℝ} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    collisions (Fin.append a b) ≤ 639 := by
  have h1 := card_add_eq_sq_le (realJump (a 0) (a 1)) (realJump (b 0) (b 1)) 0
  have h2 := pair_energy (ha 0) (ha 1)
  have h3 := pair_energy (hb 0) (hb 1)
  have h4 : collisions (Fin.append a b) =
      #{p : Quad × Quad | realJump (a 0) (a 1) p.1 + realJump (b 0) (b 1) p.2 = 0} := by
    symm
    refine card_equiv ((quadEquiv.symm.prodCongr quadEquiv.symm).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        ((Fin.appendEquiv 2 2).prodCongr (Fin.appendEquiv 2 2)))) fun q => ?_
    obtain ⟨x, y⟩ := q
    have e1 := colourSums_sub a (quadEquiv.symm x).1 (quadEquiv.symm x).2
    have e2 := colourSums_sub b (quadEquiv.symm y).1 (quadEquiv.symm y).2
    have e3 : colourSums (Fin.append a b) (Fin.append (quadEquiv.symm x).1 (quadEquiv.symm y).1) -
        colourSums (Fin.append a b) (Fin.append (quadEquiv.symm x).2 (quadEquiv.symm y).2) =
        realJump (a 0) (a 1) x + realJump (b 0) (b 1) y := by
      rw [colourSums_append, colourSums_append, add_sub_add_comm, e1, e2]; rfl
    simp only [mem_filter, mem_univ, true_and]
    rw [← e3, sub_eq_zero]; rfl
  rw [← h4] at h1
  nlinarith

/-- The change of the colour sums when one number changes its colour. -/
def gap (b : ℝ) (c : Fin 3 × Fin 3) : Fin 3 → ℝ := pt b c.2 - pt b c.1

lemma gap_eq_zero {b : ℝ} (hb : b ≠ 0) (c : Fin 3 × Fin 3) : gap b c = 0 ↔ c.1 = c.2 := by
  obtain ⟨c, d⟩ := c
  constructor
  · intro h
    by_contra hcd
    have hcd : c ≠ d := hcd
    have := congrFun h c
    simp [gap, pt, hcd] at this
    exact hb this
  · intro h
    have h : c = d := h
    subst h; simp [gap]

lemma collisions_three_aux (a : Fin 2 → ℝ) (b : Fin 1 → ℝ) :
    collisions (Fin.append a b) =
      #{p : Quad × (Fin 3 × Fin 3) | realJump (a 0) (a 1) p.1 = gap (b 0) p.2} := by
  symm
  refine card_equiv ((quadEquiv.symm.prodCongr ((Equiv.funUnique (Fin 1) (Fin 3)).symm.prodCongr
    (Equiv.funUnique (Fin 1) (Fin 3)).symm)).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      ((Fin.appendEquiv 2 1).prodCongr (Fin.appendEquiv 2 1)))) fun q => ?_
  obtain ⟨x, c, d⟩ := q
  have e1 := colourSums_sub a (quadEquiv.symm x).1 (quadEquiv.symm x).2
  have e2 : ∀ c : Fin 3, colourSums b (fun _ => c) = pt (b 0) c := by
    intro c; funext j; simp [colourSums]
  have e3 : colourSums (Fin.append a b) (Fin.append (quadEquiv.symm x).1 fun _ => c) -
      colourSums (Fin.append a b) (Fin.append (quadEquiv.symm x).2 fun _ => d) =
      realJump (a 0) (a 1) x - gap (b 0) (c, d) := by
    rw [colourSums_append, colourSums_append, add_sub_add_comm, e1, e2, e2]
    simp only [gap]
    change realJump (a 0) (a 1) x + _ = _
    abel
  simp only [mem_filter, mem_univ, true_and]
  rw [← sub_eq_zero, ← e3, sub_eq_zero]; rfl

lemma collisions_three_eq (a : Fin 2 → ℝ) (b : Fin 1 → ℝ) :
    collisions (Fin.append a b) =
      ∑ c : Fin 3 × Fin 3, #{x : Quad | realJump (a 0) (a 1) x = gap (b 0) c} := by
  rw [collisions_three_aux]
  simp only [card_filter]
  rw [Fintype.sum_prod_type_right]

lemma sum_diagonal (A B : ℕ) :
    ∑ c : Fin 3 × Fin 3, (if c.1 = c.2 then A else B) = 3 * A + 6 * B := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp; ring

/-- Three entries: fix the two colours of the last one. -/
lemma collisions_three {a : Fin 2 → ℝ} {b : Fin 1 → ℝ} (ha : ∀ i, a i ≠ 0) (hb : b 0 ≠ 0) :
    collisions (Fin.append a b) ≤ 93 ∧ (|a 0| ≠ |a 1| → collisions (Fin.append a b) ≤ 57) := by
  rw [collisions_three_eq]
  refine ⟨(sum_le_sum fun c _ => (pair_count (ha 0) (ha 1) (gap (b 0) c)).1).trans ?_, fun hne =>
    (sum_le_sum fun c _ => (pair_count (ha 0) (ha 1) (gap (b 0) c)).2 hne).trans ?_⟩
  · simp only [gap_eq_zero hb]; exact (sum_diagonal 15 8).le
  · simp only [gap_eq_zero hb]; exact (sum_diagonal 9 4).le.trans (by decide)

/-- The chosen entries first. -/
lemma exists_reorder {m n : ℕ} (e : Fin m → Fin (m + n)) (he : Function.Injective e) :
    ∃ σ : Equiv.Perm (Fin (m + n)), ∀ i, σ (Fin.castAdd n i) = e i := by
  classical
  have hc : Fintype.card {b : Fin (m + n) // b ∉ Set.range e} = n := by
    have h1 := Fintype.card_subtype_compl fun b => b ∈ Set.range e
    have h2 : Fintype.card {b // b ∈ Set.range e} = m := by
      rw [← Fintype.card_congr (Equiv.ofInjective e he), Fintype.card_fin]
    rw [h2, Fintype.card_fin] at h1
    omega
  refine ⟨finSumFinEquiv.symm.trans (((Equiv.ofInjective e he).sumCongr
    (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.sumCompl fun b => b ∈ Set.range e)), fun i => ?_⟩
  simp

lemma hits_append_le {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (t : Fin 3 → ℝ) {B : ℕ}
    (h : ∀ t', hits a t' ≤ B) : hits (Fin.append a b) t ≤ 3 ^ n * B := by
  have h1 : hits (Fin.append a b) t =
      #{p : (Fin m → Fin 3) × (Fin n → Fin 3) | colourSums a p.1 + colourSums b p.2 = t} := by
    refine (card_equiv (Fin.appendEquiv m n) fun p => ?_).symm
    simp only [mem_filter, mem_univ, true_and]
    rw [← colourSums_append]; rfl
  rw [h1, card_eq_sum_card_fiberwise (f := fun p : (Fin m → Fin 3) × (Fin n → Fin 3) => p.2) (t := univ)
    fun p _ => mem_univ _]
  have h2 : ∀ s' ∈ (univ : Finset (Fin n → Fin 3)),
      #{p ∈ univ.filter (fun p : (Fin m → Fin 3) × (Fin n → Fin 3) =>
        colourSums a p.1 + colourSums b p.2 = t) | p.2 = s'} ≤ B := by
    intro s' _
    refine le_trans (card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_)
      (h (t - colourSums b s'))
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hp ⊢
      rw [← hp.2, ← hp.1]; abel
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  simp

/-- A bound for some of the entries, in any order, bounds the ties. -/
lemma ties_le {m n : ℕ} {a : Fin (m + n) → ℝ} (e : Fin m → Fin (m + n)) (he : Function.Injective e)
    {B : ℕ} (h : ∀ t', hits (a ∘ e) t' ≤ B) : ties a ≤ 3 ^ n * B := by
  obtain ⟨σ, hσ⟩ := exists_reorder e he
  have h1 : a ∘ σ = Fin.append (a ∘ e) fun i => a (σ (Fin.natAdd m i)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [hσ]
    · simp
  unfold ties
  rw [← ties_perm a σ, h1]
  exact hits_append_le _ _ _ h

end NonnegativeSums
