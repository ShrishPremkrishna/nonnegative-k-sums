import NonnegativeSums.Ending

/-!
# Excluding the other patterns
-/

namespace NonnegativeSums

open Finset Filter Topology Function

variable {l : Ultrafilter ℕ} {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {m : ℕ} {e : ℕ → Fin m → ℕ}
  {a : Fin m → ℝ}

/-- Samples of nearly the same size have nearly the same sums. -/
lemma nearby {R : Finset ℕ} {y : ℕ → ℝ} (h0 : ∑ i ∈ R, y i = 0) (h1 : ∑ i ∈ R, y i ^ 2 = 1)
    {b b' : ℕ} (hb : b ≤ #R) (hb' : b' ≤ #R) {w : ℝ} (hw : 0 < w) :
    pr R b' (fun T => w ≤ ∑ i ∈ T, y i) ≤ pr R b (fun T => 0 ≤ ∑ i ∈ T, y i) +
      |(b : ℝ) - b'| / #R / w ^ 2 := by
  classical
  have hcard : Fintype.card R = #R := Fintype.card_coe R
  have : Nonempty (Fin #R ↪ R) := Embedding.nonempty_of_card_le (by simp)
  let B : ℕ → Finset (Fin #R) := fun b => univ.filter fun i => (i : ℕ) < b
  have hBc : ∀ b ≤ #R, #(B b) = b := by
    intro b hb
    simp only [B]
    rw [Fin.card_filter_val_lt]; exact min_eq_right hb
  let Δ := symmDiff (B b) (B b')
  have hΔ : (#Δ : ℝ) = |(b : ℝ) - b'| := by
    rcases le_total b b' with h | h
    · have hsub : B b ⊆ B b' := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le h⟩
      have : #Δ = b' - b := by
        simp only [Δ]
        rw [symmDiff_of_le hsub, card_sdiff_of_subset hsub, hBc b hb, hBc b' hb']
      rw [this, Nat.cast_sub h, abs_of_nonpos (by have : (b : ℝ) ≤ b' := by exact_mod_cast h
                                                  linarith)]; ring
    · have hsub : B b' ⊆ B b := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le h⟩
      have : #Δ = b - b' := by
        simp only [Δ]
        rw [symmDiff_of_ge hsub, card_sdiff_of_subset hsub, hBc b hb, hBc b' hb']
      rw [this, Nat.cast_sub h, abs_of_nonneg (by have : (b' : ℝ) ≤ b := by exact_mod_cast h
                                                  linarith)]
  have hm : ∀ (S : Finset (Fin #R)) (Q : ℝ → Prop), avg (fun e : Fin #R ↪ R =>
      if Q (∑ p ∈ S.map e, y p) then (1 : ℝ) else 0) = pr R #S fun T => Q (∑ i ∈ T, y i) := fun S Q =>
    (avg_image (X := R) S fun T => Q (∑ p ∈ T, y p)).trans (pr_sum_subtype R #S y Q)
  have hΔle : pr R #Δ (fun T => w ≤ |∑ i ∈ T, y i|) ≤ |(b : ℝ) - b'| / #R / w ^ 2 := by
    rcases R.eq_empty_or_nonempty with rfl | hne
    · simp at h1
    have h4 := chebyshev_ratio hne y (show #Δ ≤ #R by simpa using card_le_univ Δ) hw
    rw [h0, h1, mul_zero, mul_one, hΔ] at h4
    simpa using h4
  have e1 := hm (B b') fun t => w ≤ t
  have e2 := hm (B b) fun t => 0 ≤ t
  have e3 := hm Δ fun t => w ≤ |t|
  rw [hBc b' hb'] at e1
  rw [hBc b hb] at e2
  rw [← e1, ← e2]
  refine le_trans ?_ (add_le_add_right (e3.le.trans hΔle) _)
  rw [← avg_add]
  refine avg_mono fun e => ?_
  have p2 : (0 : ℝ) ≤ if 0 ≤ ∑ p ∈ (B b).map e, y p then (1 : ℝ) else 0 := by positivity
  have p3 : (0 : ℝ) ≤ if w ≤ |∑ p ∈ Δ.map e, y p| then (1 : ℝ) else 0 := by positivity
  by_cases q1 : w ≤ ∑ p ∈ (B b').map e, y p
  · rw [ite_eq_left q1]
    by_cases q2 : 0 ≤ ∑ p ∈ (B b).map e, y p
    · rw [ite_eq_left q2]; linarith
    · have q3 : w ≤ |∑ p ∈ Δ.map e, y p| := by
        rw [sum_map] at q1 q2 ⊢
        have hle : w ≤ |∑ i ∈ B b', y (e i) - ∑ i ∈ B b, y (e i)| :=
          le_trans (by linarith) (le_abs_self _)
        refine hle.trans (le_of_eq ?_)
        rcases le_total b b' with h | h
        · have hsub : B b ⊆ B b' := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le h⟩
          simp only [Δ]
          rw [symmDiff_of_le hsub, sum_sdiff_eq_sub hsub]
        · have hsub : B b' ⊆ B b := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le h⟩
          simp only [Δ]
          rw [symmDiff_of_ge hsub, sum_sdiff_eq_sub hsub, abs_sub_comm]
      rw [ite_eq_left q3]; linarith
  · rw [ite_eq_right q1]; linarith

/-- Two disjoint samples that lose, with a remainder that does not win clearly, have nearly equal sums. -/
lemma window_le {R : Finset ℕ} {y : ℕ → ℝ} (h0 : ∑ i ∈ R, y i = 0) {b : ℕ} (hb : 2 * b ≤ #R) (w : ℝ) :
    1 ≤ 2 * pr R b (fun T => 0 ≤ ∑ i ∈ T, y i) + pr R (#R - 2 * b) (fun T => w ≤ ∑ i ∈ T, y i) +
      avg fun e : Fin b × Bool ↪ R => if |halfDiff (fun i : R => y i) e| ≤ w then (1 : ℝ) else 0 := by
  classical
  have := nonempty_pairing (X := R) (a := b) (by rwa [Fintype.card_coe])
  have h1 := avg_half (R := R) (a := b) hb true y fun t => 0 ≤ t
  have h2 := avg_half (R := R) (a := b) hb false y fun t => 0 ≤ t
  have hW : #(univ : Finset (Fin b × Bool)) = 2 * b := by simp [mul_comm]
  have h3 : avg (fun e : Fin b × Bool ↪ R => if w ≤ -∑ p ∈ univ.map e, y p then (1 : ℝ) else 0) =
      pr R (#R - 2 * b) fun T => w ≤ ∑ i ∈ T, y i := by
    refine (avg_image (X := R) univ fun T => w ≤ -∑ p ∈ T, y p).trans ?_
    rw [hW]
    refine (pr_sum_subtype R (2 * b) y fun t => w ≤ -t).trans ?_
    rw [pr_compl hb]
    refine le_antisymm (pr_mono fun T hT _ h => ?_) (pr_mono fun T hT _ h => ?_)
    · rw [sum_sdiff_eq_sub hT, h0] at h; linarith
    · rw [sum_sdiff_eq_sub hT, h0]; linarith
  rw [← h3, two_mul]
  nth_rw 1 [← h1]
  rw [← h2, ← avg_add, ← avg_add, ← avg_add]
  refine (le_of_eq (avg_const 1).symm).trans (avg_mono fun e => ?_)
  have hd := halfDiff_eq (fun i : R => y i) e
  have hWs : ∑ p ∈ univ.map e, y p = ∑ p ∈ (halfSet b true).map e, y p + ∑ p ∈ (halfSet b false).map e, y p := by
    rw [sum_map, sum_halfSet (fun i : R => y i), sum_halfSet (fun i : R => y i), ← sum_add_distrib,
      Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp
  have p1 : (0 : ℝ) ≤ if 0 ≤ ∑ p ∈ (halfSet b true).map e, y p then (1 : ℝ) else 0 := by positivity
  have p2 : (0 : ℝ) ≤ if 0 ≤ ∑ p ∈ (halfSet b false).map e, y p then (1 : ℝ) else 0 := by positivity
  have p3 : (0 : ℝ) ≤ if w ≤ -∑ p ∈ univ.map e, y p then (1 : ℝ) else 0 := by positivity
  have p4 : (0 : ℝ) ≤ if |halfDiff (fun i : R => y i) e| ≤ w then (1 : ℝ) else 0 := by positivity
  by_cases q1 : 0 ≤ ∑ p ∈ (halfSet b true).map e, y p
  · rw [ite_eq_left q1]; linarith
  by_cases q2 : 0 ≤ ∑ p ∈ (halfSet b false).map e, y p
  · rw [ite_eq_left q2]; linarith
  by_cases q3 : w ≤ -∑ p ∈ univ.map e, y p
  · rw [ite_eq_left q3]; linarith
  have q4 : |halfDiff (fun i : R => y i) e| ≤ w := by
    rw [hWs] at q3
    rw [hd, abs_le]
    constructor <;> linarith
  rw [ite_eq_left q4]; linarith

lemma Head.tendsto_card_rest (h : Head l R x e a) (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) :
    Tendsto (fun j => (#(rest R e j) : ℝ)) l atTop := by
  refine (tendsto_atTop_add_const_right (l : Filter ℕ) (-(m : ℝ)) hN).congr' ?_
  filter_upwards [h.card_rest, hN.eventually_ge_atTop (m : ℝ)] with j h1 h2
  rw [h1, Nat.cast_sub (by exact_mod_cast h2)]; ring

/-- A pattern whose conditional mean is nonnegative, for samples of half the population. -/
lemma Head.tie_half (h : Head l R x e a) (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ}
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 2))) {D : Finset (Fin m)} {g : ℝ}
    (hg : Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 g))
    (hmean : ∀ᶠ j in (l : Filter ℕ), 0 ≤ ((b j - #D : ℕ) : ℝ) / (#(R j) - m : ℕ) * ∑ i ∈ rest R e j, x j i +
      ∑ i ∈ D, x j (e j i)) : 1 / 4 ≤ g := by
  have hr : Tendsto (fun j => ((b j - #D : ℕ) : ℝ) / #(rest R e j)) l (𝓝 (1 / 2)) := by
    refine (tendsto_ratio hN hb (by norm_num) m #D).congr' ?_
    filter_upwards [h.card_rest] with j h1
    rw [h1]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := half_sample l (R := rest R e) (x := x) (h.tendsto_card_rest hN) hr hε
  have h2 : 1 / 4 - ε ≤ g := by
    refine ge_of_tendsto hg ?_
    filter_upwards [h1, hmean, h.card_rest] with j h3 h4 h5
    refine h3.trans (pr_mono fun T _ _ hT => ?_)
    rw [h5] at hT; linarith
  linarith

lemma Head.tie_some (h : Head l R x e a) (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ}
    (hp : 1 / 8 < p) (hp1 : p < 1 / 2)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) {D : Finset (Fin m)} {g : ℝ} (hg0 : 0 ≤ g)
    (hg : Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 g))
    (hmean : ∀ᶠ j in (l : Filter ℕ), 0 ≤ ((b j - #D : ℕ) : ℝ) / (#(R j) - m : ℕ) * ∑ i ∈ rest R e j, x j i +
      ∑ i ∈ D, x j (e j i)) : 0 < g := by
  have hr : Tendsto (fun j => ((b j - #D : ℕ) : ℝ) / #(rest R e j)) l (𝓝 p) := by
    refine (tendsto_ratio hN hb (by linarith) m #D).congr' ?_
    filter_upwards [h.card_rest] with j h1
    rw [h1]
  refine hg0.lt_of_ne fun h0 => ?_
  rw [← h0] at hg
  refine some_sample l (R := rest R e) (x := x) hp hp1 (h.tendsto_card_rest hN) hr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun j => pr_nonneg _ _ _) ?_
  filter_upwards [hmean, h.card_rest] with j h4 h5
  refine pr_mono fun T _ _ hT => ?_
  rw [h5] at hT; linarith

/-- Either the empty or the full pattern has a nonnegative conditional mean. -/
lemma Head.mean_sign (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) :
    ∃ D : Finset (Fin m), (D = ∅ ∨ D = univ) ∧ ∀ᶠ j in (l : Filter ℕ),
      0 ≤ ((b j - #D : ℕ) : ℝ) / (#(R j) - m : ℕ) * ∑ i ∈ rest R e j, x j i + ∑ i ∈ D, x j (e j i) := by
  rcases Ultrafilter.em l fun j => ∑ i, x j (e j i) ≤ 0 with h1 | h1
  · refine ⟨∅, Or.inl rfl, ?_⟩
    filter_upwards [h1, h.sum_rest h0] with j h2 h3
    rw [h3, sum_empty, add_zero]
    exact mul_nonneg (by positivity) (by linarith)
  · refine ⟨univ, Or.inr rfl, ?_⟩
    filter_upwards [h1, h.sum_rest h0, eventually_sizes (m := m) hN hp hp1 hb] with j h2 h3 h4
    rw [h3]
    have h5 : ((b j - #(univ : Finset (Fin m)) : ℕ) : ℝ) / (#(R j) - m : ℕ) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      rw [card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : b j - m ≤ #(R j) - m)
    push Not at h2
    nlinarith

/-- Too few nonnegative sums give a bounded number of exceptional elements. -/
lemma exists_head_of_rare (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : ∀ᶠ j in (l : Filter ℕ), 2 * b j ≤ #(R j) ∧ #(R j) ≤ 8 * b j)
    (hrare : ∀ w : ℝ, 0 < w → ∀ᶠ j in (l : Filter ℕ), 2 * pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) +
      pr (R j) (#(R j) - 2 * b j) (fun T => w ≤ ∑ i ∈ T, x j i) < 9 / 10) :
    ∃ m, 0 < m ∧ ∃ (e : ℕ → Fin m → ℕ) (c : Fin m → ℝ), Head l R x e c := by
  rcases dichotomy l h0 h1 hN hb with h | ⟨w, hw, hwin⟩
  · exact h
  · have hev : ∀ᶠ j in (l : Filter ℕ), False := by
      filter_upwards [hwin, hrare w hw, h0, hb] with j h2 h3 h4 h5
      have := window_le h4 h5.1 w
      linarith
    exact hev.exists.elim fun _ h => absurd h id

end NonnegativeSums
