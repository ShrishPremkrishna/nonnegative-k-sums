import NonnegativeSums.Patterns

/-!
# A random sample is at least its mean with positive probability

For samples of about half of a population the probability is at least `1 / 4 - o(1)`. For other fractions it
does not tend to zero.
-/

namespace NonnegativeSums

open Finset Filter Topology Function

/-- Near equality of two disjoint samples, in terms of a random pairing. -/
lemma avg_halfDiff_symm {X : Type} [Fintype X] [DecidableEq X] {a : ℕ} (x : X → ℝ) (w : ℝ)
    (ha : 2 * a ≤ Fintype.card X) :
    avg (fun e : Fin a × Bool ↪ X => if halfDiff x e < -w then (1 : ℝ) else 0) =
      avg fun e : Fin a × Bool ↪ X => if w < halfDiff x e then (1 : ℝ) else 0 := by
  have := nonempty_pairing ha
  rw [← avg_restrict (swapPairs ∅) fun e : Fin a × Bool ↪ X => if w < halfDiff x e then (1 : ℝ) else 0]
  congr 1
  funext e
  have : halfDiff x ((swapPairs ∅).trans e) = -halfDiff x e := by
    unfold halfDiff
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [swapPairs]
  rw [this]
  exact ite_congr (propext ⟨fun h => by linarith, fun h => by linarith⟩) (fun _ => rfl) fun _ => rfl

/-- The first half of a pairing. -/
def halfSet (a : ℕ) (b : Bool) : Finset (Fin a × Bool) := univ ×ˢ {b}

lemma card_halfSet (a : ℕ) (b : Bool) : #(halfSet a b) = a := by simp [halfSet]

lemma sum_halfSet {X : Type} {a : ℕ} (x : X → ℝ) (e : Fin a × Bool ↪ X) (b : Bool) :
    ∑ p ∈ (halfSet a b).map e, x p = ∑ i, x (e (i, b)) := by
  rw [sum_map, halfSet, sum_product]
  simp

lemma halfDiff_eq {X : Type} {a : ℕ} (x : X → ℝ) (e : Fin a × Bool ↪ X) :
    halfDiff x e = ∑ p ∈ (halfSet a true).map e, x p - ∑ p ∈ (halfSet a false).map e, x p := by
  rw [sum_halfSet, sum_halfSet, ← sum_sub_distrib]; rfl

lemma pr_sum_subtype (R : Finset ℕ) (b : ℕ) (x : ℕ → ℝ) (Q : ℝ → Prop) :
    pr (univ : Finset R) b (fun T => Q (∑ p ∈ T, x p)) = pr R b fun T => Q (∑ i ∈ T, x i) := by
  have h := pr_subtype R b fun T => Q (∑ i ∈ T, x i)
  simp only [sum_map, Embedding.subtype_apply] at h
  exact h

open Classical in
/-- Random subsets of the subtype `R`, seen through a random pairing. -/
lemma avg_half {R : Finset ℕ} {a : ℕ} (ha : 2 * a ≤ #R) (b : Bool) (x : ℕ → ℝ) (Q : ℝ → Prop) :
    avg (fun e : Fin a × Bool ↪ R => if Q (∑ p ∈ (halfSet a b).map e, x p) then (1 : ℝ) else 0) =
      pr R a fun T => Q (∑ i ∈ T, x i) := by
  have := nonempty_pairing (X := R) (a := a) (by rwa [Fintype.card_coe])
  have h := avg_image (X := R) (halfSet a b) fun T => Q (∑ p ∈ T, x p)
  refine h.trans ?_
  rw [card_halfSet]
  exact pr_sum_subtype R a x Q

/-- For a population of total zero and squares adding up to one, either all but boundedly many numbers are
small, or two disjoint samples have different sums with probability at least nine tenths. -/
theorem dichotomy (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {a : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (ha : ∀ᶠ j in (l : Filter ℕ), 2 * a j ≤ #(R j) ∧ #(R j) ≤ 8 * a j) :
    (∃ m, 0 < m ∧ ∃ (e : ℕ → Fin m → ℕ) (c : Fin m → ℝ), Head l R x e c) ∨
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ j in (l : Filter ℕ), avg (fun e : Fin (a j) × Bool ↪ R j =>
      if |halfDiff (fun i : R j => x j i) e| ≤ w then (1 : ℝ) else 0) ≤ 1 / 10 := by
  have hbig : ∀ᶠ j in (l : Filter ℕ), 2 * headBound ≤ #(R j) := by
    filter_upwards [hN.eventually_ge_atTop ((2 * headBound : ℕ) : ℝ)] with j hj
    exact_mod_cast hj
  by_cases h : ∀ w : ℝ, 0 < w → ∀ᶠ j in (l : Filter ℕ), ¬2 * signC * w ^ 2 ≤
      a j * energy (fun i : R j => x j i) w / (Fintype.card (R j) * (Fintype.card (R j) - 1))
  · refine Or.inl (exists_head l h1 hN fun w hw => ?_)
    filter_upwards [h0, h1, ha, hbig, h w hw] with j h2 h3 h4 h5 h6
    exact exists_small_tail_finset h2 h3.le hw h5 h4.2 h6
  · push Not at h
    obtain ⟨w, hw, h⟩ := h
    refine Or.inr ⟨w, hw, ?_⟩
    filter_upwards [h, ha, hbig] with j h2 h3 h4
    have h5 : 10 ≤ #(R j) := le_trans (by unfold headBound; norm_num) h4
    exact halfDiff_window hw (by rwa [Fintype.card_coe]) (by rw [Fintype.card_coe]; exact h3.1) h2

/-- Scaling a population of total zero, not identically zero, to squares with sum one. -/
lemma exists_normalized {R : Finset ℕ} {x : ℕ → ℝ} (h0 : ∑ i ∈ R, x i = 0) (hne : ∑ i ∈ R, x i ^ 2 ≠ 0) :
    ∃ y : ℕ → ℝ, ∑ i ∈ R, y i = 0 ∧ ∑ i ∈ R, y i ^ 2 = 1 ∧
      ∀ T : Finset ℕ, 0 ≤ ∑ i ∈ T, y i ↔ 0 ≤ ∑ i ∈ T, x i := by
  have hpos : 0 < ∑ i ∈ R, x i ^ 2 := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) hne.symm
  set s := Real.sqrt (∑ i ∈ R, x i ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  refine ⟨fun i => x i / s, ?_, ?_, fun T => ?_⟩
  · rw [← sum_div, h0, zero_div]
  · simp only [div_pow]
    rw [← sum_div, Real.sq_sqrt hpos.le, div_self hne]
  · rw [← sum_div, div_nonneg_iff]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hs), fun h => Or.inl ⟨h, hs.le⟩⟩

lemma tendsto_div_of_le {l : Filter ℕ} {N b : ℕ → ℕ} {p : ℝ}
    (hb : Tendsto (fun j => (b j : ℝ) / N j) l (𝓝 p)) (hN : Tendsto (fun j => (N j : ℝ)) l atTop) :
    (∀ c : ℝ, p < c → ∀ᶠ j in l, (b j : ℝ) < c * N j) ∧
      ∀ c : ℝ, c < p → ∀ᶠ j in l, c * (N j : ℝ) < b j := by
  constructor
  · intro c hc
    filter_upwards [hb.eventually_lt_const hc, hN.eventually_gt_atTop 0] with j h1 h2
    rwa [div_lt_iff₀ h2] at h1
  · intro c hc
    filter_upwards [hb.eventually_const_lt hc, hN.eventually_gt_atTop 0] with j h1 h2
    rwa [lt_div_iff₀ h2] at h1

/-- Independent fair choices: at least a quarter of the patterns have a positive centred sum. -/
lemma quarter_le {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} (h : ∀ i, a i ≠ 0) {g : Finset (Fin m) → ℝ}
    (hg0 : ∀ D, 0 ≤ g D) (hg : ∀ D, 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i → g D = 1) :
    1 / 4 ≤ ∑ D : Finset (Fin m), (1 / 2 : ℝ) ^ #D * (1 - 1 / 2) ^ (m - #D) * g D := by
  have hw : ∀ D : Finset (Fin m), (1 / 2 : ℝ) ^ #D * (1 - 1 / 2) ^ (m - #D) = (1 / 2) ^ m := by
    intro D
    have : #D ≤ m := (card_le_univ D).trans (by simp)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' this]
  simp_rw [hw]
  rw [← mul_sum]
  let X : Finset (Fin m) → ℝ := fun D => ∑ i ∈ D, a i - 1 / 2 * ∑ i, a i
  have hXc : ∀ D, X Dᶜ = -X D := by
    intro D
    have := sum_add_sum_compl D a
    simp only [X]; linarith
  let i₀ : Fin m := ⟨0, hm⟩
  let flip : Finset (Fin m) → Finset (Fin m) := fun D => symmDiff D {i₀}
  have hflip : ∀ D, X D = 0 → X (flip D) ≠ 0 := by
    intro D h1 h2
    have h3 : ∑ i ∈ flip D, a i = ∑ i ∈ D, a i := by simp only [X] at h1 h2; linarith
    by_cases hi : i₀ ∈ D
    · have : flip D = D.erase i₀ := by ext i; simp [flip, mem_symmDiff]; aesop
      rw [this] at h3
      have := add_sum_erase D a hi
      exact h i₀ (by linarith)
    · have : flip D = insert i₀ D := by ext i; simp [flip, mem_symmDiff]; aesop
      rw [this, sum_insert hi] at h3
      exact h i₀ (by linarith)
  -- pairs `D`, `flip D`, and complements
  have key : ∀ D, (1 : ℝ) ≤ g D + g Dᶜ + (g (flip D) + g (flip D)ᶜ) := by
    intro D
    have h1 : ∀ E, X E ≠ 0 → (1 : ℝ) ≤ g E + g Eᶜ := by
      intro E hE
      rcases lt_or_gt_of_ne hE with h2 | h2
      · have : g Eᶜ = 1 := hg _ (by have := hXc E; simp only [X] at this h2 ⊢; linarith)
        linarith [hg0 E]
      · have : g E = 1 := hg _ (by simp only [X] at h2; linarith)
        linarith [hg0 Eᶜ]
    by_cases hD : X D = 0
    · linarith [h1 _ (hflip D hD), hg0 D, hg0 Dᶜ]
    · linarith [h1 _ hD, hg0 (flip D), hg0 (flip D)ᶜ]
  have hs := sum_le_sum fun D (_ : D ∈ (univ : Finset (Finset (Fin m)))) => key D
  have hinv : Function.Involutive flip := fun D => by simp [flip]
  have e1 : ∑ D : Finset (Fin m), g Dᶜ = ∑ D, g D :=
    Fintype.sum_equiv (compl_involutive (α := Finset (Fin m))).toPerm _ _ fun D => rfl
  have e2 : ∑ D : Finset (Fin m), g (flip D) = ∑ D, g D := Fintype.sum_equiv hinv.toPerm _ _ fun D => rfl
  have e3 : ∑ D : Finset (Fin m), g (flip D)ᶜ = ∑ D, g Dᶜ :=
    Fintype.sum_equiv hinv.toPerm _ (fun D => g Dᶜ) fun D => rfl
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, e3, e1, e2, sum_const, card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  push_cast at hs
  have h2 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have h3 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  nlinarith

lemma tendsto_complement {l : Filter ℕ} {N b : ℕ → ℕ} {p : ℝ} (hb : Tendsto (fun j => (b j : ℝ) / N j) l (𝓝 p))
    (hN : Tendsto (fun j => (N j : ℝ)) l atTop) (hle : ∀ᶠ j in l, b j ≤ N j) :
    Tendsto (fun j => ((N j - b j : ℕ) : ℝ) / N j) l (𝓝 (1 - p)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).congr' ?_
  filter_upwards [hle, hN.eventually_gt_atTop 0] with j h1 h2
  rw [Nat.cast_sub h1, sub_div, div_self h2.ne']

/-- Half samples, smaller half: one tail of the difference of the halves suffices. -/
lemma half_of_window {R : Finset ℕ} {x : ℕ → ℝ} (h0 : ∑ i ∈ R, x i = 0) (h1 : ∑ i ∈ R, x i ^ 2 = 1)
    {a : ℕ} (ha : 2 * a ≤ #R) (hR : R.Nonempty) {w : ℝ} (hw : 0 < w)
    (hwin : avg (fun e : Fin a × Bool ↪ R => if |halfDiff (fun i : R => x i) e| ≤ w then (1 : ℝ) else 0) ≤
      1 / 10) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    9 / 20 - ((#R - 2 * a : ℕ) : ℝ) / #R / w ^ 2 ≤ pr R a fun T => 0 ≤ s * ∑ i ∈ T, x i := by
  classical
  have hcard : Fintype.card R = #R := Fintype.card_coe R
  have := nonempty_pairing (X := R) (a := a) (by rwa [hcard])
  have hsymm := avg_halfDiff_symm (X := R) (a := a) (fun i => x i) w (by rwa [hcard])
  -- one tail
  have htail : 9 / 20 ≤ avg fun e : Fin a × Bool ↪ R => if w < s * halfDiff (fun i : R => x i) e
      then (1 : ℝ) else 0 := by
    have h2 : (1 : ℝ) ≤ avg (fun e : Fin a × Bool ↪ R =>
        if |halfDiff (fun i : R => x i) e| ≤ w then (1 : ℝ) else 0) +
        (avg (fun e : Fin a × Bool ↪ R => if halfDiff (fun i : R => x i) e < -w then (1 : ℝ) else 0) +
        avg fun e : Fin a × Bool ↪ R => if w < halfDiff (fun i : R => x i) e then (1 : ℝ) else 0) := by
      rw [← avg_add, ← avg_add]
      refine (le_of_eq (avg_const 1).symm).trans (avg_mono fun e => ?_)
      by_cases h3 : |halfDiff (fun i : R => x i) e| ≤ w
      · rw [ite_eq_left h3]
        have h4 : (0 : ℝ) ≤ if halfDiff (fun i : R => x i) e < -w then (1 : ℝ) else 0 := by positivity
        have h5 : (0 : ℝ) ≤ if w < halfDiff (fun i : R => x i) e then (1 : ℝ) else 0 := by positivity
        linarith
      · rw [abs_le, not_and_or, not_le, not_le] at h3
        rcases h3 with h3 | h3
        · rw [ite_eq_left h3]
          have h4 : (0 : ℝ) ≤ if |halfDiff (fun i : R => x i) e| ≤ w then (1 : ℝ) else 0 := by positivity
          have h5 : (0 : ℝ) ≤ if w < halfDiff (fun i : R => x i) e then (1 : ℝ) else 0 := by positivity
          linarith
        · rw [ite_eq_left h3]
          have h4 : (0 : ℝ) ≤ if |halfDiff (fun i : R => x i) e| ≤ w then (1 : ℝ) else 0 := by positivity
          have h5 : (0 : ℝ) ≤ if halfDiff (fun i : R => x i) e < -w then (1 : ℝ) else 0 := by positivity
          linarith
    rcases hs with rfl | rfl
    · simp only [one_mul]; linarith
    · have : ∀ e : Fin a × Bool ↪ R, (w < -1 * halfDiff (fun i : R => x i) e) =
          (halfDiff (fun i : R => x i) e < -w) := fun e =>
        propext ⟨fun h => by linarith, fun h => by linarith⟩
      simp only [this]; linarith
  -- the elements outside the pairing
  let W : Finset (Fin a × Bool) := univ
  have hWc : #W = 2 * a := by simp [W, mul_comm]
  have hout : avg (fun e : Fin a × Bool ↪ R =>
      if w ≤ |∑ p ∈ W.map e, x p| then (1 : ℝ) else 0) ≤ ((#R - 2 * a : ℕ) : ℝ) / #R / w ^ 2 := by
    have h2 := avg_image (X := R) W fun T => w ≤ |∑ p ∈ T, x p|
    have h3 : pr (univ : Finset R) #W (fun T => w ≤ |∑ p ∈ T, x p|) = pr R (2 * a) fun T => w ≤ |∑ i ∈ T, x i| := by
      rw [hWc]
      exact pr_sum_subtype R (2 * a) x fun t => w ≤ |t|
    refine (h2.trans h3).le.trans ?_
    rw [pr_compl ha]
    have h4 := chebyshev_ratio hR x (Nat.sub_le #R (2 * a)) hw
    rw [h0, h1, mul_zero, mul_one] at h4
    refine le_trans (pr_mono fun T hT _ h5 => ?_) h4
    rw [sum_sdiff_eq_sub hT, h0, zero_sub, abs_neg] at h5
    rwa [sub_zero]
  have hmain : avg (fun e : Fin a × Bool ↪ R => if w < s * halfDiff (fun i : R => x i) e then (1 : ℝ) else 0) ≤
      avg (fun e : Fin a × Bool ↪ R => if 0 ≤ s * ∑ p ∈ (halfSet a true).map e, x p then (1 : ℝ) else 0) +
      avg fun e : Fin a × Bool ↪ R => if w ≤ |∑ p ∈ W.map e, x p| then (1 : ℝ) else 0 := by
    rw [← avg_add]
    refine avg_mono fun e => ?_
    have hWs : ∑ p ∈ W.map e, x p = ∑ p ∈ (halfSet a true).map e, x p + ∑ p ∈ (halfSet a false).map e, x p := by
      have : W.map e = (halfSet a true).map e ∪ (halfSet a false).map e := by
        rw [← map_union]; congr 1; ext ⟨i, b⟩; cases b <;> simp [W, halfSet]
      rw [this, sum_union]
      rw [Finset.disjoint_map, Finset.disjoint_left]
      rintro ⟨i, b⟩ h2 h3
      simp [halfSet] at h2 h3
      rw [h2] at h3; exact absurd h3 (by decide)
    have hd := halfDiff_eq (fun i : R => x i) e
    by_cases h2 : w < s * halfDiff (fun i : R => x i) e
    · rw [ite_eq_left h2]
      by_cases h3 : 0 ≤ s * ∑ p ∈ (halfSet a true).map e, x p
      · rw [ite_eq_left h3]
        have : (0 : ℝ) ≤ if w ≤ |∑ p ∈ W.map e, x p| then (1 : ℝ) else 0 := by positivity
        linarith
      · have h4 : w ≤ |∑ p ∈ W.map e, x p| := by
          rw [hWs]
          rw [hd] at h2
          push Not at h3
          rcases hs with rfl | rfl
          · refine le_trans ?_ (neg_le_abs _)
            linarith
          · refine le_trans ?_ (le_abs_self _)
            linarith
        rw [ite_eq_left h4]
        have : (0 : ℝ) ≤ if 0 ≤ s * ∑ p ∈ (halfSet a true).map e, x p then (1 : ℝ) else 0 := by positivity
        linarith
    · rw [ite_eq_right h2]; positivity
  have h5 := avg_half (R := R) (a := a) ha true x fun t => 0 ≤ s * t
  linarith

lemma pr_eq_one {R : Finset ℕ} {b : ℕ} (hb : b ≤ #R) {Q : Finset ℕ → Prop}
    (h : ∀ T ⊆ R, #T = b → Q T) : pr R b Q = 1 := by
  classical
  unfold pr
  rw [filter_true_of_mem fun T hT => h T (mem_powersetCard.1 hT).1 (mem_powersetCard.1 hT).2,
    card_powersetCard, div_self (choose_pos' hb).ne']

/-- Centred populations of total zero, scaled when they are not identically zero. -/
lemma exists_centred (R : Finset ℕ) (x : ℕ → ℝ) (b : ℕ) (hR : R.Nonempty) (hb : b ≤ #R) :
    pr R b (fun T => b / #R * ∑ i ∈ R, x i ≤ ∑ i ∈ T, x i) = 1 ∨
    ∃ y : ℕ → ℝ, ∑ i ∈ R, y i = 0 ∧ ∑ i ∈ R, y i ^ 2 = 1 ∧
      pr R b (fun T => b / #R * ∑ i ∈ R, x i ≤ ∑ i ∈ T, x i) = pr R b fun T => 0 ≤ ∑ i ∈ T, y i := by
  have hN : (#R : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  set c := (∑ i ∈ R, x i) / #R
  have h0 : ∑ i ∈ R, (x i - c) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; simp only [c]; field_simp; ring
  have hT : ∀ T : Finset ℕ, #T = b → (b / #R * ∑ i ∈ R, x i ≤ ∑ i ∈ T, x i ↔ 0 ≤ ∑ i ∈ T, (x i - c)) := by
    intro T hT
    have : ∑ i ∈ T, (x i - c) = ∑ i ∈ T, x i - b / #R * ∑ i ∈ R, x i := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hT]; simp only [c]; ring
    rw [this, sub_nonneg]
  by_cases hne : ∑ i ∈ R, (x i - c) ^ 2 = 0
  · refine Or.inl (pr_eq_one hb fun T hTR hTb => (hT T hTb).2 (sum_nonneg fun i hi => ?_))
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - c)).1 hne i (hTR hi)
    exact (pow_eq_zero_iff two_ne_zero |>.1 this).ge
  · obtain ⟨y, h1, h2, h3⟩ := exists_normalized h0 hne
    refine Or.inr ⟨y, h1, h2, le_antisymm (pr_mono fun T _ hTb h => ?_) (pr_mono fun T _ hTb h => ?_)⟩
    · exact (h3 T).2 ((hT T hTb).1 h)
    · exact (hT T hTb).2 ((h3 T).1 h)

/-- A sample of about half of a population is at least its mean with probability `1 / 4 - o(1)`. -/
theorem half_sample (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 2))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in (l : Filter ℕ), 1 / 4 - ε ≤ pr (R j) (b j) fun T =>
      b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i := by
  by_contra hcon
  have hcon := Ultrafilter.eventually_not.2 hcon
  obtain ⟨hup, hlow⟩ := tendsto_div_of_le hb hN
  have hle : ∀ᶠ j in (l : Filter ℕ), b j ≤ #(R j) := by
    filter_upwards [hup 1 (by norm_num)] with j hj
    rw [one_mul] at hj; exact_mod_cast hj.le
  have hRne : ∀ᶠ j in (l : Filter ℕ), (R j).Nonempty := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    exact card_pos.1 (by exact_mod_cast hj)
  have hex : ∀ j, ∃ y : ℕ → ℝ, ((R j).Nonempty ∧ b j ≤ #(R j) ∧ ¬1 / 4 - ε ≤ pr (R j) (b j) (fun T =>
      b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i)) → ∑ i ∈ R j, y i = 0 ∧ ∑ i ∈ R j, y i ^ 2 = 1 ∧
        pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, y i) < 1 / 4 - ε := by
    intro j
    by_cases h : (R j).Nonempty ∧ b j ≤ #(R j) ∧ ¬1 / 4 - ε ≤ pr (R j) (b j) (fun T =>
      b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i)
    · rcases exists_centred (R j) (x j) (b j) h.1 h.2.1 with h1 | ⟨y, h1, h2, h3⟩
      · exact absurd (by rw [h1]; linarith) h.2.2
      · exact ⟨y, fun _ => ⟨h1, h2, by rw [← h3]; exact not_le.1 h.2.2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose y hy using hex
  have hy' : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, y j i = 0 ∧ ∑ i ∈ R j, y j i ^ 2 = 1 ∧
      pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, y j i) < 1 / 4 - ε := by
    filter_upwards [hle, hRne, hcon] with j h1 h2 h3
    exact hy j ⟨h2, h1, h3⟩
  let a : ℕ → ℕ := fun j => min (b j) (#(R j) - b j)
  rcases dichotomy l (R := R) (x := y) (a := a) (hy'.mono fun j h => h.1) (hy'.mono fun j h => h.2.1) hN (by
    filter_upwards [hle, hup (7 / 8) (by norm_num), hlow (1 / 8) (by norm_num)] with j h1 h2 h3
    have h4 : 8 * b j ≤ 7 * #(R j) := by
      have : (8 : ℝ) * b j ≤ 7 * #(R j) := by linarith
      exact_mod_cast this
    have h5 : #(R j) ≤ 8 * b j := by
      have : (#(R j) : ℝ) ≤ 8 * b j := by linarith
      exact_mod_cast this
    simp only [a]; omega) with ⟨m, hm, e, c, hhead⟩ | ⟨w, hw, hwin⟩
  · obtain ⟨g, -, hg0, hg1, hlim⟩ := hhead.limits (hy'.mono fun j h => h.1) hN (by norm_num) (by norm_num) hb
    have h1 := quarter_le hm hhead.ne hg0 hg1
    have h2 := le_of_tendsto hlim (hy'.mono fun j h => h.2.2.le)
    linarith
  · have hsmall : Tendsto (fun j => ((#(R j) - 2 * a j : ℕ) : ℝ) / #(R j) / w ^ 2) l (𝓝 0) := by
      have h1 : Tendsto (fun j => |1 - 2 * ((b j : ℝ) / #(R j))|) l (𝓝 |1 - 2 * (1 / 2)|) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_mul 2)).abs
      have h2 : Tendsto (fun j => ((#(R j) - 2 * a j : ℕ) : ℝ) / #(R j)) l (𝓝 0) := by
        have e0 : |(1 : ℝ) - 2 * (1 / 2)| = 0 := by norm_num
        rw [e0] at h1
        refine h1.congr' ?_
        filter_upwards [hle, hN.eventually_gt_atTop 0] with j h3 h4
        have h5 : ((#(R j) - 2 * a j : ℕ) : ℝ) = |(#(R j) : ℝ) - 2 * b j| := by
          rcases le_total (b j) (#(R j) - b j) with h | h
          · have e1 : a j = b j := min_eq_left h
            rw [e1, Nat.cast_sub (by omega)]
            push_cast
            rw [abs_of_nonneg]
            have : ((2 * b j : ℕ) : ℝ) ≤ #(R j) := by exact_mod_cast (by omega : 2 * b j ≤ #(R j))
            push_cast at this; linarith
          · have e1 : a j = #(R j) - b j := min_eq_right h
            have e2 : #(R j) - 2 * a j = 2 * b j - #(R j) := by omega
            rw [e2, Nat.cast_sub (by omega)]
            push_cast
            rw [abs_of_nonpos]
            · ring
            · have : (#(R j) : ℝ) ≤ ((2 * b j : ℕ) : ℝ) := by exact_mod_cast (by omega : #(R j) ≤ 2 * b j)
              push_cast at this; linarith
        rw [h5, ← abs_of_pos h4, ← abs_div, abs_of_pos h4]
        congr 1
        field_simp
      simpa using h2.div_const (w ^ 2)
    have hev : ∀ᶠ j in (l : Filter ℕ), False := by
      filter_upwards [hy', hwin, hle, hRne, hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 20 by norm_num)]
        with j ⟨h1, h2, h3⟩ h4 h5 h6 h7
      have ha2 : 2 * a j ≤ #(R j) := by simp only [a]; omega
      rcases le_total (b j) (#(R j) - b j) with h | h
      · have e1 : a j = b j := min_eq_left h
        have h8 := half_of_window h1 h2 ha2 h6 hw h4 1 (Or.inl rfl)
        simp only [one_mul] at h8
        rw [e1] at h8 h7
        linarith
      · have e1 : a j = #(R j) - b j := min_eq_right h
        have h8 := half_of_window h1 h2 ha2 h6 hw h4 (-1) (Or.inr rfl)
        have h9 : pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, y j i) = pr (R j) (a j)
            fun T => 0 ≤ -1 * ∑ i ∈ T, y j i := by
          rw [pr_compl h5, e1]
          refine le_antisymm (pr_mono fun T hT _ h => ?_) (pr_mono fun T hT _ h => ?_)
          · rw [sum_sdiff_eq_sub hT, h1] at h; linarith
          · rw [sum_sdiff_eq_sub hT, h1]; linarith
        rw [h9] at h3
        linarith
    exact hev.exists.elim fun _ h => h

/-- If nonnegative sums are rare, the sums are small. -/
lemma small_of_rare {R : Finset ℕ} {y : ℕ → ℝ} (h0 : ∑ i ∈ R, y i = 0) (h1 : ∑ i ∈ R, y i ^ 2 = 1)
    {b : ℕ} (hb : b ≤ #R) {δ : ℝ} (hδ : 0 < δ) :
    pr R b (fun T => δ ≤ |∑ i ∈ T, y i|) ≤ 2 * Real.sqrt (pr R b fun T => 0 ≤ ∑ i ∈ T, y i) / δ := by
  classical
  set P := powersetCard b R
  set C : ℝ := (((#R).choose b : ℕ) : ℝ)
  have hC : 0 < C := choose_pos' hb
  set s : Finset ℕ → ℝ := fun T => ∑ i ∈ T, y i
  set Pp := P.filter fun T => 0 ≤ s T
  have hsum : ∑ T ∈ P, s T = 0 := by
    have h2 : ∀ T ∈ P, s T = ∑ i ∈ R, if i ∈ T then y i else 0 := by
      intro T hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powersetCard.1 hT).1]
    rw [sum_congr rfl h2, sum_comm]
    rcases b with _ | b
    · refine sum_eq_zero fun i _ => sum_eq_zero fun T hT => ?_
      have : T = ∅ := card_eq_zero.1 (mem_powersetCard.1 hT).2
      simp [this]
    · have h3 : ∀ i ∈ R, ∑ T ∈ P, (if i ∈ T then y i else 0) = ((#R - 1).choose b : ℝ) * y i := by
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_mem_powersetCard hi]
      rw [sum_congr rfl h3, ← mul_sum, h0, mul_zero]
  have hsq : ∑ T ∈ P, s T ^ 2 ≤ C := by
    refine (sum_sq_le h0 b).trans ?_
    rw [h1, mul_one]
    refine mul_le_of_le_one_right hC.le ?_
    exact div_le_one_of_le₀ (by exact_mod_cast hb) (Nat.cast_nonneg _)
  -- the positive part
  have hpp : ∑ T ∈ Pp, s T ≤ Real.sqrt (#Pp * C) := by
    refine Real.le_sqrt_of_sq_le ?_
    refine (sq_sum_le_card_mul_sum_sq (s := Pp) (f := s)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hsq
  have habs : ∑ T ∈ P, |s T| = 2 * ∑ T ∈ Pp, s T := by
    have h2 : ∀ T ∈ P, |s T| = 2 * (if 0 ≤ s T then s T else 0) - s T := by
      intro T _
      by_cases h : 0 ≤ s T
      · rw [ite_eq_left h, abs_of_nonneg h]; ring
      · rw [ite_eq_right h, abs_of_neg (not_le.1 h)]; ring
    rw [sum_congr rfl h2, sum_sub_distrib, hsum, sub_zero, ← mul_sum, ← sum_filter]
  have hmarkov : (#(P.filter fun T => δ ≤ |s T|) : ℝ) * δ ≤ 2 * Real.sqrt (#Pp * C) := by
    calc _ = ∑ T ∈ P.filter fun T => δ ≤ |s T|, δ := by simp
      _ ≤ ∑ T ∈ P.filter fun T => δ ≤ |s T|, |s T| := sum_le_sum fun T hT => (mem_filter.1 hT).2
      _ ≤ ∑ T ∈ P, |s T| := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ _ := by rw [habs]; linarith
  have e1 : pr R b (fun T => δ ≤ |∑ i ∈ T, y i|) = #(P.filter fun T => δ ≤ |s T|) / C := by
    unfold pr; congr!
  have e2 : pr R b (fun T => 0 ≤ ∑ i ∈ T, y i) = #Pp / C := by unfold pr; congr!
  have e3 : Real.sqrt (#Pp * C) = C * Real.sqrt (#Pp / C) := by
    rw [show (#Pp : ℝ) * C = C ^ 2 * (#Pp / C) by field_simp, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  rw [e1, e2, div_le_div_iff₀ hC hδ]
  rw [e3] at hmarkov
  linarith

/-- For samples of a fixed fraction below one half, the probability of a sum at least the mean does not
tend to zero. -/
theorem some_sample (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ} {p : ℝ}
    (hp : 1 / 8 < p) (hp1 : p < 1 / 2) (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) :
    ¬Tendsto (fun j => pr (R j) (b j) fun T => b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i) l
      (𝓝 0) := by
  intro hcon
  obtain ⟨hup, hlow⟩ := tendsto_div_of_le hb hN
  have hle : ∀ᶠ j in (l : Filter ℕ), 2 * b j ≤ #(R j) := by
    filter_upwards [hup (1 / 2) hp1] with j hj
    have : (2 : ℝ) * b j ≤ #(R j) := by linarith
    exact_mod_cast this
  have hRne : ∀ᶠ j in (l : Filter ℕ), (R j).Nonempty := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    exact card_pos.1 (by exact_mod_cast hj)
  have hex : ∀ j, ∃ y : ℕ → ℝ, ((R j).Nonempty ∧ b j ≤ #(R j) ∧ pr (R j) (b j) (fun T =>
      b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i) < 1) → ∑ i ∈ R j, y i = 0 ∧
        ∑ i ∈ R j, y i ^ 2 = 1 ∧ pr (R j) (b j) (fun T => b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i) =
        pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, y i) := by
    intro j
    by_cases h : (R j).Nonempty ∧ b j ≤ #(R j) ∧ pr (R j) (b j) (fun T =>
      b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i) < 1
    · rcases exists_centred (R j) (x j) (b j) h.1 h.2.1 with h1 | ⟨y, h1, h2, h3⟩
      · exact absurd h1 h.2.2.ne
      · exact ⟨y, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose y hy using hex
  have hy' : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, y j i = 0 ∧ ∑ i ∈ R j, y j i ^ 2 = 1 ∧
      pr (R j) (b j) (fun T => b j / #(R j) * ∑ i ∈ R j, x j i ≤ ∑ i ∈ T, x j i) =
        pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, y j i) := by
    filter_upwards [hle, hRne, hcon.eventually_lt_const one_pos] with j h1 h2 h3
    exact hy j ⟨h2, by omega, h3⟩
  have hcon' : Tendsto (fun j => pr (R j) (b j) fun T => 0 ≤ ∑ i ∈ T, y j i) l (𝓝 0) :=
    hcon.congr' (hy'.mono fun j h => h.2.2)
  rcases dichotomy l (R := R) (x := y) (a := b) (hy'.mono fun j h => h.1) (hy'.mono fun j h => h.2.1) hN (by
    filter_upwards [hle, hlow (1 / 8) hp] with j h1 h3
    have : (#(R j) : ℝ) ≤ 8 * b j := by linarith
    exact ⟨h1, by exact_mod_cast this⟩) with ⟨m, hm, e, c, hhead⟩ | ⟨w, hw, hwin⟩
  · have hp0 : 0 < p := by linarith
    have hq0 : 0 < 1 - p := by linarith
    obtain ⟨g, -, hg0, hg1, hlim⟩ := hhead.limits (hy'.mono fun j h => h.1) hN hp0 (by linarith) hb
    have h1 := tendsto_nhds_unique hlim hcon'
    let D := univ.filter fun i => 0 < c i
    have h2 : g D = 1 := by
      refine hg1 D ?_
      have h3 := sum_filter_add_sum_filter_not univ (fun i => 0 < c i) c
      have h4 : 0 ≤ ∑ i ∈ D, c i := sum_nonneg fun i hi => (mem_filter.1 hi).2.le
      have h5 : ∑ i ∈ univ.filter (fun i => ¬0 < c i), c i ≤ 0 :=
        sum_nonpos fun i hi => not_lt.1 (mem_filter.1 hi).2
      rcases h4.eq_or_lt with h6 | h6
      · have h7 : ∑ i ∈ univ.filter (fun i => ¬0 < c i), c i < 0 := by
          refine h5.lt_of_ne fun h8 => ?_
          have hD : ¬0 < c ⟨0, hm⟩ := fun h9 => by
            have := single_le_sum (s := D) (f := c) (fun i hi => (mem_filter.1 hi).2.le)
              (mem_filter.2 ⟨mem_univ _, h9⟩)
            linarith
          have := (sum_eq_zero_iff_of_nonpos fun i hi => not_lt.1 (mem_filter.1 hi).2).1 h8 ⟨0, hm⟩
            (mem_filter.2 ⟨mem_univ _, hD⟩)
          exact hhead.ne _ this
        have : p * ∑ i, c i < 0 := mul_neg_of_pos_of_neg hp0 (by linarith)
        linarith
      · have h7 : ∑ i, c i ≤ ∑ i ∈ D, c i := by linarith
        nlinarith
    have h3 := single_le_sum (f := fun D : Finset (Fin m) => p ^ #D * (1 - p) ^ (m - #D) * g D)
      (fun D _ => mul_nonneg (by positivity) (hg0 D)) (mem_univ D)
    rw [h1] at h3
    simp only [h2, mul_one] at h3
    have : 0 < p ^ #D * (1 - p) ^ (m - #D) := by positivity
    linarith
  · have h1 : Tendsto (fun j => 2 * (2 * Real.sqrt (pr (R j) (b j) fun T => 0 ≤ ∑ i ∈ T, y j i) / (w / 2))) l
        (𝓝 (2 * (2 * Real.sqrt 0 / (w / 2)))) :=
      (((Real.continuous_sqrt.tendsto 0).comp hcon').const_mul 2 |>.div_const _).const_mul 2
    rw [Real.sqrt_zero, mul_zero, zero_div, mul_zero] at h1
    have hev : ∀ᶠ j in (l : Filter ℕ), False := by
      filter_upwards [hy', hwin, hle, h1.eventually_lt_const (show (0 : ℝ) < 9 / 10 by norm_num)]
        with j ⟨h2, h3, _⟩ h4 h5 h6
      classical
      have := nonempty_pairing (X := R j) (a := b j) (by rwa [Fintype.card_coe])
      have h7 := small_of_rare h2 h3 (b := b j) (by omega) (show 0 < w / 2 by positivity)
      have h8 := avg_half (R := R j) (a := b j) h5 true (y j) fun t => w / 2 ≤ |t|
      have h9 := avg_half (R := R j) (a := b j) h5 false (y j) fun t => w / 2 ≤ |t|
      have h10 : (1 : ℝ) ≤ avg (fun e : Fin (b j) × Bool ↪ R j =>
          if |halfDiff (fun i : R j => y j i) e| ≤ w then (1 : ℝ) else 0) +
          (avg (fun e : Fin (b j) × Bool ↪ R j =>
            if w / 2 ≤ |∑ p ∈ (halfSet (b j) true).map e, y j p| then (1 : ℝ) else 0) +
          avg fun e : Fin (b j) × Bool ↪ R j =>
            if w / 2 ≤ |∑ p ∈ (halfSet (b j) false).map e, y j p| then (1 : ℝ) else 0) := by
        rw [← avg_add, ← avg_add]
        refine (le_of_eq (avg_const 1).symm).trans (avg_mono fun e => ?_)
        have hd := halfDiff_eq (fun i : R j => y j i) e
        have p1 : (0 : ℝ) ≤ if |halfDiff (fun i : R j => y j i) e| ≤ w then (1 : ℝ) else 0 := by positivity
        have p2 : (0 : ℝ) ≤ if w / 2 ≤ |∑ p ∈ (halfSet (b j) true).map e, y j p| then (1 : ℝ) else 0 := by
          positivity
        have p3 : (0 : ℝ) ≤ if w / 2 ≤ |∑ p ∈ (halfSet (b j) false).map e, y j p| then (1 : ℝ) else 0 := by
          positivity
        by_cases q1 : w / 2 ≤ |∑ p ∈ (halfSet (b j) true).map e, y j p|
        · rw [ite_eq_left q1]; linarith
        by_cases q2 : w / 2 ≤ |∑ p ∈ (halfSet (b j) false).map e, y j p|
        · rw [ite_eq_left q2]; linarith
        have q3 : |halfDiff (fun i : R j => y j i) e| ≤ w := by
          rw [hd]
          refine (abs_sub _ _).trans ?_
          linarith [not_le.1 q1, not_le.1 q2]
        rw [ite_eq_left q3]; linarith
      linarith
    exact hev.exists.elim fun _ h => h

end NonnegativeSums
