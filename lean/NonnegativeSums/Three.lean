import NonnegativeSums.Cases

/-!
# Three blocks
-/

namespace NonnegativeSums

open Finset Filter Topology Function

/-- The number of colourings with a given set of colour zero. -/
lemma card_colourings {m : ℕ} (D : Finset (Fin m)) :
    #{s : Fin m → Fin 3 | (univ.filter fun i => s i = 0) = D} = 2 ^ (m - #D) := by
  have h1 : (univ.filter fun s : Fin m → Fin 3 => (univ.filter fun i => s i = 0) = D) =
      Fintype.piFinset fun i => if i ∈ D then {0} else {1, 2} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun i => ?_
    have h2 : ∀ c : Fin 3, c ∈ ({1, 2} : Finset (Fin 3)) ↔ c ≠ 0 := by decide
    by_cases hi : i ∈ D
    · simp [hi]
    · simp only [hi, ite_false, iff_false, h2]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i, #(if i ∈ D then ({0} : Finset (Fin 3)) else {1, 2}) = if i ∈ D then 1 else 2 := by
    intro i; split_ifs <;> rfl
  simp_rw [h2]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]

lemma colourSums_zero {m : ℕ} (a : Fin m → ℝ) (s : Fin m → Fin 3) :
    colourSums a s 0 = ∑ i ∈ univ.filter (fun i => s i = 0), a i := by
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by simp [pt, eq_comm]

/-- The model with probability one third, in terms of colourings, with one more pattern. -/
lemma wins_add_le {m : ℕ} (a : Fin m → ℝ) {g : Finset (Fin m) → ℝ} (hg0 : ∀ D, 0 ≤ g D)
    (hg1 : ∀ D, 1 / 3 * ∑ i, a i < ∑ i ∈ D, a i → g D = 1) {D₀ : Finset (Fin m)}
    (hD₀ : ¬1 / 3 * ∑ i, a i < ∑ i ∈ D₀, a i) :
    (wins a : ℝ) / 3 ^ m + (1 / 3) ^ #D₀ * (1 - 1 / 3) ^ (m - #D₀) * g D₀ ≤
      ∑ D : Finset (Fin m), (1 / 3) ^ #D * (1 - 1 / 3) ^ (m - #D) * g D := by
  set P := univ.filter fun D : Finset (Fin m) => 1 / 3 * ∑ i, a i < ∑ i ∈ D, a i
  have h1 : wins a = ∑ D ∈ P, 2 ^ (m - #D) := by
    unfold wins
    rw [card_eq_sum_card_fiberwise (f := fun s : Fin m → Fin 3 => univ.filter fun i => s i = 0) (t := P)]
    · refine sum_congr rfl fun D hD => ?_
      rw [← card_colourings D]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hs
      rw [colourSums_zero, hs]
      have := (mem_filter.1 hD).2
      linarith
    · intro s hs
      have := (mem_filter.1 (mem_coe.1 hs)).2
      rw [colourSums_zero] at this
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by linarith⟩)
  have h2 : (wins a : ℝ) / 3 ^ m = ∑ D ∈ P, (1 / 3) ^ #D * (1 - 1 / 3) ^ (m - #D) * g D := by
    rw [h1]; push_cast; rw [sum_div]
    refine sum_congr rfl fun D hD => ?_
    rw [hg1 D (mem_filter.1 hD).2, mul_one]
    have h3 : #D ≤ m := (card_le_univ D).trans (by simp)
    have h4 : (3 : ℝ) ^ m = 3 ^ #D * 3 ^ (m - #D) := by rw [← pow_add, Nat.add_sub_cancel' h3]
    rw [h4, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, div_pow, div_pow, one_pow]
    field_simp
  have h3 : D₀ ∉ P := fun h => hD₀ (mem_filter.1 h).2
  rw [h2, add_comm, ← sum_insert (f := fun D : Finset (Fin m) => (1 / 3 : ℝ) ^ #D * (1 - 1 / 3) ^ (m - #D) * g D) h3]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun D _ _ => ?_
  have := hg0 D
  have : (0 : ℝ) ≤ 1 - 1 / 3 := by norm_num
  positivity

lemma sum_finset_two' (F : Finset (Fin 2) → ℝ) : ∑ D, F D = F ∅ + F {0} + F {1} + F univ := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

lemma sum_finset_three (F : Finset (Fin 3) → ℝ) :
    ∑ D, F D = F ∅ + (F {0} + F {1} + F {2}) + (F {0, 1} + F {0, 2} + F {1, 2}) + F univ := by
  rw [show (univ : Finset (Finset (Fin 3))) = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

variable {l : Ultrafilter ℕ} {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {m : ℕ} {e : ℕ → Fin m → ℕ}
  {a : Fin m → ℝ}

/-- When a loss with pattern `D` leaves a population whose half samples have nonnegative mean with pattern
`A`, the limits satisfy `g A ≥ (1 - g D) / 4`. -/
lemma Head.half_force (h : Head l R x e a) (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ}
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 3))) {D A : Finset (Fin m)} {g g' : ℝ}
    (hg : Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 g))
    (hg' : Tendsto (fun j => pr (rest R e j) (b j - #A) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ A, x j (e j i)) l (𝓝 g'))
    (hmean : ∀ᶠ j in (l : Filter ℕ), ∀ S ⊆ rest R e j, #S = b j - #D →
      ¬0 ≤ ∑ i ∈ S, x j i + ∑ i ∈ D, x j (e j i) →
      0 ≤ ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i + ∑ i ∈ A, x j (e j i)) :
    1 / 4 * (1 - g) ≤ g' := by
  classical
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hsz := eventually_sizes (m := m) hN hp hp1 hb
  have hcardS : ∀ᶠ j in (l : Filter ℕ), ∀ S ⊆ rest R e j, #S = b j - #D →
      #(rest R e j \ S) = (#(R j) - m) - (b j - #D) := by
    filter_upwards [h.card_rest] with j h1 S hS hSc
    rw [card_sdiff_of_subset hS, h1, hSc]
  -- the sampling fraction outside a losing set tends to one half
  have h23 : ∀ᶠ j in (l : Filter ℕ), (b j - #D) + (b j - #A) ≤ #(R j) - m := by
    obtain ⟨hup, -⟩ := tendsto_div_of_le hb hN
    filter_upwards [hup (5 / 12) (by norm_num), hN.eventually_ge_atTop (6 * m : ℝ)] with j h1 h2
    have h3 : (2 * b j + m : ℝ) ≤ #(R j) := by linarith
    have h4 : 2 * b j + m ≤ #(R j) := by exact_mod_cast h3
    omega
  have hr : Tendsto (fun j => ((b j - #A : ℕ) : ℝ) / ((#(R j) - m) - (b j - #D) : ℕ)) l (𝓝 (1 / 2)) := by
    have h1 := tendsto_ratio hN hb hp m #A
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ratio hN hb hp m #D)
    have h3 := h1.div h2 (by norm_num)
    rw [show (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 by norm_num] at h3
    refine h3.congr' ?_
    filter_upwards [h23, hN.eventually_gt_atTop (m : ℝ)] with j h3 h4
    have h5 : m < #(R j) := by exact_mod_cast h4
    have h6 : (0 : ℝ) < (#(R j) - m : ℕ) := by exact_mod_cast (by omega : 0 < #(R j) - m)
    have h7 : (((#(R j) - m) - (b j - #D) : ℕ) : ℝ) = (#(R j) - m : ℕ) - (b j - #D : ℕ) := by
      rw [Nat.cast_sub (by omega)]
    change ((b j - #A : ℕ) : ℝ) / (#(R j) - m : ℕ) / (1 - ((b j - #D : ℕ) : ℝ) / (#(R j) - m : ℕ)) = _
    rw [h7, one_sub_div h6.ne', div_div_div_cancel_right₀ h6.ne']
  have hNS : Tendsto (fun j => (((#(R j) - m) - (b j - #D) : ℕ) : ℝ)) l atTop := by
    obtain ⟨hup, -⟩ := tendsto_div_of_le hb hN
    refine tendsto_atTop_mono' (l : Filter ℕ) ?_ (hN.const_mul_atTop (show (0 : ℝ) < 1 / 3 by norm_num))
    filter_upwards [hup (5 / 12) (by norm_num), hN.eventually_ge_atTop (6 * m : ℝ), hsz] with j h1 h2 h3
    have h4 : (#(R j) : ℝ) ≤ (((#(R j) - m) - (b j - #D) : ℕ) : ℝ) + m + b j := by
      have : #(R j) ≤ ((#(R j) - m) - (b j - #D)) + m + b j := by omega
      exact_mod_cast this
    linarith
  -- uniformly over the losing sets
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (l : Filter ℕ), ∀ S ⊆ rest R e j, #S = b j - #D →
      1 / 4 - ε ≤ pr (rest R e j \ S) (b j - #A) fun T =>
        ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i ≤ ∑ i ∈ T, x j i := by
    intro ε hε
    by_contra hcon
    have hcon := Ultrafilter.eventually_not.2 hcon
    have hex : ∀ j, ∃ S : Finset ℕ, (¬∀ S ⊆ rest R e j, #S = b j - #D →
        1 / 4 - ε ≤ pr (rest R e j \ S) (b j - #A) fun T =>
          ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i ≤ ∑ i ∈ T, x j i) →
        S ⊆ rest R e j ∧ #S = b j - #D ∧ ¬1 / 4 - ε ≤ pr (rest R e j \ S) (b j - #A) fun T =>
          ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i ≤ ∑ i ∈ T, x j i := by
      intro j
      by_cases hc : ∀ S ⊆ rest R e j, #S = b j - #D →
        1 / 4 - ε ≤ pr (rest R e j \ S) (b j - #A) fun T =>
          ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i ≤ ∑ i ∈ T, x j i
      · exact ⟨∅, fun h => absurd hc h⟩
      · push Not at hc
        obtain ⟨S, h1, h2, h3⟩ := hc
        exact ⟨S, fun _ => ⟨h1, h2, not_le.2 h3⟩⟩
    choose S hS using hex
    have hS' := hcon.mono fun j h => hS j h
    have h1 : ∀ᶠ j in (l : Filter ℕ), #(rest R e j \ S j) = (#(R j) - m) - (b j - #D) := by
      filter_upwards [hS', hcardS] with j h2 h3
      exact h3 _ h2.1 h2.2.1
    have h2 := half_sample l (R := fun j => rest R e j \ S j) (x := x) (b := fun j => b j - #A)
      (hNS.congr' (h1.mono fun j h => by simp only [h])) (hr.congr' (h1.mono fun j h => by simp only [h])) hε
    obtain ⟨j, h3, h4⟩ := (h2.and hS').exists
    exact h4.2.2 h3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : Tendsto (fun j => (1 / 4 - ε) * (1 - pr (rest R e j) (b j - #D) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i))) l (𝓝 ((1 / 4 - ε) * (1 - g))) :=
    (tendsto_const_nhds.sub hg).const_mul _
  have h2 : (1 / 4 - ε) * (1 - g) ≤ g' := by
    refine le_of_tendsto_of_tendsto h1 hg' ?_
    filter_upwards [hunif ε hε, hmean, h23, h.card_rest, hsz] with j h3 h4 h5 h6 h7
    rw [← pr_not (by rw [h6]; omega)]
    refine transfer (by rw [h6]; exact h5) fun S hS hSc hlose => ?_
    refine (h3 S hS hSc).trans (pr_mono fun T _ _ hT => ?_)
    linarith [h4 S hS hSc hlose]
  have h3 : 0 ≤ g := ge_of_tendsto' hg fun j => pr_nonneg _ _ _
  nlinarith

/-- With samples of a third and few nonnegative sums, there are three exceptional numbers with a common
limit. -/
theorem three_weights (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 3)))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀)) (hc₀ : c₀ ≤ 8 / 27)
    (hcount : ∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤ c j) :
    ∃ (e : ℕ → Fin 3 → ℕ) (t : ℝ), Head l R x e (fun _ => t) ∧
      (0 < t → c₀ < 8 / 27 ∨ ¬∀ᶠ j in (l : Filter ℕ), 3 * b j < #(R j)) ∧ (t < 0 → 8 / 27 ≤ c₀) := by
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨hup, hlow⟩ := tendsto_div_of_le hb hN
  obtain ⟨m, hm, e, a, hhead⟩ := exists_head_of_rare l h0 h1 hN (by
    filter_upwards [hup (1 / 2) (by norm_num), hlow (1 / 8) (by norm_num)] with j h2 h3
    have h4 : (2 : ℝ) * b j ≤ #(R j) := by linarith
    have h5 : (#(R j) : ℝ) ≤ 8 * b j := by linarith
    exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩) (by
    intro w hw
    have hsmall : Tendsto (fun j => |(b j : ℝ) - (#(R j) - 2 * b j : ℕ)| / #(R j) / w ^ 2) l (𝓝 0) := by
      have h2 : Tendsto (fun j => |3 * ((b j : ℝ) / #(R j)) - 1| / w ^ 2) l
          (𝓝 (|3 * (1 / 3) - 1| / w ^ 2)) :=
        ((hb.const_mul 3).sub_const 1).abs.div_const _
      have e0 : |(3 : ℝ) * (1 / 3) - 1| / w ^ 2 = 0 := by norm_num
      rw [e0] at h2
      refine h2.congr' ?_
      filter_upwards [hup (1 / 2) (by norm_num), hN.eventually_gt_atTop 0] with j h3 h4
      have h5 : 2 * b j ≤ #(R j) := by
        have : (2 : ℝ) * b j ≤ #(R j) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub h5]
      push_cast
      rw [← abs_of_pos h4, ← abs_div, abs_of_pos h4]
      congr 2
      have := h4.ne'
      field_simp
      ring
    filter_upwards [hcount, hc.eventually_lt_const (show c₀ < 2965 / 10000 by linarith),
      hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 10000 by norm_num), h0, h1, hup (1 / 2) (by norm_num)]
      with j h2 h3 h4 h5 h6 h7
    have h8 : b j ≤ #(R j) := by
      have : (b j : ℝ) ≤ #(R j) := by linarith [Nat.cast_nonneg (α := ℝ) (b j)]
      exact_mod_cast this
    have h9 := nearby h5 h6 h8 (Nat.sub_le #(R j) (2 * b j)) hw
    linarith)
  obtain ⟨g, hg, hg0, hg1, hlim⟩ := hhead.limits h0 hN hp hp1 hb
  have hL := le_of_tendsto_of_tendsto hlim hc hcount
  have hnot : ∀ D : Finset (Fin m), ∑ i, a i = 0 → D = ∅ ∨ D = univ →
      ¬1 / 3 * ∑ i, a i < ∑ i ∈ D, a i := by
    rintro D hs (rfl | rfl)
    · rw [hs]; simp
    · rw [hs]; simp
  have hcl : 27 * wins a ≤ 8 * 3 ^ m := by
    have h2 : (wins a : ℝ) / 3 ^ m ≤ 8 / 27 := by
      by_cases hall : 1 / 3 * ∑ i, a i < ∑ i ∈ ∅, a i
      · have hun : ¬1 / 3 * ∑ i, a i < ∑ i, a i := by rw [sum_empty] at hall; linarith
        have := wins_add_le a hg0 hg1 (D₀ := univ) hun
        have h3 := hg0 univ
        have : 0 ≤ (1 / 3 : ℝ) ^ #(univ : Finset (Fin m)) * (1 - 1 / 3) ^ (m - #(univ : Finset (Fin m))) * g univ := by
          have : (0 : ℝ) ≤ 1 - 1 / 3 := by norm_num
          positivity
        linarith
      · have := wins_add_le a hg0 hg1 (D₀ := ∅) hall
        have h3 := hg0 ∅
        have : 0 ≤ (1 / 3 : ℝ) ^ #(∅ : Finset (Fin m)) * (1 - 1 / 3) ^ (m - #(∅ : Finset (Fin m))) * g ∅ := by
          have : (0 : ℝ) ≤ 1 - 1 / 3 := by norm_num
          positivity
        linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h2
    have : (27 * wins a : ℝ) ≤ 8 * 3 ^ m := by linarith
    exact_mod_cast this
  rcases classification hm hhead.ne hcl with ⟨rfl, hs⟩ | ⟨rfl, heq⟩ | ⟨hs, hge⟩
  · -- an opposite pair
    exfalso
    rw [Fin.sum_univ_two] at hs
    have hforce : 1 / 4 * (1 - g univ) ≤ g ∅ := by
      refine hhead.half_force hN hb (hg univ) (hg ∅) ?_
      filter_upwards [hhead.sum_rest h0] with j h2 S hS _ hlose
      rw [sum_empty, add_zero, sum_sdiff_eq_sub hS, h2]
      exact mul_nonneg (by positivity) (by linarith [not_le.1 hlose])
    have hvle : g univ ≤ 1 := le_of_tendsto' (hg univ) fun j => pr_le_one _ _ _
    rw [sum_finset_two'] at hL
    have h2 : g {0} = 1 ∨ g {1} = 1 := by
      rcases lt_or_gt_of_ne (hhead.ne 0) with h3 | h3
      · right; exact hg1 _ (by rw [Fin.sum_univ_two, sum_singleton]; linarith)
      · left; exact hg1 _ (by rw [Fin.sum_univ_two, sum_singleton]; linarith)
    have h3 := hg0 {0}
    have h4 := hg0 {1}
    have h5 := hg0 univ
    norm_num at hL
    rcases h2 with h2 | h2 <;> linarith
  · -- three equal numbers
    have ha : a = fun _ => a 0 := funext fun i => heq i 0
    rw [ha] at hhead hg1
    refine ⟨e, a 0, hhead, fun hpos => ?_, fun hneg => ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨hc1, h3b⟩ := hcon
      have hD2 : ∀ D : Finset (Fin 3), 2 ≤ #D → g D = 1 := by
        intro D hD
        refine hg1 D ?_
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        have : (2 : ℝ) ≤ #D := by exact_mod_cast hD
        push_cast; nlinarith
      -- of two singletons one pays for the other
      have hpair : ∀ i i' k : Fin 3, i ≠ i' → i ≠ k → i' ≠ k →
          (∀ᶠ j in (l : Filter ℕ), x j (e j k) ≤ x j (e j i')) → 1 / 4 * (1 - g {i}) ≤ g {i'} := by
        intro i i' k hii hik hik' hord
        have hsum3 : ∀ u : Fin 3 → ℝ, ∑ i, u i = u i + u i' + u k := by
          intro u
          have hall : ∀ i i' k : Fin 3, i ≠ i' → i ≠ k → i' ≠ k → (univ : Finset (Fin 3)) = {i, i', k} := by
            decide
          have := hall i i' k hii hik hik'
          rw [this, sum_insert (by simp [hii, hik]), sum_pair hik']; ring
        refine hhead.half_force hN hb (hg {i}) (hg {i'}) ?_
        filter_upwards [hhead.sum_rest h0, hhead.card_rest, hord, h3b,
          (hhead.lim i').eventually_const_lt hpos, (hhead.lim k).eventually_const_lt hpos,
          eventually_sizes (m := 3) hN hp hp1 hb] with j h2 h3 h4 h5 h6 h7 h8 S hS hSc hlose
        have hc' : #(rest R e j \ S) = (#(R j) - 3) - (b j - 1) := by
          rw [card_sdiff_of_subset hS, h3, hSc, card_singleton]
        rw [sum_singleton] at hlose ⊢
        rw [sum_sdiff_eq_sub hS, h2, hc', card_singleton, hsum3 fun i => x j (e j i)]
        have h9 : -(x j (e j i') + x j (e j k)) ≤ -(x j (e j i) + x j (e j i') + x j (e j k)) -
            ∑ i ∈ S, x j i := by linarith [not_le.1 hlose]
        have h10 : ((b j - 1 : ℕ) : ℝ) / ((#(R j) - 3) - (b j - 1) : ℕ) ≤ 1 / 2 := by
          have h12 : 0 < (#(R j) - 3) - (b j - 1) := by omega
          have h13 : (0 : ℝ) < ((#(R j) - 3) - (b j - 1) : ℕ) := by exact_mod_cast h12
          rw [div_le_div_iff₀ h13 (by norm_num)]
          have : 2 * (b j - 1) ≤ (#(R j) - 3) - (b j - 1) := by omega
          have : (2 : ℝ) * (b j - 1 : ℕ) ≤ ((#(R j) - 3) - (b j - 1) : ℕ) := by exact_mod_cast this
          linarith
        have h11 : (0 : ℝ) ≤ ((b j - 1 : ℕ) : ℝ) / ((#(R j) - 3) - (b j - 1) : ℕ) := by positivity
        have h14 := mul_le_mul_of_nonneg_left h9 h11
        nlinarith
      -- order the three numbers
      have hord : ∀ i i' : Fin 3, (∀ᶠ j in (l : Filter ℕ), x j (e j i) ≤ x j (e j i')) ∨
          ∀ᶠ j in (l : Filter ℕ), x j (e j i') ≤ x j (e j i) := by
        intro i i'
        rcases Ultrafilter.em l fun j => x j (e j i) ≤ x j (e j i') with h | h
        · exact Or.inl h
        · exact Or.inr (h.mono fun j h => (not_le.1 h).le)
      have hsingles : 2 / 5 ≤ g {0} + g {1} + g {2} := by
        have p0 := hg0 {0}
        have p1 := hg0 {1}
        have p2 := hg0 {2}
        -- the two numbers above the smallest one
        have key : ∀ i i' k : Fin 3, i ≠ i' → i ≠ k → i' ≠ k →
            (∀ᶠ j in (l : Filter ℕ), x j (e j k) ≤ x j (e j i)) →
            (∀ᶠ j in (l : Filter ℕ), x j (e j k) ≤ x j (e j i')) → 2 / 5 ≤ g {i} + g {i'} := by
          intro i i' k h2 h3 h4 h5 h6
          have h7 := hpair i i' k h2 h3 h4 h6
          have h8 := hpair i' i k h2.symm h4 h3 h5
          linarith
        rcases hord 0 1 with h2 | h2
        · rcases hord 0 2 with h3 | h3
          · have := key 1 2 0 (by decide) (by decide) (by decide) h2 h3; linarith
          · have := key 0 1 2 (by decide) (by decide) (by decide) h3
              (h3.and h2 |>.mono fun j h => h.1.trans h.2); linarith
        · rcases hord 1 2 with h3 | h3
          · have := key 0 2 1 (by decide) (by decide) (by decide) h2 h3; linarith
          · have := key 0 1 2 (by decide) (by decide) (by decide)
              (h3.and h2 |>.mono fun j h => h.1.trans h.2) h3; linarith
      rw [sum_finset_three, hD2 {0, 1} (by decide), hD2 {0, 2} (by decide), hD2 {1, 2} (by decide),
        hD2 univ (by decide)] at hL
      have p := hg0 ∅
      have c1 : #({0} : Finset (Fin 3)) = 1 := rfl
      have c2 : #({1} : Finset (Fin 3)) = 1 := rfl
      have c3 : #({2} : Finset (Fin 3)) = 1 := rfl
      have c4 : #({0, 1} : Finset (Fin 3)) = 2 := rfl
      have c5 : #({0, 2} : Finset (Fin 3)) = 2 := rfl
      have c6 : #({1, 2} : Finset (Fin 3)) = 2 := rfl
      have c7 : #(univ : Finset (Fin 3)) = 3 := rfl
      rw [c1, c2, c3, c4, c5, c6, c7, card_empty] at hL
      norm_num at hL
      linarith
    · have h2 : g ∅ = 1 := by
        refine hg1 ∅ ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_empty]
        push_cast; linarith
      have h3 := single_le_sum (f := fun D : Finset (Fin 3) => (1 / 3 : ℝ) ^ #D * (1 - 1 / 3) ^ (3 - #D) * g D)
        (fun D _ => mul_nonneg (by have : (0 : ℝ) ≤ 1 - 1 / 3 := by norm_num
                                   positivity) (hg0 D)) (mem_univ ∅)
      have h4 := h3.trans hL
      simp only [h2, card_empty] at h4
      norm_num at h4
      linarith
  · -- total zero
    exfalso
    obtain ⟨D, hD, hmean⟩ := hhead.mean_sign h0 hN hp hp1 hb
    have h2 := hhead.tie_some hN (by norm_num) (by norm_num) hb (hg0 D) (hg D) hmean
    have h3 := wins_add_le a hg0 hg1 (hnot D hs hD)
    have h4 : 8 / 27 ≤ (wins a : ℝ) / 3 ^ m := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (8 * 3 ^ m : ℝ) ≤ 27 * wins a := by exact_mod_cast hge
      linarith
    have h5 : 0 < (1 / 3 : ℝ) ^ #D * (1 - 1 / 3) ^ (m - #D) * g D := by
      have : (0 : ℝ) < 1 - 1 / 3 := by norm_num
      positivity
    linarith

lemma pattern_card {m : ℕ} {e : Fin m → ℕ} (he : Injective e) (S : Finset ℕ) :
    #(S ∩ part e univ) = #(univ.filter fun i => e i ∈ S) := by
  rw [← card_part he]
  congr 1
  ext q
  simp only [part, mem_inter, mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩

theorem three_blocks_above (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 3)))
    (hlt : ∀ᶠ j in (l : Filter ℕ), 3 * b j < #(R j))
    (hcount : ∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤
      weight #(R j) (b j) 3 0) :
    ∀ᶠ j in (l : Filter ℕ), ∃ T ⊆ R j, #T = 3 ∧ ∀ S ⊆ R j, #S = b j →
      (0 ≤ ∑ i ∈ S, x j i ↔ #(S ∩ T) = 0) := by
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hwt := tendsto_weight hN hb hp hp1 3 0 (by norm_num)
  obtain ⟨e, t, hhead, hpos, -⟩ := three_weights l h0 h1 hN hb hwt (by norm_num) hcount
  have ht : t < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hhead.ne 0)
    rcases hpos h with h2 | h2
    · norm_num at h2
    · exact h2 hlt
  have hfam := hhead.exact_family h0 hN hp hp1 hb {∅} {{0}, {1}, {2}} (by decide) (by
      intro D hD A hA
      rw [mem_singleton] at hD
      have hA1 : #A = 1 := by revert hA; revert A; decide
      filter_upwards [hlt, eventually_sizes (m := 3) hN hp hp1 hb] with j h2 h3
      rw [hD, hA1, card_empty]; omega) (by
      intro D hD A hA
      rw [mem_singleton] at hD
      subst hD
      have hA1 : #A = 1 := by revert hA; revert A; decide
      rw [sum_const, sum_const, hA1, compl_empty, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      norm_num; linarith) (by
      rw [sum_singleton, sum_insert (by decide), sum_pair (by decide)]; norm_num) (by
      filter_upwards [hcount] with j h2
      rwa [sum_singleton, card_empty])
  filter_upwards [hfam, hhead.mem, hhead.inj] with j h2 h3 h4
  refine ⟨part (e j) univ, fun i hi => ?_, by rw [card_part h4]; simp, fun S hS hSc => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact h3 i
  rw [h2 S hS hSc, mem_singleton, pattern_card h4, card_eq_zero]

theorem three_blocks_below (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 3)))
    (hcount : ∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤
      3 * weight #(R j) (b j) 3 2 + weight #(R j) (b j) 3 3) :
    ∀ᶠ j in (l : Filter ℕ), ∃ T ⊆ R j, #T = 3 ∧ ∀ S ⊆ R j, #S = b j →
      (0 ≤ ∑ i ∈ S, x j i ↔ 2 ≤ #(S ∩ T)) := by
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hwt := ((tendsto_weight hN hb hp hp1 3 2 (by norm_num)).const_mul 3).add
    (tendsto_weight hN hb hp hp1 3 3 le_rfl)
  obtain ⟨e, t, hhead, -, hneg⟩ := three_weights l h0 h1 hN hb hwt (by norm_num) hcount
  have ht : 0 < t := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hhead.ne 0).symm
    have := hneg h
    norm_num at this
  have hWmem : ∀ D : Finset (Fin 3), D ∈ ({{0, 1}, {0, 2}, {1, 2}, univ} : Finset (Finset (Fin 3))) ↔
      2 ≤ #D := by decide
  have hfam := hhead.exact_family h0 hN hp hp1 hb {{0, 1}, {0, 2}, {1, 2}, univ} {{0}, {1}, {2}} (by decide) (by
      intro D hD A hA
      rw [hWmem] at hD
      have hA1 : #A = 1 := by revert hA; revert A; decide
      obtain ⟨hup, -⟩ := tendsto_div_of_le hb hN
      filter_upwards [hup (1 / 2) (by norm_num), eventually_sizes (m := 3) hN hp hp1 hb] with j h2 h3
      have h4 : (2 : ℝ) * b j ≤ #(R j) := by linarith
      have h5 : 2 * b j ≤ #(R j) := by exact_mod_cast h4
      omega) (by
      intro D hD A hA
      rw [hWmem] at hD
      have hA1 : #A = 1 := by revert hA; revert A; decide
      have hDc : (#Dᶜ : ℝ) ≤ 1 := by
        have : #Dᶜ ≤ 1 := by rw [card_compl, Fintype.card_fin]; omega
        exact_mod_cast this
      rw [sum_const, sum_const, hA1, nsmul_eq_mul, nsmul_eq_mul]
      norm_num; nlinarith) (by
      rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), sum_insert (by decide),
        sum_pair (by decide)]
      have c4 : #({0, 1} : Finset (Fin 3)) = 2 := rfl
      have c5 : #({0, 2} : Finset (Fin 3)) = 2 := rfl
      have c6 : #({1, 2} : Finset (Fin 3)) = 2 := rfl
      have c7 : #(univ : Finset (Fin 3)) = 3 := rfl
      rw [c4, c5, c6, c7]; norm_num) (by
      filter_upwards [hcount] with j h2
      rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
      have c4 : #({0, 1} : Finset (Fin 3)) = 2 := rfl
      have c5 : #({0, 2} : Finset (Fin 3)) = 2 := rfl
      have c6 : #({1, 2} : Finset (Fin 3)) = 2 := rfl
      have c7 : #(univ : Finset (Fin 3)) = 3 := rfl
      rw [c4, c5, c6, c7]; linarith)
  filter_upwards [hfam, hhead.mem, hhead.inj] with j h2 h3 h4
  refine ⟨part (e j) univ, fun i hi => ?_, by rw [card_part h4]; simp, fun S hS hSc => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact h3 i
  rw [h2 S hS hSc, hWmem, pattern_card h4]

end NonnegativeSums
