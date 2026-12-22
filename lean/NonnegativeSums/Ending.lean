import NonnegativeSums.Samples

/-!
# From limits to exact counts

A sample that loses although its pattern should win forces many wins among the disjoint samples with other
patterns. If those patterns weigh more, there are no losses at all.
-/

namespace NonnegativeSums

open Finset Filter Topology Function

variable {l : Ultrafilter ℕ} {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {m : ℕ} {e : ℕ → Fin m → ℕ}
  {a : Fin m → ℝ}

lemma eventually_sizes (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) :
    ∀ᶠ j in (l : Filter ℕ), m ≤ b j ∧ b j + m ≤ #(R j) := by
  have h0' : ∀ c : ℝ, Tendsto (fun j => c / (#(R j) : ℝ)) l (𝓝 0) := fun c => hN.const_div_atTop c
  have h2 : Tendsto (fun j => (b j : ℝ) / #(R j) + m / #(R j)) l (𝓝 (p + 0)) := hb.add (h0' m)
  rw [add_zero] at h2
  filter_upwards [(h0' m).eventually_lt hb hp, h2.eventually_lt_const hp1, hN.eventually_gt_atTop 0]
    with j h3 h4 h5
  have h6 := (div_lt_div_iff_of_pos_right h5).1 h3
  rw [← add_div, div_lt_one h5] at h4
  exact ⟨by exact_mod_cast h6.le, by exact_mod_cast h4.le⟩

/-- Losses with pattern `D` force wins with pattern `A`. -/
theorem Head.force (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) (D A : Finset (Fin m))
    (hsize : ∀ᶠ j in (l : Filter ℕ), (b j - #D) + (b j - #A) ≤ #(R j) - m)
    (hmargin : p / (1 - p) * ∑ i ∈ Dᶜ, a i < ∑ i ∈ A, a i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in (l : Filter ℕ),
      (1 - ε) * pr (rest R e j) (b j - #D) (fun S => ¬0 ≤ ∑ i ∈ S, x j i + ∑ i ∈ D, x j (e j i)) ≤
        pr (rest R e j) (b j - #A) fun T => 0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ A, x j (e j i) := by
  set δ := (∑ i ∈ A, a i - p / (1 - p) * ∑ i ∈ Dᶜ, a i) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hq : 0 < 1 - p := by linarith
  -- the sampling fraction outside the first sample
  have hr : Tendsto (fun j => ((b j - #A : ℕ) : ℝ) / ((#(R j) - m) - (b j - #D) : ℕ)) l (𝓝 (p / (1 - p))) := by
    have h1 := tendsto_ratio hN hb hp m #A
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ratio hN hb hp m #D)
    refine (h1.div h2 hq.ne').congr' ?_
    filter_upwards [hsize, hN.eventually_gt_atTop (m : ℝ)] with j h3 h4
    have h5 : m < #(R j) := by exact_mod_cast h4
    have h6 : (0 : ℝ) < (#(R j) - m : ℕ) := by exact_mod_cast (by omega : 0 < #(R j) - m)
    have h7 : (((#(R j) - m) - (b j - #D) : ℕ) : ℝ) = (#(R j) - m : ℕ) - (b j - #D : ℕ) := by
      rw [Nat.cast_sub (by omega)]
    change ((b j - #A : ℕ) : ℝ) / (#(R j) - m : ℕ) / (1 - ((b j - #D : ℕ) : ℝ) / (#(R j) - m : ℕ)) = _
    rw [h7, one_sub_div h6.ne', div_div_div_cancel_right₀ h6.ne']
  have hmean : Tendsto (fun j => ((b j - #A : ℕ) : ℝ) / ((#(R j) - m) - (b j - #D) : ℕ) *
      -∑ i ∈ Dᶜ, x j (e j i) + ∑ i ∈ A, x j (e j i)) l
      (𝓝 (p / (1 - p) * -∑ i ∈ Dᶜ, a i + ∑ i ∈ A, a i)) :=
    (hr.mul (h.tendsto_sum Dᶜ).neg).add (h.tendsto_sum A)
  have hlt : δ < p / (1 - p) * -∑ i ∈ Dᶜ, a i + ∑ i ∈ A, a i := by simp only [δ] at hδ ⊢; linarith
  have htail : Tendsto (fun j => (∑ i ∈ R j \ univ.image (e j), x j i ^ 2) / δ ^ 2) l (𝓝 0) := by
    simpa using h.tail.div_const (δ ^ 2)
  filter_upwards [hsize, h.card_rest, h.sum_rest h0, hmean.eventually_const_lt hlt,
    htail.eventually_lt_const hε, eventually_sizes (m := m) hN hp hp1 hb] with j h1 h2 h3 h4 h5 h6
  refine transfer (by rw [h2]; exact h1) fun S hS hSc hlose => ?_
  have hc : #(rest R e j \ S) = (#(R j) - m) - (b j - #D) := by rw [card_sdiff_of_subset hS, h2, hSc]
  by_cases hbA : b j - #A = 0
  · -- the empty sample
    refine le_trans (by linarith) (le_of_eq (pr_eq_one (by omega) fun T hT hTc => ?_).symm)
    rw [hbA] at h4 hTc
    rw [card_eq_zero.1 hTc]
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_add] at h4
    simp only [sum_empty, zero_add]; linarith
  have hne : (rest R e j \ S).Nonempty := card_pos.1 (by rw [hc]; omega)
  have h7 := chebyshev hne (x j) (b := b j - #A) (by rw [hc]; omega) hδ
  have h8 : ∑ i ∈ rest R e j \ S, x j i ^ 2 ≤ ∑ i ∈ R j \ univ.image (e j), x j i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  have h9 : pr (rest R e j \ S) (b j - #A) (fun T => δ ≤ |∑ i ∈ T, x j i -
      ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i|) ≤ ε :=
    (h7.trans (div_le_div_of_nonneg_right h8 (by positivity))).trans h5.le
  have h10 := pr_not (R := rest R e j \ S) (b := b j - #A) (by rw [hc]; omega) fun T => δ ≤ |∑ i ∈ T, x j i -
      ((b j - #A : ℕ) : ℝ) / #(rest R e j \ S) * ∑ i ∈ rest R e j \ S, x j i|
  refine le_trans (by rw [h10]; linarith) (pr_mono fun T _ _ hT => ?_)
  rw [not_le, abs_lt, hc] at hT
  have h11 : -∑ i ∈ Dᶜ, x j (e j i) ≤ ∑ i ∈ rest R e j \ S, x j i := by
    rw [sum_sdiff_eq_sub hS, h3]
    have := sum_add_sum_compl D fun i => x j (e j i)
    linarith [not_le.1 hlose]
  have h12 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ ((b j - #A : ℕ) : ℝ) /
    ((#(R j) - m) - (b j - #D) : ℕ) by positivity)
  linarith [hT.1]

lemma weight_pos {N b m d : ℕ} (hm : b + m ≤ N) : 0 < weight N b m d := by
  unfold weight
  have h1 : (0 : ℝ) < (N - m).choose (b - d) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < N.choose b := by exact_mod_cast Nat.choose_pos (by omega)
  positivity

/-- If the patterns in `W` should win, and the disjoint patterns in `B` weigh more and are forced to win by
every loss, then a population with no more nonnegative sets than the patterns in `W` account for has exactly
these nonnegative sets. -/
theorem Head.exact_family (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) (W B : Finset (Finset (Fin m)))
    (hWB : Disjoint W B)
    (hsize : ∀ D ∈ W, ∀ A ∈ B, ∀ᶠ j in (l : Filter ℕ), (b j - #D) + (b j - #A) ≤ #(R j) - m)
    (hmargin : ∀ D ∈ W, ∀ A ∈ B, p / (1 - p) * ∑ i ∈ Dᶜ, a i < ∑ i ∈ A, a i)
    (hheavy : ∑ D ∈ W, p ^ #D * (1 - p) ^ (m - #D) < ∑ A ∈ B, p ^ #A * (1 - p) ^ (m - #A))
    (hcount : ∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤
      ∑ D ∈ W, weight #(R j) (b j) m #D) :
    ∀ᶠ j in (l : Filter ℕ), ∀ S ⊆ R j, #S = b j →
      (0 ≤ ∑ i ∈ S, x j i ↔ (univ.filter fun i => e j i ∈ S) ∈ W) := by
  classical
  have hD : ∀ D : Finset (Fin m), #D ≤ m := fun D => (card_le_univ D).trans (by simp)
  set σW := ∑ D ∈ W, p ^ #D * (1 - p) ^ (m - #D)
  set σB := ∑ A ∈ B, p ^ #A * (1 - p) ^ (m - #A)
  have hσW : 0 ≤ σW := sum_nonneg fun D _ => by
    have : 0 < 1 - p := by linarith
    positivity
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ σW < (1 - ε) * σB := by
    refine ⟨(σB - σW) / (2 * σB), div_pos (by linarith) (by linarith), ?_⟩
    have : (1 - (σB - σW) / (2 * σB)) * σB = (σB + σW) / 2 := by
      have : σB ≠ 0 := by linarith
      field_simp; ring
    rw [this]; linarith
  have hforce : ∀ᶠ j in (l : Filter ℕ), ∀ D ∈ W, ∀ A ∈ B,
      (1 - ε) * pr (rest R e j) (b j - #D) (fun S => ¬0 ≤ ∑ i ∈ S, x j i + ∑ i ∈ D, x j (e j i)) ≤
        pr (rest R e j) (b j - #A) fun T => 0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ A, x j (e j i) := by
    refine (eventually_all_finset W).2 fun D hDW => (eventually_all_finset B).2 fun A hAB => ?_
    exact h.force h0 hN hp hp1 hb D A (hsize D hDW A hAB) (hmargin D hDW A hAB) hε
  have hlimW : Tendsto (fun j => ∑ D ∈ W, weight #(R j) (b j) m #D) l (𝓝 σW) :=
    tendsto_finsetSum _ fun D _ => tendsto_weight hN hb hp hp1 m #D (hD D)
  have hlimB : Tendsto (fun j => (1 - ε) * ∑ A ∈ B, weight #(R j) (b j) m #A) l (𝓝 ((1 - ε) * σB)) :=
    (tendsto_finsetSum _ fun D _ => tendsto_weight hN hb hp hp1 m #D (hD D)).const_mul _
  filter_upwards [hforce, hlimW.eventually_lt hlimB hε1, hcount, h.mem, h.inj, h.card_rest,
    eventually_sizes (m := m) hN hp hp1 hb] with j h1 h2 h3 h4 h5 h6 h7
  -- densities of the patterns
  set u : Finset (Fin m) → ℝ := fun D => pr (rest R e j) (b j - #D)
    fun S => ¬0 ≤ ∑ i ∈ S, x j i + ∑ i ∈ D, x j (e j i)
  set v : Finset (Fin m) → ℝ := fun D => pr (rest R e j) (b j - #D)
    fun S => 0 ≤ ∑ i ∈ S, x j i + ∑ i ∈ D, x j (e j i)
  have huv : ∀ D, u D = 1 - v D := fun D => pr_not (by rw [h6]; omega) _
  have hv0 : ∀ D, 0 ≤ v D := fun D => pr_nonneg _ _ _
  have hu0 : ∀ D, 0 ≤ u D := fun D => pr_nonneg _ _ _
  set ω : Finset (Fin m) → ℝ := fun D => weight #(R j) (b j) m #D
  have hω : ∀ D, 0 < ω D := fun D => weight_pos h7.2
  have htotal : pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) = ∑ D, ω D * v D := by
    rw [pr_eq_sum_patterns h5 h4 h7.1 h7.2]
    refine sum_congr rfl fun D _ => ?_
    congr 1
    have hdis : ∀ T ⊆ R j \ part (e j) univ, Disjoint T (part (e j) D) := fun T hT =>
      disjoint_of_subset_right (image_subset_image (subset_univ D)) (subset_sdiff.1 hT).2
    refine le_antisymm (pr_mono fun T hT _ h6 => ?_) (pr_mono fun T hT _ h6 => ?_)
    · rwa [sum_union (hdis T hT), sum_part h5] at h6
    · rwa [sum_union (hdis T hT), sum_part h5]
  rw [htotal, ← sum_add_sum_compl W] at h3
  -- wins outside `W` are paid by losses in `W`
  have h8 : ∑ D ∈ Wᶜ, ω D * v D ≤ ∑ D ∈ W, ω D * u D := by
    have : ∑ D ∈ W, ω D * u D = ∑ D ∈ W, ω D - ∑ D ∈ W, ω D * v D := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun D _ => by rw [huv]; ring
    rw [this]; linarith
  have hBW : B ⊆ Wᶜ := fun A hA => mem_compl.2 fun h => Finset.disjoint_left.1 hWB h hA
  have hWzero : ∀ D ∈ W, u D = 0 := by
    rcases W.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨D₀, hD₀, hmax⟩ := exists_max_image W u hne
    have h9 : ∑ D ∈ W, ω D * u D ≤ (∑ D ∈ W, ω D) * u D₀ := by
      rw [sum_mul]
      exact sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (hmax D hD) (hω D).le
    have h10 : (∑ A ∈ B, ω A) * ((1 - ε) * u D₀) ≤ ∑ A ∈ B, ω A * v A := by
      rw [sum_mul]
      exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h1 D₀ hD₀ A hA) (hω A).le
    have h11 : ∑ A ∈ B, ω A * v A ≤ ∑ A ∈ Wᶜ, ω A * v A :=
      sum_le_sum_of_subset_of_nonneg hBW fun A _ _ => mul_nonneg (hω A).le (hv0 A)
    have h12 : ((1 - ε) * ∑ A ∈ B, ω A - ∑ D ∈ W, ω D) * u D₀ ≤ 0 := by linarith
    have h13 : 0 < (1 - ε) * ∑ A ∈ B, ω A - ∑ D ∈ W, ω D := by linarith
    have h14 : u D₀ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos h13 hcon
      linarith
    exact fun D hD => le_antisymm ((hmax D hD).trans h14) (hu0 D)
  have hzero : ∀ D ∉ W, v D = 0 := by
    intro D hD
    have h9 : ∑ D ∈ Wᶜ, ω D * v D ≤ 0 := h8.trans (le_of_eq (sum_eq_zero fun D hD => by
      rw [hWzero D hD, mul_zero]))
    have h10 := single_le_sum (f := fun D => ω D * v D) (fun D _ => mul_nonneg (hω D).le (hv0 D))
      (mem_compl.2 hD)
    have h11 : ω D * v D ≤ 0 := h10.trans h9
    exact le_antisymm (by
      by_contra hcon
      push Not at hcon
      have := mul_pos (hω D) hcon
      linarith) (hv0 D)
  -- back to single sets
  have hnone : ∀ (D : Finset (Fin m)) (Q : Finset ℕ → Prop), pr (rest R e j) (b j - #D) Q = 0 →
      ∀ T ⊆ rest R e j, #T = b j - #D → ¬Q T := by
    intro D Q hQ T hT hTc hQT
    unfold pr at hQ
    have h9 := choose_pos' (R := rest R e j) (b := b j - #D) (by rw [h6]; omega)
    rw [div_eq_zero_iff, or_iff_left h9.ne', Nat.cast_eq_zero, card_eq_zero] at hQ
    have : T ∈ (∅ : Finset (Finset ℕ)) := by
      rw [← hQ]; exact mem_filter.2 ⟨mem_powersetCard.2 ⟨hT, hTc⟩, hQT⟩
    simp at this
  intro S hS hSc
  set D := univ.filter fun i => e j i ∈ S
  have hSD : S ∩ part (e j) univ = part (e j) D := by
    ext q
    simp only [part, mem_inter, mem_image, mem_univ, true_and, D, mem_filter]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
  have hsplit : ∑ i ∈ S, x j i = ∑ i ∈ S \ part (e j) univ, x j i + ∑ i ∈ D, x j (e j i) := by
    rw [← sum_part h5 D (x j), ← hSD]
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hT1 : S \ part (e j) univ ⊆ rest R e j := sdiff_subset_sdiff hS subset_rfl
  have hT2 : #(S \ part (e j) univ) = b j - #D := by
    have := card_sdiff_add_card_inter S (part (e j) univ)
    rw [hSD, card_part h5, hSc] at this; omega
  rw [hsplit]
  constructor
  · intro hwin
    by_contra hDW
    exact hnone D _ (hzero D hDW) _ hT1 hT2 hwin
  · intro hDW
    by_contra hlose
    exact hnone D _ (hWzero D hDW) _ hT1 hT2 hlose

end NonnegativeSums
