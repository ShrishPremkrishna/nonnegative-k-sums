import NonnegativeSums.Cases

/-!
# Two blocks
-/

namespace NonnegativeSums

open Finset Filter Topology Function

lemma signed_eq {m : ℕ} (a : Fin m → ℝ) (A : Finset (Fin m)) :
    signed a A = 2 * ∑ i ∈ A, a i - ∑ i, a i := by
  have h1 : signed a A = ∑ i, (2 * (if i ∈ A then a i else 0) - a i) :=
    sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [h1, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]

/-- With fair choices, a centred sum that is positive with probability at most one quarter comes from two
numbers of equal absolute value. -/
lemma two_weights {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} (h : ∀ i, a i ≠ 0)
    (hP : 4 * #{D : Finset (Fin m) | 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i} ≤ 2 ^ m) :
    m = 2 ∧ ∀ i j, |a i| = |a j| := by
  set P := univ.filter fun D : Finset (Fin m) => 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i
  set Z := univ.filter fun D : Finset (Fin m) => |signed a D| ≤ 0
  have hneg : #(univ.filter fun D : Finset (Fin m) => ∑ i ∈ D, a i < 1 / 2 * ∑ i, a i) = #P := by
    refine card_equiv (compl_involutive (α := Finset (Fin m))).toPerm fun D => ?_
    have := sum_add_sum_compl D a
    simp only [P, mem_filter, mem_univ, true_and, Involutive.coe_toPerm]
    constructor <;> intro <;> linarith
  have hcov : (univ : Finset (Finset (Fin m))) ⊆
      Z ∪ (P ∪ univ.filter fun D : Finset (Fin m) => ∑ i ∈ D, a i < 1 / 2 * ∑ i, a i) := by
    intro D _
    rcases lt_trichotomy (∑ i ∈ D, a i) (1 / 2 * ∑ i, a i) with h1 | h1 | h1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩))
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [signed_eq, h1]; simp
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩))
  have h2 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [hneg, card_univ, Fintype.card_finset, Fintype.card_fin] at h2
  have hZ : 2 ^ m ≤ 2 * #Z := by omega
  have habs := card_signed_abs a fun t => |t| ≤ 0
  have hpos : ∀ i, 0 < |a i| := fun i => abs_pos.2 (h i)
  have hZne : Z.Nonempty := card_pos.1 (by have : 0 < 2 ^ m := by positivity
                                           omega)
  obtain ⟨A, hA⟩ := hZne
  have hA := abs_eq_zero.1 (le_antisymm (mem_filter.1 hA).2 (abs_nonneg _))
  by_cases h3 : 3 ≤ m
  · exfalso
    obtain ⟨L, -, hL⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := 3) (by simpa using h3)
    have h4 := card_window_large (fun i => |a i|) (fun i => (hpos i).le) (w := 0) L fun i _ => hpos i
    rw [← habs, hL, Fintype.card_fin] at h4
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [Nat.add_sub_cancel_left] at h4
    have h5 : Nat.choose 3 (3 / 2) = 3 := by decide
    rw [h5] at h4
    rw [pow_add] at hZ
    have : 0 < 2 ^ r := by positivity
    simp only [Z] at hZ
    omega
  have : m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl
  · exfalso
    simp only [signed, Fin.sum_univ_one] at hA
    split_ifs at hA
    · exact h 0 hA
    · exact h 0 (neg_eq_zero.1 hA)
  · refine ⟨rfl, ?_⟩
    simp only [signed, Fin.sum_univ_two] at hA
    have h01 : |a 0| = |a 1| := by
      refine abs_eq_abs.2 ?_
      split_ifs at hA
      · right; linarith
      · left; linarith
      · left; linarith
      · right; linarith
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01]

lemma sum_finset_two (F : Finset (Fin 2) → ℝ) : ∑ D, F D = F ∅ + F {0} + F {1} + F univ := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

theorem two_blocks (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {b : ℕ → ℕ}
    (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / 2)))
    (hlt : ∀ᶠ j in (l : Filter ℕ), 2 * b j < #(R j))
    (hcount : ∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤
      weight #(R j) (b j) 2 0) :
    ∀ᶠ j in (l : Filter ℕ), ∃ T ⊆ R j, #T = 2 ∧ ∀ S ⊆ R j, #S = b j →
      (0 ≤ ∑ i ∈ S, x j i ↔ #(S ∩ T) = 0) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hwt := tendsto_weight hN hb hq hq1 2 0 (by norm_num)
  have e14 : (1 / 2 : ℝ) ^ 0 * (1 - 1 / 2) ^ (2 - 0) = 1 / 4 := by norm_num
  rw [e14] at hwt
  obtain ⟨-, hlow⟩ := tendsto_div_of_le hb hN
  obtain ⟨m, hm, e, a, hhead⟩ := exists_head_of_rare l h0 h1 hN (by
    filter_upwards [hlt, hlow (1 / 8) (by norm_num)] with j h2 h3
    have : (#(R j) : ℝ) ≤ 8 * b j := by linarith
    exact ⟨h2.le, by exact_mod_cast this⟩) (by
    intro w hw
    have hsmall : Tendsto (fun j => ((#(R j) - 2 * b j : ℕ) : ℝ) / #(R j) / w ^ 2) l (𝓝 0) := by
      have h2 : Tendsto (fun j => (1 - 2 * ((b j : ℝ) / #(R j))) / w ^ 2) l
          (𝓝 ((1 - 2 * (1 / 2)) / w ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_mul 2)).div_const _
      have e0 : (1 - 2 * (1 / 2) : ℝ) / w ^ 2 = 0 := by norm_num
      rw [e0] at h2
      refine h2.congr' ?_
      filter_upwards [hlt, hN.eventually_gt_atTop 0] with j h3 h4
      rw [Nat.cast_sub h3.le]
      have := h4.ne'
      push_cast; field_simp
    filter_upwards [hcount, hwt.eventually_lt_const (show (1 / 4 : ℝ) < 3 / 10 by norm_num),
      hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num), h0, h1, hN.eventually_gt_atTop 0]
      with j h2 h3 h4 h5 h6 h7
    have hne : (R j).Nonempty := card_pos.1 (by exact_mod_cast h7)
    have h8 := chebyshev_ratio hne (x j) (Nat.sub_le #(R j) (2 * b j)) hw
    rw [h5, h6, mul_zero, mul_one] at h8
    have h9 : pr (R j) (#(R j) - 2 * b j) (fun T => w ≤ ∑ i ∈ T, x j i) ≤ 1 / 10 := by
      refine le_trans (pr_mono fun T _ _ hT => ?_) (h8.trans h4.le)
      rw [sub_zero]; exact hT.trans (le_abs_self _)
    linarith)
  obtain ⟨g, hg, hg0, hg1, hlim⟩ := hhead.limits h0 hN hq hq1 hb
  have hL := le_of_tendsto_of_tendsto hlim hwt hcount
  have hw : ∀ D : Finset (Fin m), (1 / 2 : ℝ) ^ #D * (1 - 1 / 2) ^ (m - #D) = (1 / 2) ^ m := by
    intro D
    have : #D ≤ m := (card_le_univ D).trans (by simp)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' this]
  simp_rw [hw] at hL
  rw [← mul_sum] at hL
  have hP : 4 * #{D : Finset (Fin m) | 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i} ≤ 2 ^ m := by
    have h2 : (#{D : Finset (Fin m) | 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i} : ℝ) ≤ ∑ D, g D := by
      calc (#{D : Finset (Fin m) | 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i} : ℝ) =
            ∑ D ∈ univ.filter (fun D : Finset (Fin m) => 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i), g D := by
            rw [sum_congr rfl fun D hD => hg1 D (mem_filter.1 hD).2]; simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ => hg0 D
    have h3 : (0 : ℝ) < 2 ^ m := by positivity
    have h4 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < (1 / 2) ^ m := by positivity
    have h6 : 4 * (#{D : Finset (Fin m) | 1 / 2 * ∑ i, a i < ∑ i ∈ D, a i} : ℝ) ≤ 2 ^ m := by
      have := mul_le_mul_of_nonneg_left h2 h5.le
      have := mul_le_mul_of_nonneg_right (this.trans hL) h3.le
      nlinarith
    exact_mod_cast h6
  obtain ⟨rfl, habs⟩ := two_weights hm hhead.ne hP
  rw [sum_finset_two] at hL
  have hsum : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ rest R e j, x j i = -(x j (e j 0) + x j (e j 1)) := by
    filter_upwards [hhead.sum_rest h0] with j h2
    rw [h2, Fin.sum_univ_two]
  have hfull : ∀ D : Finset (Fin 2), g D = 1 → ∀ D', D' ≠ D → g D' < 1 / 4 := by
    intro D hD D' hne
    by_contra hcon
    push Not at hcon
    have key : 5 / 4 ≤ ∑ D, g D := by
      have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ {D', D}) fun D (_ : D ∈ univ) _ => hg0 D
      rw [sum_pair hne] at h2
      linarith
    rw [sum_finset_two] at key
    norm_num at hL
    linarith
  -- both numbers are negative
  have hneg : ∀ i, a i < 0 := by
    have h01 := habs 0 1
    rcases lt_or_gt_of_ne (hhead.ne 0) with h2 | h2 <;> rcases lt_or_gt_of_ne (hhead.ne 1) with h3 | h3
    · intro i; fin_cases i <;> assumption
    · exfalso
      rw [abs_of_neg h2, abs_of_pos h3] at h01
      have h4 : g {1} = 1 := hg1 _ (by rw [Fin.sum_univ_two, sum_singleton]; linarith)
      obtain ⟨D, hD, hmean⟩ := hhead.mean_sign h0 hN hq hq1 hb
      have h5 := hhead.tie_half hN hb (hg D) hmean
      have h6 := hfull _ h4 D (by rcases hD with rfl | rfl <;> decide)
      linarith
    · exfalso
      rw [abs_of_pos h2, abs_of_neg h3] at h01
      have h4 : g {0} = 1 := hg1 _ (by rw [Fin.sum_univ_two, sum_singleton]; linarith)
      obtain ⟨D, hD, hmean⟩ := hhead.mean_sign h0 hN hq hq1 hb
      have h5 := hhead.tie_half hN hb (hg D) hmean
      have h6 := hfull _ h4 D (by rcases hD with rfl | rfl <;> decide)
      linarith
    · exfalso
      have h4 : g univ = 1 := hg1 _ (by rw [Fin.sum_univ_two]; linarith)
      have hpos := ((hhead.lim 0).add (hhead.lim 1)).eventually_const_lt (show (0 : ℝ) < a 0 + a 1 by linarith)
      have key : ∀ i i' : Fin 2, (∀ u : ℕ → Fin 2 → ℝ, ∀ j, u j 0 + u j 1 = u j i + u j i') →
          (∀ᶠ j in (l : Filter ℕ), x j (e j i') ≤ x j (e j i)) → 1 / 4 ≤ g {i} := by
        intro i i' hii h5
        refine hhead.tie_half hN hb (hg {i}) ?_
        filter_upwards [h5, hsum, hpos, hlt] with j h6 h7 h8 h9
        have h10 : x j (e j 0) + x j (e j 1) = x j (e j i) + x j (e j i') :=
          hii (fun j i => x j (e j i)) j
        rw [h7, sum_singleton, card_singleton]
        have h11 : ((b j - 1 : ℕ) : ℝ) / (#(R j) - 2 : ℕ) ≤ 1 / 2 := by
          rcases Nat.eq_zero_or_pos (#(R j) - 2) with h12 | h12
          · rw [h12]; simp
          · have h13 : (0 : ℝ) < (#(R j) - 2 : ℕ) := by exact_mod_cast h12
            rw [div_le_div_iff₀ h13 (by norm_num)]
            have : 2 * (b j - 1) ≤ #(R j) - 2 := by omega
            have : (2 : ℝ) * (b j - 1 : ℕ) ≤ (#(R j) - 2 : ℕ) := by exact_mod_cast this
            linarith
        nlinarith
      rcases Ultrafilter.em l fun j => x j (e j 1) ≤ x j (e j 0) with h5 | h5
      · have := key 0 1 (fun _ _ => rfl) h5
        have := hfull _ h4 {0} (by decide)
        linarith
      · have := key 1 0 (fun _ _ => add_comm _ _) (h5.mono fun j h => (not_le.1 h).le)
        have := hfull _ h4 {1} (by decide)
        linarith
  -- the exact family
  have h01 : a 0 = a 1 := by
    have := habs 0 1
    rw [abs_of_neg (hneg 0), abs_of_neg (hneg 1)] at this
    linarith
  have hfam := hhead.exact_family h0 hN hq hq1 hb {∅} {{0}, {1}} (by decide) (by
      intro D hD A hA
      rw [mem_singleton] at hD
      have hA1 : #A = 1 := by revert hA; revert A; decide
      filter_upwards [hlt, eventually_sizes (m := 2) hN hq hq1 hb] with j h2 h3
      rw [hD, hA1, card_empty]; omega) (by
      intro D hD A hA
      rw [mem_singleton] at hD
      subst hD
      have hA1 : A = {0} ∨ A = {1} := by simpa using hA
      rw [compl_empty, Fin.sum_univ_two]
      rcases hA1 with rfl | rfl <;> rw [sum_singleton] <;> norm_num <;> linarith [hneg 0, hneg 1]) (by
      rw [sum_singleton, sum_pair (by decide)]; norm_num) (by
      filter_upwards [hcount] with j h2
      rwa [sum_singleton, card_empty])
  filter_upwards [hfam, hhead.mem, hhead.inj] with j h2 h3 h4
  refine ⟨part (e j) univ, fun i hi => ?_, by rw [card_part h4]; simp, fun S hS hSc => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact h3 i
  rw [h2 S hS hSc, mem_singleton, card_eq_zero]
  constructor
  · intro h5
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_inter.1 hq
    obtain ⟨i, -, rfl⟩ := mem_image.1 hq2
    have : i ∈ univ.filter fun i => e j i ∈ S := mem_filter.2 ⟨mem_univ _, hq1⟩
    rw [h5] at this; simp at this
  · intro h5
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have : e j i ∈ S ∩ part (e j) univ :=
      mem_inter.2 ⟨(mem_filter.1 hi).2, mem_image_of_mem _ (mem_univ i)⟩
    rw [h5] at this; simp at this

end NonnegativeSums
