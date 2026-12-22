import NonnegativeSums.Structure
import NonnegativeSums.SmallCases

/-!
# The finite model for the exceptional numbers

A random `b`-set meets the exceptional elements in a random pattern. The probabilities of the patterns
converge to those of independent choices, and Chebyshev's inequality determines the sum given the pattern.
-/

namespace NonnegativeSums

open Finset Filter Topology

/-- The set of exceptional elements with indices in `D`. -/
def part {m : ℕ} (e : Fin m → ℕ) (D : Finset (Fin m)) : Finset ℕ := D.image e

lemma card_part {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e) (D : Finset (Fin m)) :
    #(part e D) = #D := card_image_of_injective _ he

lemma sum_part {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e) (D : Finset (Fin m)) (x : ℕ → ℝ) :
    ∑ i ∈ part e D, x i = ∑ i ∈ D, x (e i) := sum_image fun _ _ _ _ h => he h

/-- The probability of a pattern with `d` of `m` elements in a random `b`-set of `N`. -/
noncomputable def weight (N b m d : ℕ) : ℝ := (N - m).choose (b - d) / N.choose b

/-- The probability of an event as an average over the patterns. -/
lemma pr_eq_sum_patterns {R : Finset ℕ} {m b : ℕ} {e : Fin m → ℕ} (he : Function.Injective e)
    (hR : ∀ i, e i ∈ R) (hb : m ≤ b) (hbN : b + m ≤ #R) (Q : Finset ℕ → Prop) :
    pr R b Q = ∑ D : Finset (Fin m), weight #R b m #D *
      pr (R \ part e univ) (b - #D) fun T => Q (T ∪ part e D) := by
  classical
  have hH : part e univ ⊆ R := fun i hi => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact hR i
  have hcH : #(part e univ) = m := by rw [card_part he, card_univ, Fintype.card_fin]
  have hD : ∀ D : Finset (Fin m), #D ≤ m := fun D => (card_le_univ D).trans (by simp)
  have hsub : ∀ D : Finset (Fin m), part e D ⊆ part e univ := fun D => image_subset_image (subset_univ D)
  have hcR : #(R \ part e univ) = #R - m := by rw [card_sdiff_of_subset hH, hcH]
  have hcount : #{T ∈ powersetCard b R | Q T} = ∑ D : Finset (Fin m),
      #{T ∈ powersetCard (b - #D) (R \ part e univ) | Q (T ∪ part e D)} := by
    rw [card_eq_sum_card_fiberwise (f := fun T => univ.filter fun i => e i ∈ T) (t := univ)
      fun T _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun D _ => ?_
    have h1 := card_pattern (α := ℕ) hH (hsub D) (b := b) (by rw [card_part he]; exact (hD D).trans hb)
      fun T => Q (T ∪ part e D)
    rw [card_part he] at h1
    rw [← h1]
    congr 1
    ext T
    simp only [mem_filter, and_assoc]
    refine and_congr_right fun _ => ?_
    have h2 : (univ.filter fun i => e i ∈ T) = D ↔ T ∩ part e univ = part e D := by
      constructor
      · rintro rfl
        ext p
        simp only [part, mem_inter, mem_image, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
        · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
      · intro h
        ext i
        have h3 := Finset.ext_iff.1 h (e i)
        simp only [part, mem_inter, mem_image, mem_univ, true_and, he.eq_iff, exists_eq,
          exists_eq_right, and_true] at h3
        simpa using h3
    rw [h2, and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, sdiff_union_inter]
  have hpos := choose_pos' (R := R) (b := b) (by omega)
  unfold pr
  rw [div_eq_iff hpos.ne', sum_mul]
  have h3 : (#{T ∈ powersetCard b R | Q T} : ℝ) = ∑ D : Finset (Fin m),
      (#{T ∈ powersetCard (b - #D) (R \ part e univ) | Q (T ∪ part e D)} : ℝ) := by
    rw [hcount]; push_cast; rfl
  refine (by convert h3 : _ = _) |>.trans (sum_congr rfl fun D _ => ?_)
  have h4 : (0 : ℝ) < (#R - m).choose (b - #D) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [hcR]
  unfold weight
  have h5 : (((#R).choose b : ℕ) : ℝ) ≠ 0 := hpos.ne'
  field_simp

/-! ### Limits of the weights -/

lemma weight_succ_left {N b m d : ℕ} (hm : m < N) (hd : d < b) (hb : b - d ≤ N - m) (hb' : b ≤ N) :
    weight N b (m + 1) (d + 1) = weight N b m d * ((b - d : ℕ) / (N - m : ℕ)) := by
  unfold weight
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show N - m ≠ 0 by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (show b - d ≠ 0 by omega)
  rw [show N - (m + 1) = u by omega, show b - (d + 1) = v by omega, hu, hv]
  have h : (u.succ : ℝ) * u.choose v = u.succ.choose v.succ * v.succ := by
    exact_mod_cast Nat.add_one_mul_choose_eq u v
  have h0 : (N.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb').ne'
  have h1 : (u.succ : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma weight_succ_right {N b m d : ℕ} (hm : m < N) (hb : b - d ≤ N - m) (hb' : b ≤ N) :
    weight N b (m + 1) d = weight N b m d * (((N - m : ℕ) - (b - d : ℕ)) / (N - m : ℕ)) := by
  unfold weight
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show N - m ≠ 0 by omega)
  rw [show N - (m + 1) = u by omega, hu]
  rw [hu] at hb
  have h : (u.choose (b - d) : ℝ) * u.succ = u.succ.choose (b - d) * (u.succ - (b - d : ℕ)) := by
    have h2 := Nat.choose_mul_succ_eq u (b - d)
    have h3 : ((u + 1 - (b - d) : ℕ) : ℝ) = (u.succ : ℝ) - (b - d : ℕ) := by
      rw [Nat.cast_sub hb]
    rw [← h3]
    exact_mod_cast h2
  have h0 : (N.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb').ne'
  have h1 : (u.succ : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma tendsto_ratio {l : Filter ℕ} {N b : ℕ → ℕ} {p : ℝ} (hN : Tendsto (fun j => (N j : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / N j) l (𝓝 p)) (hp : 0 < p) (m d : ℕ) :
    Tendsto (fun j => ((b j - d : ℕ) : ℝ) / (N j - m : ℕ)) l (𝓝 p) := by
  have h0 : ∀ c : ℝ, Tendsto (fun j => c / (N j : ℝ)) l (𝓝 0) := fun c => hN.const_div_atTop c
  have h1 : Tendsto (fun j => ((b j : ℝ) / N j - d / N j) / (1 - m / N j)) l (𝓝 ((p - 0) / (1 - 0))) :=
    (hb.sub (h0 d)).div (tendsto_const_nhds.sub (h0 m)) (by norm_num)
  rw [sub_zero, sub_zero, div_one] at h1
  refine h1.congr' ?_
  have hbN : ∀ᶠ j in l, (d : ℝ) / N j < b j / N j := (h0 d).eventually_lt hb hp
  filter_upwards [hN.eventually_gt_atTop (m : ℝ), hbN] with j h2 h3
  have h4 : (0 : ℝ) < N j := lt_of_le_of_lt (Nat.cast_nonneg m) h2
  have h5 : m < N j := by exact_mod_cast h2
  have h6 : d < b j := by
    have := (div_lt_div_iff_of_pos_right h4).1 h3; exact_mod_cast this
  rw [Nat.cast_sub h5.le, Nat.cast_sub h6.le]
  have h7 : (N j : ℝ) - m ≠ 0 := by linarith
  field_simp

lemma tendsto_weight {l : Filter ℕ} {N b : ℕ → ℕ} {p : ℝ} (hN : Tendsto (fun j => (N j : ℝ)) l atTop)
    (hb : Tendsto (fun j => (b j : ℝ) / N j) l (𝓝 p)) (hp : 0 < p) (hp1 : p < 1) (m d : ℕ) (hd : d ≤ m) :
    Tendsto (fun j => weight (N j) (b j) m d) l (𝓝 (p ^ d * (1 - p) ^ (m - d))) := by
  have hev : ∀ m d : ℕ, ∀ᶠ j in l, m < N j ∧ d < b j ∧ b j - d ≤ N j - m ∧ b j ≤ N j := by
    intro m d
    have h1 := tendsto_ratio hN hb hp 0 0
    have h2 := tendsto_ratio hN hb hp m d
    have h0 : ∀ c : ℝ, Tendsto (fun j => c / (N j : ℝ)) l (𝓝 0) := fun c => hN.const_div_atTop c
    filter_upwards [hN.eventually_gt_atTop (m : ℝ), (h0 d).eventually_lt hb hp,
      hb.eventually_lt_const hp1, h2.eventually_lt_const hp1] with j h3 h4 h5 h6
    have h7 : (0 : ℝ) < N j := lt_of_le_of_lt (Nat.cast_nonneg m) h3
    have h8 : m < N j := by exact_mod_cast h3
    rw [div_lt_one h7] at h5
    have h9 : (0 : ℝ) < (N j - m : ℕ) := by exact_mod_cast (by omega : 0 < N j - m)
    rw [div_lt_one h9] at h6
    refine ⟨h8, ?_, by exact_mod_cast h6.le, by exact_mod_cast h5.le⟩
    have := (div_lt_div_iff_of_pos_right h7).1 h4; exact_mod_cast this
  induction m generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    have : Tendsto (fun _ : ℕ => (1 : ℝ)) l (𝓝 (p ^ 0 * (1 - p) ^ (0 - 0))) := by
      simpa using tendsto_const_nhds
    refine this.congr' ?_
    filter_upwards [hev 0 0] with j hj
    unfold weight
    rw [Nat.sub_zero, Nat.sub_zero, div_self]
    exact_mod_cast (Nat.choose_pos hj.2.2.2).ne'
  | succ m ih =>
    rcases Nat.lt_or_ge m d with h | h
    · obtain rfl : d = m + 1 := by omega
      have h1 := (ih m le_rfl).mul (tendsto_ratio hN hb hp m m)
      have h2 : p ^ m * (1 - p) ^ (m - m) * p = p ^ (m + 1) * (1 - p) ^ (m + 1 - (m + 1)) := by
        simp; ring
      rw [h2] at h1
      refine h1.congr' ?_
      filter_upwards [hev m m] with j hj
      exact (weight_succ_left hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).symm
    · have h1 := (ih d h).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ratio hN hb hp m d))
      have h2 : p ^ d * (1 - p) ^ (m - d) * (1 - p) = p ^ d * (1 - p) ^ (m + 1 - d) := by
        rw [Nat.succ_sub h, pow_succ]; ring
      rw [h2] at h1
      refine h1.congr' ?_
      filter_upwards [hev m d] with j hj
      rw [weight_succ_right hj.1 hj.2.2.1 hj.2.2.2]
      have h3 : ((N j - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N j - m ≠ 0)
      rw [sub_div, div_self h3]

/-! ### The sum over the other elements -/

section

variable {l : Ultrafilter ℕ} {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ} {m : ℕ} {e : ℕ → Fin m → ℕ}
  {a : Fin m → ℝ}

/-- The elements that are not exceptional. -/
def rest (R : ℕ → Finset ℕ) (e : ℕ → Fin m → ℕ) (j : ℕ) : Finset ℕ := R j \ part (e j) univ

lemma Head.sum_rest (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0) :
    ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ rest R e j, x j i = -∑ i, x j (e j i) := by
  filter_upwards [h.mem, h.inj, h0] with j h1 h2 h3
  have hsub : part (e j) univ ⊆ R j := fun i hi => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact h1 i
  have := sum_sdiff (f := x j) hsub
  rw [h3, sum_part h2] at this
  unfold rest; linarith

lemma Head.card_rest (h : Head l R x e a) : ∀ᶠ j in (l : Filter ℕ), #(rest R e j) = #(R j) - m := by
  filter_upwards [h.mem, h.inj] with j h1 h2
  have hsub : part (e j) univ ⊆ R j := fun i hi => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hi; exact h1 i
  unfold rest
  rw [card_sdiff_of_subset hsub, card_part h2, card_univ, Fintype.card_fin]

lemma Head.tendsto_sum (h : Head l R x e a) (D : Finset (Fin m)) :
    Tendsto (fun j => ∑ i ∈ D, x j (e j i)) l (𝓝 (∑ i ∈ D, a i)) :=
  tendsto_finsetSum _ fun i _ => h.lim i

/-- A sample from the other elements has a sum close to its mean. -/
theorem Head.concentration (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => pr (rest R e j) (b j - d) fun T => δ ≤ |∑ i ∈ T, x j i + p * ∑ i, a i|) l (𝓝 0) := by
  have hr := tendsto_ratio hN hb hp m d
  -- the mean converges
  have hmean : Tendsto (fun j => ((b j - d : ℕ) : ℝ) / (#(R j) - m : ℕ) * -∑ i, x j (e j i)) l
      (𝓝 (p * -∑ i, a i)) := hr.mul (h.tendsto_sum univ).neg
  have hup : Tendsto (fun j => (∑ i ∈ R j \ univ.image (e j), x j i ^ 2) / (δ / 2) ^ 2) l (𝓝 0) := by
    simpa using h.tail.div_const ((δ / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun j => pr_nonneg _ _ _) ?_
  have hclose := (Metric.tendsto_nhds.1 hmean) (δ / 2) (by positivity)
  filter_upwards [h.sum_rest h0, h.card_rest, hclose, hr.eventually_lt_const hp1,
    hN.eventually_gt_atTop (m : ℝ)] with j h1 h2 h3 h4 h5
  have h6 : m < #(R j) := by exact_mod_cast h5
  have h7 : (0 : ℝ) < (#(R j) - m : ℕ) := by exact_mod_cast (by omega : 0 < #(R j) - m)
  rw [div_lt_one h7] at h4
  have h8 : b j - d ≤ #(rest R e j) := by rw [h2]; exact_mod_cast h4.le
  have hne : (rest R e j).Nonempty := card_pos.1 (by rw [h2]; omega)
  refine le_trans (pr_mono fun T _ _ hT => ?_) (chebyshev hne (x j) h8 (by positivity : 0 < δ / 2))
  rw [h1, h2]
  rw [Real.dist_eq] at h3
  have h9 := abs_sub_abs_le_abs_sub (∑ i ∈ T, x j i + p * ∑ i, a i)
    (((b j - d : ℕ) : ℝ) / (#(R j) - m : ℕ) * -∑ i, x j (e j i) - p * -∑ i, a i)
  have h10 : ∑ i ∈ T, x j i + p * ∑ i, a i -
      (((b j - d : ℕ) : ℝ) / (#(R j) - m : ℕ) * -∑ i, x j (e j i) - p * -∑ i, a i) =
      ∑ i ∈ T, x j i - ((b j - d : ℕ) : ℝ) / (#(R j) - m : ℕ) * -∑ i, x j (e j i) := by ring
  rw [h10] at h9
  linarith

/-- Given a pattern, the event is decided unless the pattern is a tie: the limits of the conditional
probabilities, and the limit of the probability of a nonnegative sum. -/
theorem Head.limits (h : Head l R x e a) (h0 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop) {b : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 p)) :
    ∃ g : Finset (Fin m) → ℝ,
      (∀ D, Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
        0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 (g D))) ∧
      (∀ D, 0 ≤ g D) ∧ (∀ D, p * ∑ i, a i < ∑ i ∈ D, a i → g D = 1) ∧
      Tendsto (fun j => pr (R j) (b j) fun T => 0 ≤ ∑ i ∈ T, x j i) l
        (𝓝 (∑ D : Finset (Fin m), p ^ #D * (1 - p) ^ (m - #D) * g D)) := by
  have hlim : ∀ D : Finset (Fin m), ∃ c, 0 ≤ c ∧ Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
      0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 c) := by
    intro D
    have hmem : ∀ᶠ j in (l : Filter ℕ), pr (rest R e j) (b j - #D) (fun T =>
        0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun j => ⟨pr_nonneg _ _ _, pr_le_one _ _ _⟩
    obtain ⟨c, hc, hc'⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc (0 : ℝ) 1)
      (l.map fun j => pr (rest R e j) (b j - #D) fun T => 0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) hmem
    exact ⟨c, hc.1, hc'⟩
  choose g hg0 hg using hlim
  have hD : ∀ D : Finset (Fin m), #D ≤ m := fun D => (card_le_univ D).trans (by simp)
  have h0' : ∀ c : ℝ, Tendsto (fun j => c / (#(R j) : ℝ)) l (𝓝 0) := fun c => hN.const_div_atTop c
  have hsize : ∀ᶠ j in (l : Filter ℕ), m ≤ b j ∧ b j + m ≤ #(R j) := by
    have h2 : Tendsto (fun j => (b j : ℝ) / #(R j) + m / #(R j)) l (𝓝 (p + 0)) := hb.add (h0' m)
    rw [add_zero] at h2
    filter_upwards [(h0' m).eventually_lt hb hp, h2.eventually_lt_const hp1, hN.eventually_gt_atTop 0]
      with j h3 h4 h5
    have h6 := (div_lt_div_iff_of_pos_right h5).1 h3
    rw [← add_div, div_lt_one h5] at h4
    exact ⟨by exact_mod_cast h6.le, by exact_mod_cast h4.le⟩
  refine ⟨g, hg, hg0, fun D hpos => ?_, ?_⟩
  · -- a pattern above its mean
    set δ := (∑ i ∈ D, a i - p * ∑ i, a i) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have h2 := h.concentration h0 hN hp hp1 hb #D hδ
    have h3 : Tendsto (fun j => 1 - pr (rest R e j) (b j - #D)
        fun T => δ ≤ |∑ i ∈ T, x j i + p * ∑ i, a i|) l (𝓝 (1 - 0)) := tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    have h4 : Tendsto (fun j => pr (rest R e j) (b j - #D) fun T =>
        0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_
        (Eventually.of_forall fun j => pr_le_one _ _ _)
      filter_upwards [hsize, h.card_rest, (Metric.tendsto_nhds.1 (h.tendsto_sum D)) δ hδ] with j h5 h6 h7
      rw [← pr_not (by rw [h6]; omega)]
      refine pr_mono fun T _ _ hT => ?_
      push Not at hT
      rw [Real.dist_eq] at h7
      have h8 := abs_lt.1 h7
      have h9 := abs_lt.1 hT
      have : ∑ i ∈ D, a i - p * ∑ i, a i = 2 * δ := by simp only [δ]; ring
      linarith [h8.1, h9.1]
    exact tendsto_nhds_unique (hg D) h4
  · have h2 : Tendsto (fun j => ∑ D : Finset (Fin m), weight #(R j) (b j) m #D *
        pr (rest R e j) (b j - #D) fun T => 0 ≤ ∑ i ∈ T, x j i + ∑ i ∈ D, x j (e j i)) l
        (𝓝 (∑ D : Finset (Fin m), p ^ #D * (1 - p) ^ (m - #D) * g D)) :=
      tendsto_finsetSum _ fun D _ => (tendsto_weight hN hb hp hp1 m #D (hD D)).mul (hg D)
    refine h2.congr' ?_
    filter_upwards [h.mem, h.inj, hsize] with j h3 h4 h5
    rw [pr_eq_sum_patterns h4 h3 h5.1 h5.2]
    refine sum_congr rfl fun D _ => ?_
    congr 1
    have hdis : ∀ T ⊆ R j \ part (e j) univ, Disjoint T (part (e j) D) := fun T hT =>
      disjoint_of_subset_right (image_subset_image (subset_univ D)) (subset_sdiff.1 hT).2
    refine le_antisymm (pr_mono fun T hT _ h6 => ?_) (pr_mono fun T hT _ h6 => ?_)
    · rwa [sum_union (hdis T hT), sum_part h4]
    · rwa [sum_union (hdis T hT), sum_part h4] at h6

end

end NonnegativeSums
