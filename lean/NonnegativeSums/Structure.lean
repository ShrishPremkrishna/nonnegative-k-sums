import NonnegativeSums.Pairing
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Bounded

/-!
# All but boundedly many of the numbers are small

If the energy of random pairings is bounded, the population has a bounded number of exceptional elements
and the squares of the others have a small sum. Along an ultrafilter the exceptional numbers converge.
-/

namespace NonnegativeSums

open Finset Filter Topology

/-- The number of exceptional elements. -/
def headBound : ℕ := 16004096

lemma headBound_eq : (headBound : ℝ) = 16 * signC := by unfold headBound signC; norm_num

section

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
lemma exists_center [Nonempty X] {x : X → ℝ} {w E : ℝ} (h : energy x w ≤ Fintype.card X * E) :
    ∃ q, ∑ p, gapSq x w p q ≤ E := by
  unfold energy at h
  rw [sum_comm] at h
  obtain ⟨q, -, hq⟩ := exists_le_of_sum_le (s := (univ : Finset X)) univ_nonempty
    (f := fun q => ∑ p, gapSq x w p q) (g := fun _ => E) (by simpa using h)
  exact ⟨q, hq⟩

/-- The structure of a population with bounded energy. -/
lemma exists_small_tail {x : X → ℝ} (h0 : ∑ p, x p = 0) (h1 : ∑ p, x p ^ 2 ≤ 1) {w : ℝ} (hw : 0 < w)
    (hN : 2 * headBound ≤ Fintype.card X) (hE : energy x w ≤ Fintype.card X * (headBound * w ^ 2)) :
    ∃ H : Finset X, #H ≤ headBound ∧
      ∑ p ∈ Hᶜ, x p ^ 2 ≤ 6 * headBound * w ^ 2 + 8 * headBound / Fintype.card X := by
  have hKpos : 0 < headBound := by unfold headBound; norm_num
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨q, hq⟩ := exists_center hE
  set K : ℝ := ((headBound : ℕ) : ℝ)
  have hK : 0 < K := by simp only [K]; exact_mod_cast hKpos
  set c := x q
  set H := univ.filter fun p => w < |x p - c|
  have hw2 : 0 < w ^ 2 := by positivity
  have hsplit := sum_add_sum_compl H fun p => gapSq x w p q
  have hH1 : ∀ p ∈ H, gapSq x w p q = w ^ 2 := by
    intro p hp
    have := (mem_filter.1 hp).2
    refine min_eq_right ?_
    rw [← sq_abs (x p - x q)]
    exact pow_le_pow_left₀ hw.le this.le 2
  have hH2 : ∀ p ∈ Hᶜ, gapSq x w p q = (x p - c) ^ 2 := by
    intro p hp
    have : |x p - c| ≤ w := by simpa [H] using hp
    refine min_eq_left ?_
    rw [← sq_abs (x p - x q)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sum_congr rfl hH1, sum_congr rfl hH2, sum_const, nsmul_eq_mul] at hsplit
  have hD : 0 ≤ ∑ p ∈ Hᶜ, (x p - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hHc : (#H : ℝ) ≤ K := by
    have : (#H : ℝ) * w ^ 2 ≤ K * w ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hw2
  have hHc' : #H ≤ headBound := Nat.cast_le.1 hHc
  refine ⟨H, hHc', ?_⟩
  have hDle : ∑ p ∈ Hᶜ, (x p - c) ^ 2 ≤ K * w ^ 2 := by
    have : 0 ≤ (#H : ℝ) * w ^ 2 := by positivity
    linarith
  -- the common value is small
  set N : ℝ := ((Fintype.card X : ℕ) : ℝ)
  have hNr : 2 * K ≤ N := by simp only [K, N]; exact_mod_cast hN
  set n₀ : ℝ := ((#Hᶜ : ℕ) : ℝ)
  have hn₀ : N / 2 ≤ n₀ := by
    have : #H + #Hᶜ = Fintype.card X := card_add_card_compl H
    have : (#H : ℝ) + n₀ = N := by simp only [n₀, N]; exact_mod_cast this
    linarith
  have hn₀pos : 0 < n₀ := by linarith
  have hsumH : (∑ p ∈ H, x p) ^ 2 ≤ K := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := H) (f := x)
    have h3 : ∑ p ∈ H, x p ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ H) fun _ _ _ => sq_nonneg _).trans h1
    have h4 : 0 ≤ ∑ p ∈ H, x p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) #H]
  have hsumT : (∑ p ∈ Hᶜ, (x p - c)) ^ 2 ≤ n₀ * (K * w ^ 2) :=
    (sq_sum_le_card_mul_sum_sq (s := Hᶜ) (f := fun p => x p - c)).trans
      (mul_le_mul_of_nonneg_left hDle hn₀pos.le)
  have hc : n₀ * c = -(∑ p ∈ H, x p) - ∑ p ∈ Hᶜ, (x p - c) := by
    have h2 := sum_add_sum_compl H x
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [n₀]; linarith
  have hc2 : (n₀ * c) ^ 2 ≤ 2 * K + 2 * (n₀ * (K * w ^ 2)) := by
    rw [hc]
    nlinarith [sq_nonneg ((∑ p ∈ H, x p) - ∑ p ∈ Hᶜ, (x p - c))]
  have hc3 : n₀ * c ^ 2 ≤ 2 * K / n₀ + 2 * (K * w ^ 2) := by
    rw [div_add' _ _ _ hn₀pos.ne', le_div_iff₀ hn₀pos]; nlinarith
  have hc4 : 2 * K / n₀ ≤ 4 * K / N := by
    rw [div_le_div_iff₀ hn₀pos (by linarith)]; nlinarith
  calc ∑ p ∈ Hᶜ, x p ^ 2 ≤ ∑ p ∈ Hᶜ, (2 * (x p - c) ^ 2 + 2 * c ^ 2) :=
        sum_le_sum fun p _ => by nlinarith [sq_nonneg (x p - 2 * c)]
    _ = 2 * ∑ p ∈ Hᶜ, (x p - c) ^ 2 + 2 * (n₀ * c ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; simp only [n₀]; ring
    _ ≤ 2 * (K * w ^ 2) + 2 * (4 * K / N + 2 * (K * w ^ 2)) := by linarith
    _ = _ := by ring

end

/-- Low energy of random pairings gives few exceptional elements. -/
lemma exists_small_tail_finset {R : Finset ℕ} {x : ℕ → ℝ} (h0 : ∑ i ∈ R, x i = 0)
    (h1 : ∑ i ∈ R, x i ^ 2 ≤ 1) {w : ℝ} (hw : 0 < w) (hN : 2 * headBound ≤ #R) {a : ℕ} (ha : #R ≤ 8 * a)
    (hE : ¬2 * signC * w ^ 2 ≤ a * energy (fun i : R => x i) w / (Fintype.card R * (Fintype.card R - 1))) :
    ∃ H ⊆ R, #H ≤ headBound ∧ ∑ i ∈ R \ H, x i ^ 2 ≤ 6 * headBound * w ^ 2 + 8 * headBound / #R := by
  have hcard : Fintype.card R = #R := Fintype.card_coe R
  have hKpos : 0 < headBound := by unfold headBound; norm_num
  have hNr : (2 : ℝ) ≤ #R := by exact_mod_cast (by omega : 2 ≤ #R)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have har : (#R : ℝ) ≤ 8 * a := by exact_mod_cast ha
  obtain ⟨H, hH, hT⟩ := exists_small_tail (X := R) (x := fun i => x i)
    (by rw [sum_coe_sort R x]; exact h0) (by rw [sum_coe_sort R fun i => x i ^ 2]; exact h1) hw
    (by rwa [hcard]) (by
      rw [hcard] at hE ⊢
      push Not at hE
      have h2 : (0 : ℝ) < #R * (#R - 1) := by nlinarith
      rw [div_lt_iff₀ h2] at hE
      rw [headBound_eq]
      have hC : 0 < signC := by unfold signC; norm_num
      have h3 : 0 < signC * w ^ 2 := by positivity
      have h4 : (a : ℝ) * energy (fun i : R => x i) w ≤ a * (#R * (16 * signC * w ^ 2)) := by
        refine hE.le.trans ?_
        have : (#R : ℝ) * (#R - 1) ≤ #R * (8 * a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left this h3.le
        linarith
      exact le_of_mul_le_mul_left h4 ha0)
  refine ⟨H.map (Function.Embedding.subtype _), fun i hi => ?_, by rwa [card_map], ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_map.1 hi; exact p.2
  · rw [hcard] at hT
    refine le_trans (le_of_eq ?_) hT
    refine (sum_bij (fun (p : R) _ => (p : ℕ)) (fun p hp => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ?_) fun _ _ => rfl).symm
    · refine Finset.mem_sdiff.2 ⟨p.2, fun hm => mem_compl.1 hp ?_⟩
      obtain ⟨p', hp', he⟩ := mem_map.1 hm
      exact Subtype.ext he ▸ hp'
    · obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hi
      exact ⟨⟨i, h2⟩, mem_compl.2 fun hm => h3 (mem_map.2 ⟨_, hm, rfl⟩), rfl⟩

/-! ### Limits of the exceptional numbers -/

/-- Finitely many numbers with nonzero limits, and all others with squares of sum tending to zero. -/
structure Head (l : Ultrafilter ℕ) (R : ℕ → Finset ℕ) (x : ℕ → ℕ → ℝ) {m : ℕ} (e : ℕ → Fin m → ℕ)
    (a : Fin m → ℝ) : Prop where
  mem : ∀ᶠ j in (l : Filter ℕ), ∀ i, e j i ∈ R j
  inj : ∀ᶠ j in (l : Filter ℕ), Function.Injective (e j)
  ne : ∀ i, a i ≠ 0
  lim : ∀ i, Tendsto (fun j => x j (e j i)) l (𝓝 (a i))
  tail : Tendsto (fun j => ∑ i ∈ R j \ univ.image (e j), x j i ^ 2) l (𝓝 0)

theorem exists_head (l : Ultrafilter ℕ) {R : ℕ → Finset ℕ} {x : ℕ → ℕ → ℝ}
    (h1 : ∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1)
    (hN : Tendsto (fun j => (#(R j) : ℝ)) l atTop)
    (hH : ∀ w : ℝ, 0 < w → ∀ᶠ j in (l : Filter ℕ), ∃ H ⊆ R j, #H ≤ headBound ∧
      ∑ i ∈ R j \ H, x j i ^ 2 ≤ 6 * headBound * w ^ 2 + 8 * headBound / #(R j)) :
    ∃ m, 0 < m ∧ ∃ (e : ℕ → Fin m → ℕ) (a : Fin m → ℝ), Head l R x e a := by
  classical
  -- the best exceptional set
  have hbest : ∀ j, ∃ H ⊆ R j, #H ≤ headBound ∧ ∀ H' ⊆ R j, #H' ≤ headBound →
      ∑ i ∈ R j \ H, x j i ^ 2 ≤ ∑ i ∈ R j \ H', x j i ^ 2 := by
    intro j
    obtain ⟨H, hH, hmin⟩ := exists_min_image ((R j).powerset.filter fun H => #H ≤ headBound)
      (fun H => ∑ i ∈ R j \ H, x j i ^ 2) ⟨∅, by simp⟩
    obtain ⟨h2, h3⟩ := mem_filter.1 hH
    exact ⟨H, mem_powerset.1 h2, h3, fun H' h4 h5 => hmin H' (mem_filter.2 ⟨mem_powerset.2 h4, h5⟩)⟩
  choose H hHR hHc hHmin using hbest
  have hK : (0 : ℝ) < headBound := by unfold headBound; norm_num
  have htail : Tendsto (fun j => ∑ i ∈ R j \ H j, x j i ^ 2) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw : 0 < Real.sqrt (ε / (24 * headBound)) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [hH _ hw, hN.eventually_gt_atTop (16 * headBound / ε), hN.eventually_gt_atTop 0]
      with j ⟨H', h2, h3, h4⟩ h5 h6
    have h7 := (hHmin j H' h2 h3).trans h4
    rw [Real.sq_sqrt (by positivity)] at h7
    have h8 : 6 * (headBound : ℝ) * (ε / (24 * headBound)) = ε / 4 := by field_simp; norm_num
    have h9 : 8 * (headBound : ℝ) / #(R j) < ε / 2 := by
      rw [div_lt_iff₀ hε] at h5
      rw [div_lt_iff₀ h6]; linarith
    have h10 : 0 ≤ ∑ i ∈ R j \ H j, x j i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h10]
    linarith
  -- the number of exceptional elements is constant
  obtain ⟨m, hm⟩ : ∃ m, ∀ᶠ j in (l : Filter ℕ), #(H j) = m := by
    have h2 : ∀ᶠ j in (l : Filter ℕ), ∃ m ∈ (Set.Iic headBound), #(H j) = m :=
      Eventually.of_forall fun j => ⟨_, hHc j, rfl⟩
    obtain ⟨m, -, hm⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic headBound)).1 h2
    exact ⟨m, hm⟩
  let e : ℕ → Fin m → ℕ := fun j i => if h : #(H j) = m then (H j).orderEmbOfFin h i else 0
  have he : ∀ j, #(H j) = m → Function.Injective (e j) ∧ univ.image (e j) = H j := by
    intro j hj
    have h2 : e j = (H j).orderEmbOfFin hj := by funext i; simp [e, hj]
    rw [h2]
    exact ⟨((H j).orderEmbOfFin hj).injective, by simp⟩
  -- limits
  have hbound : ∀ i, ∀ᶠ j in (l : Filter ℕ), x j (e j i) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    filter_upwards [hm, h1] with j hj h2
    have h3 : e j i ∈ R j := hHR j ((he j hj).2 ▸ mem_image_of_mem _ (mem_univ i))
    have h4 := single_le_sum (f := fun i => x j i ^ 2) (fun _ _ => sq_nonneg _) h3
    rw [h2] at h4
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h4)
  have hlim : ∀ i, ∃ c : ℝ, Tendsto (fun j => x j (e j i)) l (𝓝 c) := by
    intro i
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun j => x j (e j i)) (hbound i)
    exact ⟨c, hc⟩
  choose c hc using hlim
  -- keep the nonzero limits
  set I := univ.filter fun i => c i ≠ 0
  let g : Fin #I → Fin m := I.orderEmbOfFin rfl
  have hg : Function.Injective g := (I.orderEmbOfFin rfl).injective
  have hgI : univ.image g = I := by simp [g]
  have htail' : Tendsto (fun j => ∑ i ∈ R j \ univ.image fun i => e j (g i), x j i ^ 2) l (𝓝 0) := by
    have h2 : Tendsto (fun j => ∑ i ∈ R j \ H j, x j i ^ 2 + ∑ i ∈ Iᶜ, x j (e j i) ^ 2) l (𝓝 (0 + 0)) := by
      refine htail.add ?_
      have : Tendsto (fun j => ∑ i ∈ Iᶜ, x j (e j i) ^ 2) l (𝓝 (∑ i ∈ Iᶜ, c i ^ 2)) :=
        tendsto_finsetSum _ fun i _ => (hc i).pow 2
      rwa [sum_eq_zero fun i hi => by
        have : c i = 0 := by simpa [I] using hi
        rw [this]; ring] at this
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hm] with j hj
    obtain ⟨h3, h4⟩ := he j hj
    have h5 : R j \ univ.image (fun i => e j (g i)) = (R j \ H j) ∪ Iᶜ.image (e j) := by
      ext p
      simp only [Finset.mem_sdiff, mem_union, mem_image, mem_univ, true_and, mem_compl]
      constructor
      · rintro ⟨hp, hn⟩
        by_cases hpH : p ∈ H j
        · rw [← h4] at hpH
          obtain ⟨i, -, rfl⟩ := mem_image.1 hpH
          refine Or.inr ⟨i, fun hi => hn ?_, rfl⟩
          rw [← hgI] at hi
          obtain ⟨i', -, rfl⟩ := mem_image.1 hi
          exact ⟨i', rfl⟩
        · exact Or.inl ⟨hp, hpH⟩
      · rintro (⟨hp, hn⟩ | ⟨i, hi, rfl⟩)
        · refine ⟨hp, ?_⟩
          rintro ⟨i, rfl⟩
          exact hn (h4 ▸ mem_image_of_mem _ (mem_univ _))
        · refine ⟨hHR j (h4 ▸ mem_image_of_mem _ (mem_univ _)), ?_⟩
          rintro ⟨i', hi'⟩
          exact hi (h3 hi' ▸ hgI ▸ mem_image_of_mem _ (mem_univ _))
    rw [h5, sum_union, sum_image fun _ _ _ _ h => h3 h]
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp'
    exact (Finset.mem_sdiff.1 hp).2 (h4 ▸ mem_image_of_mem _ (mem_univ _))
  have hhead : Head l R x (fun j i => e j (g i)) fun i => c (g i) :=
    { mem := by
        filter_upwards [hm] with j hj i
        exact hHR j ((he j hj).2 ▸ mem_image_of_mem _ (mem_univ _))
      inj := by
        filter_upwards [hm] with j hj
        exact (he j hj).1.comp hg
      ne := fun i => by
        have : g i ∈ I := by rw [← hgI]; exact mem_image_of_mem g (mem_univ i)
        exact (mem_filter.1 this).2
      lim := fun i => hc _
      tail := htail' }
  refine ⟨#I, ?_, _, _, hhead⟩
  by_contra h0
  have h0 : #I = 0 := by omega
  have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) l (𝓝 0) := by
    refine htail'.congr' ?_
    filter_upwards [h1] with j hj
    have : IsEmpty (Fin #I) := by rw [h0]; exact Fin.isEmpty
    rw [univ_eq_empty, image_empty, sdiff_empty, hj]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

end NonnegativeSums
