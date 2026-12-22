import NonnegativeSums.Statement
import NonnegativeSums.Three
import NonnegativeSums.Two
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# The exact theorems
-/

namespace NonnegativeSums

open Finset Filter Topology Function

/-- The `k`-sets whose number of elements in `T` satisfies `G`. -/
def family {n : ℕ} (G : ℕ → Prop) [DecidablePred G] (T : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => G #(S ∩ T)

/-- A population on `Fin n` as a population on `range n`. -/
noncomputable def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then x ⟨i, h⟩ else 0

lemma sum_extend {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S.map Fin.valEmbedding, extend x i = ∑ i ∈ S, x i := by
  rw [sum_map]; exact sum_congr rfl fun i _ => by simp [extend]

lemma range_eq_map (n : ℕ) : range n = (univ : Finset (Fin n)).map Fin.valEmbedding := by
  ext i
  simp only [mem_range, Finset.mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩

lemma pr_extend {n k : ℕ} (x : Fin n → ℝ) :
    pr (range n) k (fun T => 0 ≤ ∑ i ∈ T, extend x i) = #(nonnegSets x k) / n.choose k := by
  classical
  unfold pr nonnegSets
  rw [card_range]
  congr 1
  rw [Nat.cast_inj]
  symm
  refine card_bij (fun S _ => S.map Fin.valEmbedding) (fun S hS => ?_)
    (fun S _ S' _ h => map_injective _ h) fun T hT => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_map]; exact (mem_powersetCard.1 h1).2⟩, ?_⟩
    · rw [range_eq_map]; exact map_subset_map.2 (subset_univ _)
    · change 0 ≤ ∑ i ∈ S.map Fin.valEmbedding, extend x i
      rwa [sum_extend]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    rw [range_eq_map] at h3
    obtain ⟨S, -, rfl⟩ := subset_map_iff.1 h3
    refine ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rwa [card_map] at h4⟩, ?_⟩, rfl⟩
    rwa [sum_extend] at h2

/-- From sequences to a finite threshold, for populations of total zero. -/
theorem finite_of_sequences {ρ : ℝ} (hρ : 0 < ρ) (t : ℕ) (G : ℕ → Prop) [DecidablePred G]
    (Side : ℕ → ℕ → Prop) (cnt : ℕ → ℕ → ℕ)
    (hseq : ∀ (l : Ultrafilter ℕ) (R : ℕ → Finset ℕ) (x : ℕ → ℕ → ℝ) (b : ℕ → ℕ),
      (∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i = 0) →
      (∀ᶠ j in (l : Filter ℕ), ∑ i ∈ R j, x j i ^ 2 = 1) →
      Tendsto (fun j => (#(R j) : ℝ)) l atTop →
      Tendsto (fun j => (b j : ℝ) / #(R j)) l (𝓝 (1 / ρ)) →
      (∀ᶠ j in (l : Filter ℕ), Side (b j) #(R j)) →
      (∀ᶠ j in (l : Filter ℕ), pr (R j) (b j) (fun T => 0 ≤ ∑ i ∈ T, x j i) ≤
        (cnt #(R j) (b j) : ℝ) / (#(R j)).choose (b j)) →
      ∀ᶠ j in (l : Filter ℕ), ∃ T ⊆ R j, #T = t ∧ ∀ S ⊆ R j, #S = b j →
        (0 ≤ ∑ i ∈ S, x j i ↔ G #(S ∩ T))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ k₀ : ℕ, ∀ k n : ℕ, k₀ ≤ k → Side k n → |(n : ℝ) - ρ * k| ≤ η * k →
      ∀ x : Fin n → ℝ, ∑ i, x i = 0 → x ≠ 0 → #(nonnegSets x k) ≤ cnt n k →
        ∃ T : Finset (Fin n), #T = t ∧ nonnegSets x k = family G T k := by
  classical
  by_contra hcon
  push Not at hcon
  have hj : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 1) := fun j => by positivity
  choose b n hb hside hclose x h0 hne hcount hbad using fun j : ℕ => hcon (1 / (j + 1)) (hj j) (by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]) (j + 1)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  -- scaled populations
  let s : ℕ → ℝ := fun j => Real.sqrt (∑ i, x j i ^ 2)
  have hs : ∀ j, 0 < s j := by
    intro j
    refine Real.sqrt_pos.2 ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne j)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by have : x j i ≠ 0 := hi; positivity⟩
  let y : ∀ j, Fin (n j) → ℝ := fun j i => x j i / s j
  have hysum : ∀ j (S : Finset (Fin (n j))), ∑ i ∈ S, y j i = (∑ i ∈ S, x j i) / s j := fun j S =>
    (sum_div _ _ _).symm
  have hsign : ∀ j (S : Finset (Fin (n j))), 0 ≤ ∑ i ∈ S, y j i ↔ 0 ≤ ∑ i ∈ S, x j i := by
    intro j S
    rw [hysum, div_nonneg_iff]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 (not_le.2 (hs j)),
      fun h => Or.inl ⟨h, (hs j).le⟩⟩
  have hynon : ∀ j, nonnegSets (y j) (b j) = nonnegSets (x j) (b j) := fun j =>
    filter_congr fun S _ => hsign j S
  have hbtop : Tendsto (fun j => (b j : ℝ)) l atTop := by
    refine Tendsto.mono_left ?_ hl
    exact tendsto_atTop_mono (fun j => by exact_mod_cast (Nat.le_succ j).trans (hb j)) tendsto_natCast_atTop_atTop
  have hb0 : ∀ j, (0 : ℝ) < b j := fun j => by exact_mod_cast lt_of_lt_of_le j.succ_pos (hb j)
  have hratio : Tendsto (fun j => (n j : ℝ) / b j) l (𝓝 ρ) := by
    refine Tendsto.mono_left ?_ hl
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    have : (n j : ℝ) / b j - ρ = (n j - ρ * b j) / b j := by have := (hb0 j).ne'; field_simp
    rw [this, abs_div, abs_of_pos (hb0 j), div_le_iff₀ (hb0 j)]
    exact hclose j
  have hntop : Tendsto (fun j => (n j : ℝ)) l atTop := by
    refine (hratio.pos_mul_atTop hρ hbtop).congr fun j => ?_
    have := (hb0 j).ne'; field_simp
  have hfin := hseq l (fun j => range (n j)) (fun j => extend (y j)) b
    (Eventually.of_forall fun j => by rw [range_eq_map, sum_extend, hysum, h0 j, zero_div])
    (Eventually.of_forall fun j => by
      have h2 : ∀ i ∈ range (n j), extend (y j) i ^ 2 = extend (fun i => y j i ^ 2) i := by
        intro i hi; simp [extend, mem_range.1 hi]
      rw [sum_congr rfl h2, range_eq_map, sum_extend]
      simp only [y, div_pow]
      rw [← sum_div, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), div_self]
      exact (Real.sqrt_pos.1 (hs j)).ne')
    (by simpa using hntop)
    (by
      have := hratio.inv₀ hρ.ne'
      rw [← one_div] at this
      refine this.congr fun j => ?_
      rw [card_range, inv_div])
    (Eventually.of_forall fun j => by rw [card_range]; exact hside j)
    (Eventually.of_forall fun j => by
      rw [pr_extend, card_range, hynon]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount j) (Nat.cast_nonneg _))
  obtain ⟨j, T, hT, hTc, hfam⟩ := hfin.exists
  rw [range_eq_map] at hT
  obtain ⟨T', -, rfl⟩ := subset_map_iff.1 hT
  rw [card_map] at hTc
  refine hbad j T' hTc ?_
  rw [← hynon]
  ext S
  simp only [nonnegSets, family, mem_filter]
  refine and_congr_right fun hS => ?_
  have h3 := hfam (S.map Fin.valEmbedding) (by rw [range_eq_map]; exact map_subset_map.2 (subset_univ _))
    (by rw [card_map]; exact (mem_powersetCard.1 hS).2)
  rwa [sum_extend, ← map_inter, card_map] at h3

/-- From total zero to nonnegative total. -/
theorem equality_cases {n k t c : ℕ} {G : ℕ → Prop} [DecidablePred G] (hn : 0 < n)
    (hcard : ∀ T : Finset (Fin n), #T = t → #(family G T k) = c) (hc : c < n.choose k)
    (hcore : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → x ≠ 0 → #(nonnegSets x k) ≤ c →
      ∃ T : Finset (Fin n), #T = t ∧ nonnegSets x k = family G T k)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    c ≤ #(nonnegSets x k) ∧ (#(nonnegSets x k) = c ↔
      ∃ T : Finset (Fin n), #T = t ∧ nonnegSets x k = family G T k) := by
  have key : #(nonnegSets x k) ≤ c → ∃ T : Finset (Fin n), #T = t ∧ nonnegSets x k = family G T k := by
    intro hle
    set μ := (∑ i, x i) / n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hμ : 0 ≤ μ := div_nonneg hx hn'.le
    let y : Fin n → ℝ := fun i => x i - μ
    have hsub : nonnegSets y k ⊆ nonnegSets x k := by
      intro S hS
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      refine mem_filter.2 ⟨h1, h2.trans (sum_le_sum fun i _ => by simp only [y]; linarith)⟩
    have hy0 : ∑ i, y i = 0 := by
      simp only [y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
      field_simp; ring
    have hyne : y ≠ 0 := by
      intro h
      have : nonnegSets y k = powersetCard k univ :=
        filter_true_of_mem fun S _ => by rw [h]; simp
      have h2 := card_le_card hsub
      rw [this, card_powersetCard, card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨T, hT, hfam⟩ := hcore y hy0 hyne ((card_le_card hsub).trans hle)
    refine ⟨T, hT, ?_⟩
    rw [← hfam]
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [hfam, hcard T hT]; exact hle
  refine ⟨?_, fun h => key h.le, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨T, hT, hfam⟩ := key hlt.le
    rw [hfam, hcard T hT] at hlt
    omega
  · rintro ⟨T, hT, hfam⟩
    rw [hfam, hcard T hT]

/-! ### Sizes of the families -/

lemma card_fixed {n k : ℕ} (T D : Finset (Fin n)) (hD : D ⊆ T) (hk : #D ≤ k) :
    #{S ∈ powersetCard k (univ : Finset (Fin n)) | S ∩ T = D} = (n - #T).choose (k - #D) := by
  have h := card_pattern (subset_univ T) hD hk fun _ => True
  simp only [and_true, filter_true] at h
  rw [h, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]

lemma card_none {n k : ℕ} (T : Finset (Fin n)) : #(family (· = 0) T k) = (n - #T).choose k := by
  have h := card_fixed T ∅ (empty_subset _) (Nat.zero_le k)
  rw [card_empty, Nat.sub_zero] at h
  rw [← h]
  simp [family, card_eq_zero]

lemma card_all {n k : ℕ} (T : Finset (Fin n)) (hk : #T ≤ k) :
    #(family (· = #T) T k) = (n - #T).choose (k - #T) := by
  rw [← card_fixed T T subset_rfl hk]
  unfold family
  congr 1
  refine filter_congr fun S _ => ?_
  exact ⟨fun h => eq_of_subset_of_card_le inter_subset_right h.ge, fun h => by rw [h]⟩

lemma card_two_of_three {n k : ℕ} (T : Finset (Fin n)) (hT : #T = 3) (hk : 3 ≤ k) :
    #(family (2 ≤ ·) T k) = 3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3) := by
  have h1 : #(family (2 ≤ ·) T k) = ∑ D ∈ T.powerset.filter (fun D => 2 ≤ #D),
      #{S ∈ powersetCard k (univ : Finset (Fin n)) | S ∩ T = D} := by
    unfold family
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ T) (t := T.powerset.filter fun D => 2 ≤ #D)]
    · refine sum_congr rfl fun D hD => ?_
      congr 1
      ext S
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact (mem_filter.1 hD).2⟩, h2⟩
    · intro S hS
      exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, (mem_filter.1 (mem_coe.1 hS)).2⟩)
  have hsplit : T.powerset.filter (fun D => 2 ≤ #D) = powersetCard 2 T ∪ powersetCard 3 T := by
    ext D
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      have := card_le_card h1
      rcases (by omega : #D = 2 ∨ #D = 3) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hdis : Disjoint (powersetCard 2 T) (powersetCard 3 T) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    have := (mem_powersetCard.1 h1).2
    have := (mem_powersetCard.1 h2).2
    omega
  have hs : ∀ d ≤ 3, ∑ D ∈ powersetCard d T, #{S ∈ powersetCard k (univ : Finset (Fin n)) | S ∩ T = D} =
      Nat.choose 3 d * (n - 3).choose (k - d) := by
    intro d hd
    rw [sum_congr rfl fun D hD => by
      rw [card_fixed T D (mem_powersetCard.1 hD).1 (by rw [(mem_powersetCard.1 hD).2]; omega),
        (mem_powersetCard.1 hD).2, hT], sum_const, card_powersetCard, hT, smul_eq_mul]
  rw [h1, hsplit, sum_union hdis, hs 2 (by norm_num), hs 3 le_rfl]
  norm_num [Nat.choose]

end NonnegativeSums
