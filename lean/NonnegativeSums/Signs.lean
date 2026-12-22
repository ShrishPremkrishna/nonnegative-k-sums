import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic

/-!
# Random signs rarely land in a short window

If the truncated energy `∑ min (d i ^ 2) (w ^ 2)` is a large multiple of `w ^ 2`, then `∑ ± d i` lies in
`[-w, w]` for at most one choice of signs in twenty.
-/

namespace NonnegativeSums

open Finset Real

/-- The sum with the signs given by a set: plus inside, minus outside. -/
def signed {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ i, if i ∈ A then d i else -d i

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma prod_le_one_of_le {x y : ℝ} (h1 : x ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul h1 h3 h2 zero_le_one).trans (one_mul 1).le

lemma signed_symmDiff (d : ι → ℝ) (A B : Finset ι) :
    signed d (symmDiff A B) = signed (fun i => if i ∈ B then -d i else d i) A := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [mem_symmDiff, hA, hB]

/-- Signs of the numbers do not matter. -/
lemma card_signed_abs (d : ι → ℝ) (Q : ℝ → Prop) [DecidablePred Q] :
    #{A : Finset ι | Q (signed d A)} = #{A : Finset ι | Q (signed (fun i => |d i|) A)} := by
  let B : Finset ι := univ.filter fun i => d i < 0
  refine card_bij (fun A _ => symmDiff A B) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    rw [signed_symmDiff]
    convert hA using 3 with i
    by_cases h : d i < 0
    · simp [B, h, abs_of_neg h]
    · simp [B, h, abs_of_nonneg (not_lt.1 h)]
  · intro A _ A' _ h
    simpa using congrArg (fun C => symmDiff C B) h
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    refine ⟨symmDiff A B, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [signed_symmDiff]
    convert hA using 3 with i
    by_cases h : d i < 0
    · simp [B, h, abs_of_neg h]
    · simp [B, h, abs_of_nonneg (not_lt.1 h)]

lemma signed_insert (d : ι → ℝ) {A : Finset ι} {i : ι} (hi : i ∉ A) :
    signed d (insert i A) = signed d A + 2 * d i := by
  unfold signed
  rw [← add_sum_erase univ (fun j => if j ∈ insert i A then d j else -d j) (mem_univ i),
    ← add_sum_erase univ (fun j => if j ∈ A then d j else -d j) (mem_univ i)]
  have : ∀ j ∈ univ.erase i, (if j ∈ insert i A then d j else -d j) = if j ∈ A then d j else -d j := by
    intro j hj
    simp [mem_insert, ne_of_mem_erase hj]
  rw [sum_congr rfl this]
  simp [hi]; ring

lemma signed_mono {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {A B : Finset ι} (h : A ⊆ B) :
    signed d A ≤ signed d B := by
  refine sum_le_sum fun i _ => ?_
  by_cases hA : i ∈ A
  · simp [hA, h hA]
  · by_cases hB : i ∈ B <;> simp [hA, hB]
    linarith [hd i]

/-- Many large numbers: Sperner's theorem, applied for each choice of the other signs. -/
lemma card_window_large (d : ι → ℝ) (hd0 : ∀ i, 0 ≤ d i) {w : ℝ} (L : Finset ι) (hL : ∀ i ∈ L, w < d i) :
    #{A : Finset ι | |signed d A| ≤ w} ≤
      2 ^ (Fintype.card ι - #L) * (#L).choose (#L / 2) := by
  have hmaps : ∀ A ∈ univ.filter fun A : Finset ι => |signed d A| ≤ w, A \ L ∈ Lᶜ.powerset := by
    intro A _
    exact mem_powerset.2 fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
  refine (card_le_mul_card_image_of_maps_to hmaps ((#L).choose (#L / 2)) ?_).trans
    (le_of_eq (by rw [card_powerset, card_compl, mul_comm]))
  intro B _
  have hinj : Set.InjOn (fun A : Finset ι => A.subtype (· ∈ L))
      ((univ.filter fun A : Finset ι => |signed d A| ≤ w).filter fun A => A \ L = B) := by
    intro A hA A' hA' h
    have h1 := (mem_filter.1 hA).2
    have h2 := (mem_filter.1 hA').2
    ext i
    by_cases hi : i ∈ L
    · have := Finset.ext_iff.1 h ⟨i, hi⟩
      simpa using this
    · have := Finset.ext_iff.1 (h1.trans h2.symm) i
      simpa [hi] using this
  rw [← card_image_of_injOn hinj]
  have := IsAntichain.sperner (α := L) (𝒜 := (((univ.filter fun A : Finset ι => |signed d A| ≤ w).filter
    fun A => A \ L = B).image fun A : Finset ι => A.subtype (· ∈ L))) ?_
  · simpa using this
  · intro X hX Y hY hne hXY
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    obtain ⟨A', hA', rfl⟩ := mem_image.1 (mem_coe.1 hY)
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    obtain ⟨hA1', hA2'⟩ := mem_filter.1 hA'
    have hsub : A ⊆ A' := by
      intro i hi
      by_cases hiL : i ∈ L
      · have : (⟨i, hiL⟩ : L) ∈ A.subtype (· ∈ L) := by simpa using hi
        simpa using hXY this
      · have : i ∈ A \ L := mem_sdiff.2 ⟨hi, hiL⟩
        rw [hA2, ← hA2'] at this
        exact (mem_sdiff.1 this).1
    obtain ⟨⟨i, hiL⟩, hiB, hiA⟩ := exists_of_ssubset (hXY.ssubset_of_ne hne)
    have hiA' : i ∉ A := by simpa using hiA
    have hiB' : i ∈ A' := by simpa using hiB
    have h1 := signed_mono hd0 (insert_subset hiB' hsub)
    rw [signed_insert d hiA'] at h1
    have h2 := hL i hiL
    have h3 := abs_le.1 (mem_filter.1 hA1).2
    have h4 := abs_le.1 (mem_filter.1 hA1').2
    linarith [h3.1, h4.2]

lemma sum_cos_signed (d : ι → ℝ) :
    ∑ A : Finset ι, cos (signed d A) = 2 ^ Fintype.card ι * ∏ i, cos (d i) := by
  have key : ∀ s : Finset ι, ∀ y : ℝ,
      ∑ A ∈ s.powerset, cos (y + ∑ i ∈ s, if i ∈ A then d i else -d i) =
        2 ^ #s * (cos y * ∏ i ∈ s, cos (d i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | insert i s hi ih =>
      intro y
      rw [sum_powerset_insert hi]
      have e1 : ∀ A ∈ s.powerset, (∑ j ∈ insert i s, if j ∈ A then d j else -d j) =
          -d i + ∑ j ∈ s, if j ∈ A then d j else -d j := by
        intro A hA
        have : i ∉ A := fun h => hi (mem_powerset.1 hA h)
        rw [sum_insert hi]; simp [this]
      have e2 : ∀ A ∈ s.powerset, (∑ j ∈ insert i s, if j ∈ insert i A then d j else -d j) =
          d i + ∑ j ∈ s, if j ∈ A then d j else -d j := by
        intro A _
        rw [sum_insert hi]
        congr 1
        · simp
        · refine sum_congr rfl fun j hj => ?_
          have : j ≠ i := fun h => hi (h ▸ hj)
          simp [this]
      have E1 : ∑ A ∈ s.powerset, cos (y + ∑ j ∈ insert i s, if j ∈ A then d j else -d j) =
          ∑ A ∈ s.powerset, cos (y + -d i + ∑ j ∈ s, if j ∈ A then d j else -d j) :=
        sum_congr rfl fun A hA => by rw [e1 A hA, ← add_assoc]
      have E2 : ∑ A ∈ s.powerset, cos (y + ∑ j ∈ insert i s, if j ∈ insert i A then d j else -d j) =
          ∑ A ∈ s.powerset, cos (y + d i + ∑ j ∈ s, if j ∈ A then d j else -d j) :=
        sum_congr rfl fun A hA => by rw [e2 A hA, ← add_assoc]
      rw [E1, E2, ih, ih, card_insert_of_notMem hi,
        prod_insert hi, cos_add, cos_add, cos_neg, sin_neg, pow_succ]
      ring
  have := key univ 0
  simpa [signed] using this

lemma abs_cos_le (t : ℝ) : |cos t| ≤ exp (-(sin t ^ 2 / 2)) := by
  have h1 : cos t ^ 2 ≤ exp (-sin t ^ 2) := by
    have := add_one_le_exp (-sin t ^ 2)
    have := sin_sq_add_cos_sq t
    linarith
  have h2 : exp (-sin t ^ 2) = exp (-(sin t ^ 2 / 2)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2] at h1
  exact abs_le_of_sq_le_sq h1 (exp_pos _).le

/-- The Fejér sum is nonnegative, and at least `n ^ 2 / 2` on the unit interval. -/
lemma fejer_nonneg (n : ℕ) (u : ℝ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, cos (((i : ℝ) - j) / n * u) := by
  have : ∑ i ∈ range n, ∑ j ∈ range n, cos (((i : ℝ) - j) / n * u) =
      (∑ i ∈ range n, cos ((i : ℝ) / n * u)) ^ 2 + (∑ i ∈ range n, sin ((i : ℝ) / n * u)) ^ 2 := by
    simp only [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← cos_sub]; congr 1; ring
  rw [this]; positivity

lemma fejer_large {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : |u| ≤ 1) :
    (n : ℝ) ^ 2 / 2 ≤ ∑ i ∈ range n, ∑ j ∈ range n, cos (((i : ℝ) - j) / n * u) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∀ i ∈ range n, ∀ j ∈ range n, (1 / 2 : ℝ) ≤ cos (((i : ℝ) - j) / n * u) := by
    intro i hi j hj
    have hi : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hi).le
    have hj : (j : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hj).le
    have h1 : |((i : ℝ) - j) / n * u| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos hn']
      refine prod_le_one_of_le (div_le_one_of_le₀ (abs_le.2 ⟨?_, ?_⟩) hn'.le) (abs_nonneg _) hu
      · have := Nat.cast_nonneg (α := ℝ) i; linarith
      · have := Nat.cast_nonneg (α := ℝ) j; linarith
    have h2 := one_sub_sq_div_two_le_cos (x := ((i : ℝ) - j) / n * u)
    have h3 := (sq_le_one_iff_abs_le_one _).2 h1
    linarith
  calc (n : ℝ) ^ 2 / 2 = ∑ i ∈ range n, ∑ j ∈ range n, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun i hi => sum_le_sum fun j hj => this i hi j hj

lemma fejer_diag (n : ℕ) (N c : ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, N * ((if i = j then (1 : ℝ) else 0) + c) = N * (n + n ^ 2 * c) := by
  have : ∀ i ∈ range n, ∑ j ∈ range n, N * ((if i = j then (1 : ℝ) else 0) + c) = N * (1 + n * c) := by
    intro i hi
    rw [← mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left hi]; simp
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]; ring

/-- Many small numbers: a finite Fejér sum. The other numbers do no harm. -/
lemma card_window_small (d : ι → ℝ) (L : Finset ι) (hd : ∀ i ∈ L, |d i| ≤ 1)
    (hM : 1000000 ≤ ∑ i ∈ L, d i ^ 2) :
    (#{A : Finset ι | |signed d A| ≤ 1} : ℝ) ≤ 1 / 20 * 2 ^ Fintype.card ι := by
  set N : ℝ := 2 ^ Fintype.card ι
  have hN : 0 < N := by positivity
  let F : ℝ → ℝ := fun u => ∑ i ∈ range 100, ∑ j ∈ range 100, cos (((i : ℝ) - j) / (100 : ℕ) * u)
  have h1 : (#{A : Finset ι | |signed d A| ≤ 1} : ℝ) * 5000 ≤ ∑ A : Finset ι, F (signed d A) := by
    calc (#{A : Finset ι | |signed d A| ≤ 1} : ℝ) * 5000 =
          ∑ A ∈ univ.filter fun A : Finset ι => |signed d A| ≤ 1, (5000 : ℝ) := by simp
      _ ≤ ∑ A ∈ univ.filter fun A : Finset ι => |signed d A| ≤ 1, F (signed d A) :=
          sum_le_sum fun A hA => by
            have := fejer_large (n := 100) (by norm_num) (mem_filter.1 hA).2
            norm_num at this ⊢
            simpa [F] using this
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => fejer_nonneg 100 _
  have h2 : ∑ A : Finset ι, F (signed d A) =
      ∑ i ∈ range 100, ∑ j ∈ range 100, N * ∏ p, cos (((i : ℝ) - j) / (100 : ℕ) * d p) := by
    simp only [F]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_cos_signed]
    refine sum_congr rfl fun A _ => ?_
    congr 1
    simp only [signed, mul_sum, mul_ite, mul_neg]
  have h3 : ∀ i ∈ range 100, ∀ j ∈ range 100, N * ∏ p, cos (((i : ℝ) - j) / (100 : ℕ) * d p) ≤
      N * ((if i = j then 1 else 0) + 1 / 100) := by
    intro i hi j hj
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    by_cases hij : i = j
    · subst hij; simp
    rw [ite_eq_right hij, zero_add]
    set θ := ((i : ℝ) - j) / (100 : ℕ)
    have hθ : 1 / 10000 ≤ θ ^ 2 := by
      have : (1 : ℝ) ≤ ((i : ℝ) - j) ^ 2 := by
        have h : (1 : ℤ) ≤ ((i : ℤ) - j) ^ 2 := by
          have : ((i : ℤ) - j) ≠ 0 := by omega
          have := sq_pos_of_ne_zero this
          omega
        exact_mod_cast h
      simp only [θ, div_pow]; push_cast; linarith
    have hθ1 : |θ| ≤ 1 := by
      have hi : (i : ℝ) ≤ 100 := by exact_mod_cast (mem_range.1 hi).le
      have hj : (j : ℝ) ≤ 100 := by exact_mod_cast (mem_range.1 hj).le
      have h1 := Nat.cast_nonneg (α := ℝ) i
      have h2 := Nat.cast_nonneg (α := ℝ) j
      rw [abs_le]
      constructor
      · simp only [θ]; push_cast; linarith
      · simp only [θ]; push_cast; linarith
    calc ∏ p, cos (θ * d p) ≤ ∏ p, |cos (θ * d p)| := by
          rw [← abs_prod]; exact le_abs_self _
      _ ≤ ∏ p, if p ∈ L then exp (-(θ ^ 2 * d p ^ 2 / 8)) else 1 := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
          split_ifs with hp
          · refine (abs_cos_le _).trans (exp_le_exp.2 ?_)
            have h1 : |θ * d p| ≤ 1 := by
              rw [abs_mul]; exact prod_le_one_of_le hθ1 (abs_nonneg _) (hd p hp)
            have h2 : (θ * d p) ^ 2 / 4 ≤ sin (θ * d p) ^ 2 := by
              have h3 : |θ * d p| / 2 ≤ sin |θ * d p| := by
                have h4 := mul_le_sin (abs_nonneg (θ * d p)) (h1.trans (by linarith [pi_gt_three]))
                refine le_trans ?_ h4
                rw [div_eq_inv_mul]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) pi_pos]
                linarith [pi_le_four]
              have h5 : sin |θ * d p| ^ 2 = sin (θ * d p) ^ 2 := by
                rcases abs_choice (θ * d p) with h | h <;> rw [h]
                rw [sin_neg]; ring
              rw [← h5, ← sq_abs (θ * d p)]
              nlinarith [abs_nonneg (θ * d p)]
            nlinarith
          · exact abs_cos_le_one _
      _ = exp (-(θ ^ 2 / 8 * ∑ p ∈ L, d p ^ 2)) := by
          rw [prod_ite_mem, univ_inter, ← exp_sum, mul_sum, ← sum_neg_distrib]
          congr 1
          exact sum_congr rfl fun p _ => by ring
      _ ≤ exp (-(12 : ℝ)) := by
          refine exp_le_exp.2 ?_
          nlinarith
      _ ≤ 1 / 100 := by
          rw [exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have h1 : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
          have h2 : exp (12 : ℝ) = exp 1 ^ 12 := by rw [← exp_natCast_mul]; norm_num
          rw [h2]
          calc (100 : ℝ) ≤ 2 ^ 12 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 _
  have h4 : ∑ i ∈ range 100, ∑ j ∈ range 100, N * ((if i = j then (1 : ℝ) else 0) + 1 / 100) =
      N * 200 := by
    rw [fejer_diag]; push_cast; ring
  rw [h2] at h1
  have h5 := h1.trans ((sum_le_sum fun i hi => sum_le_sum fun j hj => h3 i hi j hj).trans h4.le)
  linarith

/-- The number of subsets of size 128 of a set with 256 elements. -/
lemma choose_mid : ∃ c : ℕ, Nat.choose 256 (256 / 2) = c ∧ (c : ℝ) ≤ 1 / 20 * 2 ^ 256 := by
  have h : 20 * (Nat.descFactorial 256 128 / Nat.factorial 128) ≤ 2 ^ 256 := by decide +kernel
  refine ⟨_, Nat.choose_eq_descFactorial_div_factorial 256 (256 / 2), ?_⟩
  have h' : ((20 * (Nat.descFactorial 256 128 / Nat.factorial 128) : ℕ) : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) :=
    Nat.cast_le.2 h
  rw [Nat.cast_mul, Nat.cast_pow] at h'
  generalize ((Nat.descFactorial 256 128 / Nat.factorial 128 : ℕ) : ℝ) = c at h' ⊢
  push_cast at h'
  linarith

/-- The threshold for the truncated energy. -/
def signC : ℝ := 1000256

theorem card_window (d : ι → ℝ) {w : ℝ} (hw : 0 < w) (h : signC * w ^ 2 ≤ ∑ i, min (d i ^ 2) (w ^ 2)) :
    (#{A : Finset ι | |signed d A| ≤ w} : ℝ) ≤ 1 / 20 * 2 ^ Fintype.card ι := by
  set L := univ.filter fun i => w < |d i|
  by_cases hL : 256 ≤ #L
  · obtain ⟨L', hL', hc⟩ := exists_subset_card_eq hL
    have h1 := card_window_large (fun i => |d i|) (fun i => abs_nonneg _) (w := w) L'
      fun i hi => (mem_filter.1 (hL' hi)).2
    rw [hc] at h1
    rw [card_signed_abs d fun t => |t| ≤ w]
    have h2 : 256 ≤ Fintype.card ι := hc ▸ card_le_univ L'
    obtain ⟨c, hc1, hc2⟩ := choose_mid
    rw [hc1] at h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
    rw [hm, Nat.add_sub_cancel_left] at h1
    rw [hm, pow_add]
    have h3 : (#{A : Finset ι | |signed (fun i => |d i|) A| ≤ w} : ℝ) ≤ 2 ^ m * c := by
      exact_mod_cast h1
    refine h3.trans ((mul_le_mul_of_nonneg_left hc2 (by positivity)).trans (le_of_eq ?_))
    rw [mul_comm ((2 : ℝ) ^ m), mul_assoc]
  · have hs : ∀ A : Finset ι, signed (fun i => d i / w) A = signed d A / w := by
      intro A
      simp only [signed, sum_div]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    have h1 := card_window_small (fun i => d i / w) Lᶜ (fun i hi => by
      have : |d i| ≤ w := by simpa [L] using hi
      rw [abs_div, abs_of_pos hw]; exact div_le_one_of_le₀ this hw.le) (by
      have e1 : ∑ i, min (d i ^ 2) (w ^ 2) ≤ #L * w ^ 2 + ∑ i ∈ Lᶜ, d i ^ 2 := by
        rw [← sum_add_sum_compl L]
        refine add_le_add ?_ (sum_le_sum fun i _ => min_le_left _ _)
        exact (sum_le_card_nsmul _ _ _ fun i _ => min_le_right _ _).trans (by rw [nsmul_eq_mul])
      have e2 : (#L : ℝ) ≤ 256 := by exact_mod_cast (not_le.1 hL).le
      have hw2 : 0 < w ^ 2 := by positivity
      simp only [div_pow, ← sum_div]
      rw [le_div_iff₀ hw2]
      unfold signC at h
      nlinarith)
    simp only [hs, abs_div, abs_of_pos hw, div_le_one hw] at h1
    exact h1

end

end NonnegativeSums
