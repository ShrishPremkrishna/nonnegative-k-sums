import NonnegativeSums.Sampling
import NonnegativeSums.Signs
import Mathlib.Logic.Equiv.Fintype

/-!
# Two disjoint random sets rarely have nearly equal sums

Pair the elements of the two sets at random and swap inside the pairs at random. If the sums are nearly
equal with probability more than one tenth, all but boundedly many of the numbers are close together.
-/

namespace NonnegativeSums

open Finset Function

/-! ### Random embeddings -/

section Embeddings

variable {J M X : Type} [Fintype J] [Fintype M] [Fintype X] [DecidableEq J] [DecidableEq M]
  [DecidableEq X]

/-- The average over all embeddings of `M` in `X`. -/
noncomputable def avg (φ : (M ↪ X) → ℝ) : ℝ := (∑ e, φ e) / Fintype.card (M ↪ X)

omit [Fintype J] [DecidableEq J] [DecidableEq X] in
lemma exists_perm [Finite J] (e e' : J ↪ X) : ∃ π : Equiv.Perm X, ∀ j, π (e j) = e' j := by
  classical
  let f : {x // x ∈ Set.range e} ≃ {x // x ∈ Set.range e'} :=
    (Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective e' e'.injective)
  refine ⟨f.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f (e j) ⟨j, rfl⟩]
  have : (⟨e j, ⟨j, rfl⟩⟩ : {x // x ∈ Set.range e}) = Equiv.ofInjective e e.injective j := rfl
  simp only [f, Equiv.trans_apply]
  rw [this, Equiv.symm_apply_apply]; rfl

omit [DecidableEq M] in
/-- If the permutations of `X` act transitively on `Y`, the image of a random embedding under an
equivariant map to `Y` is uniform. -/
lemma avg_equivariant {Y : Type} [Fintype Y] (act : Equiv.Perm X → Y ≃ Y)
    (hmul : ∀ π τ y, act (π * τ) y = act π (act τ y)) (htrans : ∀ y y', ∃ π, act π y = y')
    (θ : (M ↪ X) → Y) (hθ : ∀ e (π : Equiv.Perm X), θ (e.trans π.toEmbedding) = act π (θ e))
    [Nonempty (M ↪ X)] (φ : Y → ℝ) : avg (fun e => φ (θ e)) = (∑ y, φ y) / Fintype.card Y := by
  set P : ℝ := ((Fintype.card (Equiv.Perm X) : ℕ) : ℝ)
  have hP : 0 < P := by simp only [P]; exact_mod_cast Fintype.card_pos
  have hconst : ∀ y₁ y₂ : Y, ∑ π, φ (act π y₁) = ∑ π, φ (act π y₂) := by
    intro y₁ y₂
    obtain ⟨τ, hτ⟩ := htrans y₁ y₂
    refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π => ?_).symm
    rw [← hτ, ← hmul]; rfl
  obtain ⟨e₀⟩ := ‹Nonempty (M ↪ X)›
  have hY : (0 : ℝ) < Fintype.card Y := by
    have : Nonempty Y := ⟨θ e₀⟩
    exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card (M ↪ X) := by
    have : Nonempty (M ↪ X) := ⟨e₀⟩
    exact_mod_cast Fintype.card_pos
  set c := ∑ π, φ (act π (θ e₀))
  have h1 : (Fintype.card Y : ℝ) * c = P * ∑ y, φ y := by
    calc (Fintype.card Y : ℝ) * c = ∑ y, ∑ π, φ (act π y) := by
          rw [sum_congr rfl fun y _ => hconst y (θ e₀), sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ π, ∑ y, φ (act π y) := sum_comm
      _ = ∑ _π : Equiv.Perm X, ∑ y, φ y :=
          sum_congr rfl fun π _ => Fintype.sum_equiv (act π) _ _ fun _ => rfl
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card (M ↪ X) : ℝ) * c = P * ∑ e : M ↪ X, φ (θ e) := by
    calc (Fintype.card (M ↪ X) : ℝ) * c = ∑ e : M ↪ X, ∑ π, φ (act π (θ e)) := by
          rw [sum_congr rfl fun e _ => hconst (θ e) (θ e₀), sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ π : Equiv.Perm X, ∑ e : M ↪ X, φ (θ (e.trans π.toEmbedding)) := by
          rw [sum_comm]; simp_rw [hθ]
      _ = ∑ _π : Equiv.Perm X, ∑ e : M ↪ X, φ (θ e) :=
          sum_congr rfl fun π _ =>
            Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl M) π) _ _ fun e => by congr 1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  unfold avg
  rw [div_eq_div_iff hM.ne' hY.ne']
  apply mul_left_cancel₀ hP.ne'
  linear_combination (-(Fintype.card Y : ℝ)) * h2 + (Fintype.card (M ↪ X) : ℝ) * h1

omit [DecidableEq J] [DecidableEq M] in
/-- The restriction of a random embedding is a random embedding. -/
lemma avg_restrict (t : J ↪ M) [Nonempty (M ↪ X)] (ψ : (J ↪ X) → ℝ) :
    avg (fun e : M ↪ X => ψ (t.trans e)) = avg ψ :=
  avg_equivariant (Y := J ↪ X) (fun π => Equiv.embeddingCongr (Equiv.refl J) π)
    (fun _ _ _ => by ext; rfl)
    (fun e e' => by
      obtain ⟨π, hπ⟩ := exists_perm e e'
      exact ⟨π, by ext j; exact hπ j⟩)
    (fun e => t.trans e) (fun _ _ => by ext; rfl) ψ

open Classical in
omit [DecidableEq M] in
/-- The image of a fixed set under a random embedding is a random set. -/
lemma avg_image (B : Finset M) [Nonempty (M ↪ X)] (Q : Finset X → Prop) :
    avg (fun e : M ↪ X => if Q (B.map e) then (1 : ℝ) else 0) = pr univ (#B) Q := by
  let Y := {T : Finset X // #T = #B}
  let act : Equiv.Perm X → Y ≃ Y := fun π =>
    { toFun := fun T => ⟨T.1.map π.toEmbedding, by rw [card_map, T.2]⟩
      invFun := fun T => ⟨T.1.map π.symm.toEmbedding, by rw [card_map, T.2]⟩
      left_inv := fun T => Subtype.ext (by ext x; simp)
      right_inv := fun T => Subtype.ext (by ext x; simp) }
  have h := avg_equivariant (M := M) (X := X) (Y := Y) act
    (fun π τ T => Subtype.ext (by
      change T.1.map _ = (T.1.map _).map _
      rw [Finset.map_map]; rfl))
    (fun T T' => by
      obtain ⟨π, hπ⟩ := exists_perm
        ((T.1.equivFinOfCardEq T.2).symm.toEmbedding.trans (Embedding.subtype _))
        ((T'.1.equivFinOfCardEq T'.2).symm.toEmbedding.trans (Embedding.subtype _))
      refine ⟨π, Subtype.ext (eq_of_subset_of_card_le ?_ (by simp [act, T.2, T'.2]))⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      have h1 := hπ (T.1.equivFinOfCardEq T.2 ⟨y, hy⟩)
      simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
        Embedding.subtype_apply] at h1
      rw [Equiv.coe_toEmbedding, h1]
      exact Subtype.property _)
    (fun e => ⟨B.map e, card_map _⟩) (fun e π => Subtype.ext (by simp [act, map_map]))
    fun T => if Q T.1 then 1 else 0
  refine h.trans ?_
  have hc : Fintype.card Y = (#(univ : Finset X)).choose #B := by
    rw [Fintype.card_subtype, ← card_powersetCard]
    congr 1; ext T; simp [mem_powersetCard]
  unfold pr
  rw [hc]
  congr 1
  rw [sum_boole, Nat.cast_inj]
  refine card_bij (fun T _ => T.1) (fun T hT => ?_) (fun T _ T' _ h => Subtype.ext h) fun T hT => ?_
  · rw [mem_filter] at hT ⊢
    exact ⟨mem_powersetCard.2 ⟨subset_univ _, T.2⟩, hT.2⟩
  · rw [mem_filter] at hT
    exact ⟨⟨T, (mem_powersetCard.1 hT.1).2⟩, mem_filter.2 ⟨mem_univ _, hT.2⟩, rfl⟩

omit [DecidableEq M] [DecidableEq X] in
lemma avg_add (φ ψ : (M ↪ X) → ℝ) : avg (fun e => φ e + ψ e) = avg φ + avg ψ := by
  unfold avg; rw [sum_add_distrib, add_div]

omit [DecidableEq M] [DecidableEq X] in
lemma avg_mono {φ ψ : (M ↪ X) → ℝ} (h : ∀ e, φ e ≤ ψ e) : avg φ ≤ avg ψ :=
  div_le_div_of_nonneg_right (sum_le_sum fun e _ => h e) (Nat.cast_nonneg _)

omit [DecidableEq M] [DecidableEq X] in
lemma avg_sum {ι : Type*} (s : Finset ι) (φ : ι → (M ↪ X) → ℝ) :
    avg (fun e => ∑ i ∈ s, φ i e) = ∑ i ∈ s, avg (φ i) := by
  unfold avg; rw [sum_comm, sum_div]

omit [DecidableEq M] [DecidableEq X] in
lemma avg_mul (c : ℝ) (φ : (M ↪ X) → ℝ) : avg (fun e => c * φ e) = c * avg φ := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

omit [DecidableEq M] [DecidableEq X] in
lemma avg_const [Nonempty (M ↪ X)] (c : ℝ) : avg (fun _ : M ↪ X => c) = c := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

end Embeddings

/-! ### The energy of a random pairing -/

section Energy

variable {X : Type} [Fintype X] [DecidableEq X] {a : ℕ}

/-- The truncated squared difference. -/
noncomputable def gapSq (x : X → ℝ) (w : ℝ) (p q : X) : ℝ := min ((x p - x q) ^ 2) (w ^ 2)

/-- The truncated energy of a population. -/
noncomputable def energy (x : X → ℝ) (w : ℝ) : ℝ := ∑ p, ∑ q, gapSq x w p q

/-- The energy of the pairs in a pairing. -/
noncomputable def pairEnergy (x : X → ℝ) (w : ℝ) (e : Fin a × Bool ↪ X) : ℝ :=
  ∑ i, gapSq x w (e (i, true)) (e (i, false))

omit [Fintype X] [DecidableEq X] in
lemma gapSq_nonneg (x : X → ℝ) (w : ℝ) (p q : X) : 0 ≤ gapSq x w p q := le_min (sq_nonneg _) (sq_nonneg _)

omit [Fintype X] [DecidableEq X] in
lemma gapSq_le (x : X → ℝ) (w : ℝ) (p q : X) : gapSq x w p q ≤ w ^ 2 := min_le_right _ _

omit [Fintype X] [DecidableEq X] in
lemma gapSq_self (x : X → ℝ) (w : ℝ) (p : X) : gapSq x w p p = 0 := by
  simp [gapSq, sq_nonneg]

lemma sum_pair_embedding (x : X → ℝ) (w : ℝ) :
    ∑ e : Bool ↪ X, gapSq x w (e true) (e false) = energy x w := by
  unfold energy
  rw [← Fintype.sum_prod_type']
  refine sum_of_injOn (fun e : Bool ↪ X => (e true, e false)) (fun e _ e' _ h => ?_)
    (fun _ _ => mem_coe.2 (mem_univ _)) (fun p _ hp => ?_) fun e _ => rfl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext b; cases b; exacts [h2, h1]
  · by_cases hpq : p.1 = p.2
    · rw [hpq, gapSq_self]
    · refine absurd ⟨⟨fun b => if b then p.1 else p.2, fun b b' h => ?_⟩, mem_coe.2 (mem_univ _), ?_⟩ hp
      · cases b <;> cases b' <;> simp_all
      · exact Prod.ext rfl rfl

lemma sum_two_pairs_le (x : X → ℝ) (w : ℝ) :
    ∑ e : Bool × Bool ↪ X, gapSq x w (e (true, true)) (e (true, false)) *
      gapSq x w (e (false, true)) (e (false, false)) ≤ energy x w ^ 2 := by
  have h1 : energy x w ^ 2 = ∑ p : (X × X) × (X × X), gapSq x w p.1.1 p.1.2 * gapSq x w p.2.1 p.2.2 := by
    unfold energy
    rw [← Fintype.sum_prod_type', sq, sum_mul_sum, ← Fintype.sum_prod_type']
  rw [h1]
  let θ : (Bool × Bool ↪ X) → (X × X) × (X × X) := fun e =>
    ((e (true, true), e (true, false)), (e (false, true), e (false, false)))
  have hθ : Injective θ := by
    intro e e' h
    simp only [θ, Prod.mk.injEq] at h
    ext ⟨b, c⟩
    cases b <;> cases c
    exacts [h.2.2, h.2.1, h.1.2, h.1.1]
  calc _ = ∑ p ∈ univ.image θ, gapSq x w p.1.1 p.1.2 * gapSq x w p.2.1 p.2.2 := by
        rw [sum_image fun _ _ _ _ h => hθ h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
        mul_nonneg (gapSq_nonneg _ _ _ _) (gapSq_nonneg _ _ _ _)

omit [DecidableEq X] in
lemma card_bool_embedding (hN : 10 ≤ Fintype.card X) :
    (Fintype.card (Bool ↪ X) : ℝ) = Fintype.card X * (Fintype.card X - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hN
  rw [Fintype.card_embedding_eq, Fintype.card_bool, hn]
  simp only [Nat.descFactorial]
  rw [show 10 + n - 1 = 9 + n by omega, Nat.sub_zero]
  push_cast; ring

omit [DecidableEq X] in
lemma card_two_embedding (hN : 10 ≤ Fintype.card X) :
    (Fintype.card (Bool × Bool ↪ X) : ℝ) =
      Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) * (Fintype.card X - 3) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hN
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_bool, hn]
  simp only [Nat.descFactorial]
  rw [show 10 + n - 1 = 9 + n by omega, show 10 + n - 2 = 8 + n by omega,
    show 10 + n - 3 = 7 + n by omega, Nat.sub_zero]
  push_cast; ring

omit [DecidableEq X] in
lemma nonempty_pairing (ha : 2 * a ≤ Fintype.card X) : Nonempty (Fin a × Bool ↪ X) :=
  Embedding.nonempty_of_card_le (by simpa [mul_comm] using ha)

lemma avg_gap (x : X → ℝ) (w : ℝ) (hN : 10 ≤ Fintype.card X) (ha : 2 * a ≤ Fintype.card X) (i : Fin a) :
    avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false))) =
      energy x w / (Fintype.card X * (Fintype.card X - 1)) := by
  have := nonempty_pairing ha
  have h := avg_restrict (M := Fin a × Bool) (X := X)
    ⟨fun b : Bool => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩ fun e => gapSq x w (e true) (e false)
  refine h.trans ?_
  unfold avg
  rw [sum_pair_embedding, card_bool_embedding hN]

lemma avg_gap_gap (x : X → ℝ) (w : ℝ) (hN : 10 ≤ Fintype.card X) (ha : 2 * a ≤ Fintype.card X)
    {i j : Fin a} (hij : i ≠ j) :
    avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false)) *
      gapSq x w (e (j, true)) (e (j, false))) ≤
      energy x w ^ 2 /
        (Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) * (Fintype.card X - 3)) := by
  have := nonempty_pairing ha
  have h := avg_restrict (M := Fin a × Bool) (X := X)
    ⟨fun b : Bool × Bool => (if b.1 then i else j, b.2), fun b b' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext ?_ h2
      cases hb : b.1 <;> cases hb' : b'.1 <;> simp_all⟩
    fun e => gapSq x w (e (true, true)) (e (true, false)) * gapSq x w (e (false, true)) (e (false, false))
  refine (le_of_eq h).trans ?_
  unfold avg
  rw [card_two_embedding hN]
  have hN' : (10 : ℝ) ≤ Fintype.card X := by exact_mod_cast hN
  refine div_le_div_of_nonneg_right (sum_two_pairs_le x w) ?_
  have h1 : (0 : ℝ) ≤ Fintype.card X - 1 := by linarith
  have h2 : (0 : ℝ) ≤ Fintype.card X - 2 := by linarith
  have h3 : (0 : ℝ) ≤ Fintype.card X - 3 := by linarith
  positivity

omit [DecidableEq X] in
lemma energy_nonneg (x : X → ℝ) (w : ℝ) : 0 ≤ energy x w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => gapSq_nonneg _ _ _ _

lemma avg_gap_le (x : X → ℝ) (w : ℝ) (hN : 10 ≤ Fintype.card X) (ha : 2 * a ≤ Fintype.card X) (i : Fin a) :
    energy x w / (Fintype.card X * (Fintype.card X - 1)) ≤ w ^ 2 := by
  have := nonempty_pairing ha
  rw [← avg_gap x w hN ha i]
  exact (avg_mono fun e => gapSq_le _ _ _ _).trans (le_of_eq (avg_const _))

/-- The second moment of the energy of a random pairing. -/
lemma avg_pairEnergy_sq (x : X → ℝ) (w : ℝ) (hN : 10 ≤ Fintype.card X) (ha : 2 * a ≤ Fintype.card X) :
    avg (fun e : Fin a × Bool ↪ X => pairEnergy x w e ^ 2) ≤
      (a * energy x w / (Fintype.card X * (Fintype.card X - 1))) ^ 2 +
      6 * w ^ 2 * (a * energy x w / (Fintype.card X * (Fintype.card X - 1))) := by
  have := nonempty_pairing ha
  have hN' : (10 : ℝ) ≤ Fintype.card X := by exact_mod_cast hN
  have ha' : 2 * (a : ℝ) ≤ Fintype.card X := by exact_mod_cast ha
  set N : ℝ := ((Fintype.card X : ℕ) : ℝ)
  set G := energy x w
  have hG : 0 ≤ G := energy_nonneg x w
  set m := G / (N * (N - 1))
  have hNN : 0 < N * (N - 1) := by nlinarith
  have hm : 0 ≤ m := div_nonneg hG hNN.le
  have hGm : G = m * (N * (N - 1)) := (div_mul_cancel₀ _ hNN.ne').symm
  set k := G ^ 2 / (N * (N - 1) * (N - 2) * (N - 3))
  have h23 : 0 < (N - 2) * (N - 3) := by nlinarith
  have hk0 : 0 ≤ k := by
    have : 0 ≤ N * (N - 1) * (N - 2) * (N - 3) := by
      rw [mul_assoc]; exact (mul_pos hNN h23).le
    positivity
  have hk : k ≤ m ^ 2 * (1 + 10 / N) := by
    have e1 : k = m ^ 2 * (N * (N - 1) / ((N - 2) * (N - 3))) := by
      simp only [k]
      rw [hGm]
      have h1 : N ≠ 0 := by linarith
      have h2 : N - 1 ≠ 0 := by linarith
      have h3 : N - 2 ≠ 0 := by linarith
      have h4 : N - 3 ≠ 0 := by linarith
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
    rw [div_le_iff₀ h23, one_add_div (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ N - 10 by linarith)]
  have hterm : ∀ i ∈ (univ : Finset (Fin a)), ∀ j ∈ (univ : Finset (Fin a)),
      avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false)) *
        gapSq x w (e (j, true)) (e (j, false))) ≤ k + if i = j then w ^ 2 * m else 0 := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have h1 : avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false)) *
          gapSq x w (e (i, true)) (e (i, false))) ≤ w ^ 2 * m := by
        rw [← show avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false))) = m from
          avg_gap x w hN ha i, ← avg_mul]
        exact avg_mono fun e => mul_le_mul_of_nonneg_right (gapSq_le _ _ _ _) (gapSq_nonneg _ _ _ _)
      linarith
    · rw [ite_eq_right hij, add_zero]; exact avg_gap_gap x w hN ha hij
  have hsq : avg (fun e : Fin a × Bool ↪ X => pairEnergy x w e ^ 2) =
      ∑ i, ∑ j, avg (fun e : Fin a × Bool ↪ X => gapSq x w (e (i, true)) (e (i, false)) *
        gapSq x w (e (j, true)) (e (j, false))) := by
    have : (fun e : Fin a × Bool ↪ X => pairEnergy x w e ^ 2) = fun e => ∑ i, ∑ j,
        gapSq x w (e (i, true)) (e (i, false)) * gapSq x w (e (j, true)) (e (j, false)) := by
      funext e
      rw [pairEnergy, sq, sum_mul_sum]
    rw [this, avg_sum]
    exact sum_congr rfl fun i _ => avg_sum _ _
  rw [hsq]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hterm i hi j hj).trans ?_
  have hs : ∑ i : Fin a, ∑ j : Fin a, (k + if i = j then w ^ 2 * m else 0) =
      a ^ 2 * k + a * (w ^ 2 * m) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true]
    ring
  rw [hs]
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp
  have hmw : m ≤ w ^ 2 := avg_gap_le x w hN ha ⟨0, h0⟩
  have hμ : (a : ℝ) * G / (N * (N - 1)) = a * m := by simp only [m]; ring
  rw [hμ]
  have h1 : (a : ℝ) ^ 2 * k ≤ (a * m) ^ 2 + 5 * w ^ 2 * (a * m) := by
    have h2 : (a : ℝ) ^ 2 * k ≤ a ^ 2 * (m ^ 2 * (1 + 10 / N)) :=
      mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    have h3 : (a : ℝ) * (10 / N) ≤ 5 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
    have h4 : 0 ≤ (a : ℝ) * m := by positivity
    have h5 : (a : ℝ) ^ 2 * (m ^ 2 * (1 + 10 / N)) = (a * m) ^ 2 + (a * m) * (m * (a * (10 / N))) := by ring
    have h6 : m * (a * (10 / N)) ≤ w ^ 2 * 5 := mul_le_mul hmw h3 (by positivity) (sq_nonneg w)
    have h7 := mul_le_mul_of_nonneg_left h6 h4
    linarith
  linarith

/-- The energy of a random pairing is rarely much below its mean. -/
lemma pairEnergy_low {x : X → ℝ} {w : ℝ} (hw : 0 < w) (hN : 10 ≤ Fintype.card X)
    (ha : 2 * a ≤ Fintype.card X)
    (hμ : 2 * signC * w ^ 2 ≤ a * energy x w / (Fintype.card X * (Fintype.card X - 1))) :
    avg (fun e : Fin a × Bool ↪ X => if pairEnergy x w e < signC * w ^ 2 then (1 : ℝ) else 0) ≤ 1 / 20 := by
  have := nonempty_pairing ha
  set μ := a * energy x w / (Fintype.card X * (Fintype.card X - 1))
  have h2 := avg_pairEnergy_sq x w hN ha (a := a)
  have h1 : avg (fun e : Fin a × Bool ↪ X => pairEnergy x w e) = μ := by
    unfold pairEnergy
    rw [avg_sum, sum_congr rfl fun i _ => avg_gap x w hN ha i, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_div_assoc]
  have hw2 : 0 < w ^ 2 := by positivity
  have hC : signC = 1000256 := rfl
  have hμ0 : 0 < μ := lt_of_lt_of_le (by rw [hC]; positivity) hμ
  -- Chebyshev
  have h3 : (μ / 2) ^ 2 * avg (fun e : Fin a × Bool ↪ X =>
      if pairEnergy x w e < signC * w ^ 2 then (1 : ℝ) else 0) ≤ 6 * w ^ 2 * μ := by
    rw [← avg_mul]
    calc _ ≤ avg (fun e : Fin a × Bool ↪ X => pairEnergy x w e ^ 2 +
          ((-2 * μ) * pairEnergy x w e + μ ^ 2)) := by
          refine avg_mono fun e => ?_
          split_ifs with h
          · have h4 : μ / 2 ≤ μ - pairEnergy x w e := by linarith
            have h5 : (μ / 2) ^ 2 ≤ (μ - pairEnergy x w e) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
            linarith
          · nlinarith [sq_nonneg (μ - pairEnergy x w e)]
      _ ≤ _ := by
          rw [avg_add, avg_add, avg_mul, h1, avg_const]; linarith
  set P := avg fun e : Fin a × Bool ↪ X => if pairEnergy x w e < signC * w ^ 2 then (1 : ℝ) else 0
  by_contra hcon
  push Not at hcon
  have h4 : μ ^ 2 / 80 < 6 * w ^ 2 * μ := by nlinarith [sq_nonneg μ, mul_pos hμ0 hμ0]
  have h5 : μ < 480 * w ^ 2 := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hμ0.le]
  rw [hC] at hμ
  nlinarith

/-- Swap the elements of the pairs outside `A`. -/
def swapPairs (A : Finset (Fin a)) : Fin a × Bool ↪ Fin a × Bool where
  toFun p := (p.1, if p.1 ∈ A then p.2 else !p.2)
  inj' p q h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ?_
    rw [h1] at h2
    by_cases hA : q.1 ∈ A <;> simpa [hA] using h2

/-- The difference of the sums over the two halves of a pairing. -/
noncomputable def halfDiff (x : X → ℝ) (e : Fin a × Bool ↪ X) : ℝ :=
  ∑ i, (x (e (i, true)) - x (e (i, false)))

theorem halfDiff_window {x : X → ℝ} {w : ℝ} (hw : 0 < w) (hN : 10 ≤ Fintype.card X)
    (ha : 2 * a ≤ Fintype.card X)
    (hμ : 2 * signC * w ^ 2 ≤ a * energy x w / (Fintype.card X * (Fintype.card X - 1))) :
    avg (fun e : Fin a × Bool ↪ X => if |halfDiff x e| ≤ w then (1 : ℝ) else 0) ≤ 1 / 10 := by
  have := nonempty_pairing ha
  set P := avg fun e : Fin a × Bool ↪ X => if |halfDiff x e| ≤ w then (1 : ℝ) else 0
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hflip : ∀ A : Finset (Fin a), avg (fun e : Fin a × Bool ↪ X =>
      if |halfDiff x ((swapPairs A).trans e)| ≤ w then (1 : ℝ) else 0) = P := fun A =>
    avg_restrict (swapPairs A) fun e => if |halfDiff x e| ≤ w then (1 : ℝ) else 0
  have hsum : 2 ^ a * P = avg fun e : Fin a × Bool ↪ X => ∑ A : Finset (Fin a),
      if |halfDiff x ((swapPairs A).trans e)| ≤ w then (1 : ℝ) else 0 := by
    rw [avg_sum, sum_congr rfl fun A _ => hflip A, sum_const, card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hsigned : ∀ (e : Fin a × Bool ↪ X) (A : Finset (Fin a)), halfDiff x ((swapPairs A).trans e) =
      signed (fun i => x (e (i, true)) - x (e (i, false))) A := by
    intro e A
    refine sum_congr rfl fun i _ => ?_
    have h : ∀ b, ((swapPairs A).trans e) (i, b) = e (i, if i ∈ A then b else !b) := fun _ => rfl
    rw [h, h]
    by_cases hi : i ∈ A
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, Bool.not_true, Bool.not_false]; ring
  have hle : 2 ^ a * P ≤ 2 ^ a * (1 / 20 + 1 / 20) := by
    rw [hsum]
    calc _ ≤ avg fun e : Fin a × Bool ↪ X => 2 ^ a * (1 / 20 +
          if pairEnergy x w e < signC * w ^ 2 then (1 : ℝ) else 0) := by
          refine avg_mono fun e => ?_
          simp_rw [hsigned]
          rw [sum_boole]
          split_ifs with h
          · have : (#{A : Finset (Fin a) | |signed (fun i => x (e (i, true)) - x (e (i, false))) A| ≤ w} : ℝ) ≤
                2 ^ a := by
              have := card_filter_le (univ : Finset (Finset (Fin a)))
                fun A => |signed (fun i => x (e (i, true)) - x (e (i, false))) A| ≤ w
              rw [card_univ, Fintype.card_finset, Fintype.card_fin] at this
              exact_mod_cast this
            linarith
          · have := card_window (fun i => x (e (i, true)) - x (e (i, false))) hw (not_lt.1 h)
            rw [Fintype.card_fin] at this
            linarith
      _ ≤ _ := by
          rw [avg_mul, avg_add, avg_const]
          exact mul_le_mul_of_nonneg_left (by linarith [pairEnergy_low hw hN ha hμ]) h2.le
  have := le_of_mul_le_mul_left hle h2
  linarith

end Energy

end NonnegativeSums
