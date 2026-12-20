module

public import Peixoto2014Hierarchical.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Appendix B: the variation of information

The variation of information `VI({x_i}, {y_i}) = H({x_i}) + H({y_i}) - 2 I({x_i}, {y_i})` between
two labellings of the same nodes (Meilă 2003), with the entropies and the mutual information of
the empirical distributions of the labels. "A value of VI equal to zero means that the partitions
are identical, whereas any positive value indicates a reduced overlap between them": `VI ≥ 0`
(`variationOfInformation_nonneg`), and `VI = 0` exactly when the two labellings define the same
partition of the nodes (`variationOfInformation_eq_zero_iff`). The paper prints
`I({x_i}, {x_i})` for `I({x_i}, {y_i})`. -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset

variable {N : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The entropy `H({x_i}) = -∑_r p_x(r) ln p_x(r)` of the labels of `N` nodes. -/
noncomputable def labelEntropy (x : Fin N → α) : ℝ :=
  ∑ a, Real.negMulLog ((#(univ.filter fun i => x i = a) : ℝ) / N)

/-- The mutual information `I({x_i}, {y_i}) = ∑_rs p(r, s) ln(p(r, s) / (p_x(r) p_y(s)))`. -/
noncomputable def mutualInformation (x : Fin N → α) (y : Fin N → β) : ℝ :=
  ∑ a, ∑ b, (#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N *
    Real.log (((#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N) /
      (((#(univ.filter fun i => x i = a) : ℝ) / N) * ((#(univ.filter fun i => y i = b) : ℝ) / N)))

/-- **Eq. (B1)** (`peixoto2014-hierarchical:eq:vi`): the variation of information. -/
noncomputable def variationOfInformation (x : Fin N → α) (y : Fin N → β) : ℝ :=
  labelEntropy x + labelEntropy y - 2 * mutualInformation x y

/-- The term of the pair of labels `(a, b)` in the variation of information:
`-p_ab ln p_a - p_ab ln p_b - 2 p_ab ln(p_ab / (p_a p_b))`, which is
`p_ab [ln(p_a / p_ab) + ln(p_b / p_ab)]` when `p_ab > 0`. -/
private noncomputable def viTerm (pab pa pb : ℝ) : ℝ :=
  -(pab * Real.log pa) - pab * Real.log pb - 2 * (pab * Real.log (pab / (pa * pb)))

omit [Fintype α] in
/-- The nodes labelled `a` by `x` are those labelled `(a, b)` by `(x, y)`, over all `b`. -/
private lemma card_filter_x (x : Fin N → α) (y : Fin N → β) (a : α) :
    #(univ.filter fun i => x i = a) = ∑ b, #(univ.filter fun i => x i = a ∧ y i = b) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := y) (t := univ) (fun _ _ => mem_univ _)]
  simp only [Finset.filter_filter]

omit [Fintype β] in
/-- The nodes labelled `b` by `y` are those labelled `(a, b)` by `(x, y)`, over all `a`. -/
private lemma card_filter_y (x : Fin N → α) (y : Fin N → β) (b : β) :
    #(univ.filter fun i => y i = b) = ∑ a, #(univ.filter fun i => x i = a ∧ y i = b) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := univ) (fun _ _ => mem_univ _)]
  simp only [Finset.filter_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext i
  simp [and_comm]

/-- `VI = ∑_ab [-p_ab ln p_a - p_ab ln p_b - 2 p_ab ln(p_ab / (p_a p_b))]`, from
`p_a = ∑_b p_ab` and `p_b = ∑_a p_ab`. -/
private lemma vi_eq_sum (x : Fin N → α) (y : Fin N → β) :
    variationOfInformation x y = ∑ a, ∑ b,
      viTerm ((#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N)
        ((#(univ.filter fun i => x i = a) : ℝ) / N)
        ((#(univ.filter fun i => y i = b) : ℝ) / N) := by
  have hx : labelEntropy x = ∑ a, ∑ b,
      -((#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N *
        Real.log ((#(univ.filter fun i => x i = a) : ℝ) / N)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : (#(univ.filter fun i => x i = a) : ℝ) =
        ∑ b, (#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) := by
      exact_mod_cast card_filter_x x y a
    rw [Real.negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hc]
    ring
  have hy : labelEntropy y = ∑ a, ∑ b,
      -((#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N *
        Real.log ((#(univ.filter fun i => y i = b) : ℝ) / N)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : (#(univ.filter fun i => y i = b) : ℝ) =
        ∑ a, (#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) := by
      exact_mod_cast card_filter_y x y b
    rw [Real.negMulLog, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hc]
    ring
  rw [variationOfInformation, hx, hy, mutualInformation, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rfl


private lemma viTerm_zero (pa pb : ℝ) : viTerm 0 pa pb = 0 := by simp [viTerm]

/-- For `p_ab > 0`, the term is `p_ab (ln p_a - ln p_ab) + p_ab (ln p_b - ln p_ab)`. -/
private lemma viTerm_eq {pab pa pb : ℝ} (h0 : 0 < pab) (ha : pab ≤ pa) (hb : pab ≤ pb) :
    viTerm pab pa pb = pab * (Real.log pa - Real.log pab) + pab * (Real.log pb - Real.log pab) := by
  have hpa : 0 < pa := h0.trans_le ha
  have hpb : 0 < pb := h0.trans_le hb
  rw [viTerm, Real.log_div h0.ne' (mul_pos hpa hpb).ne', Real.log_mul hpa.ne' hpb.ne']
  ring

/-- Each term is nonnegative, since `p_ab ≤ p_a` and `p_ab ≤ p_b`. -/
private lemma viTerm_nonneg {pab pa pb : ℝ} (h0 : 0 ≤ pab) (ha : pab ≤ pa) (hb : pab ≤ pb) :
    0 ≤ viTerm pab pa pb := by
  rcases h0.lt_or_eq with h0 | rfl
  · rw [viTerm_eq h0 ha hb]
    have h1 := Real.log_le_log h0 ha
    have h2 := Real.log_le_log h0 hb
    have := mul_nonneg h0.le (sub_nonneg.2 h1)
    have := mul_nonneg h0.le (sub_nonneg.2 h2)
    linarith
  · rw [viTerm_zero]

/-- A term with `p_ab > 0` vanishes exactly when `p_a = p_ab = p_b`. -/
private lemma viTerm_eq_zero_iff {pab pa pb : ℝ} (h0 : 0 < pab) (ha : pab ≤ pa) (hb : pab ≤ pb) :
    viTerm pab pa pb = 0 ↔ pa = pab ∧ pb = pab := by
  rw [viTerm_eq h0 ha hb]
  constructor
  · intro h
    have h1 := Real.log_le_log h0 ha
    have h2 := Real.log_le_log h0 hb
    have t1 := mul_nonneg h0.le (sub_nonneg.2 h1)
    have t2 := mul_nonneg h0.le (sub_nonneg.2 h2)
    constructor
    · by_contra hne
      have := Real.log_lt_log h0 (lt_of_le_of_ne ha (Ne.symm hne))
      have := mul_pos h0 (sub_pos.2 this)
      linarith
    · by_contra hne
      have := Real.log_lt_log h0 (lt_of_le_of_ne hb (Ne.symm hne))
      have := mul_pos h0 (sub_pos.2 this)
      linarith
  · rintro ⟨rfl, rfl⟩
    simp

omit [Fintype α] [Fintype β] in
/-- `n_ab ≤ n_a`. -/
private lemma card_and_le_left (x : Fin N → α) (y : Fin N → β) (a : α) (b : β) :
    #(univ.filter fun i => x i = a ∧ y i = b) ≤ #(univ.filter fun i => x i = a) :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)

omit [Fintype α] [Fintype β] in
/-- `n_ab ≤ n_b`. -/
private lemma card_and_le_right (x : Fin N → α) (y : Fin N → β) (a : α) (b : β) :
    #(univ.filter fun i => x i = a ∧ y i = b) ≤ #(univ.filter fun i => y i = b) :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)

/-- **Appendix B** (`peixoto2014-hierarchical:c:vi-zero`): "any positive value indicates a
reduced overlap": the variation of information is never negative. -/
theorem variationOfInformation_nonneg (x : Fin N → α) (y : Fin N → β) :
    0 ≤ variationOfInformation x y := by
  rw [vi_eq_sum]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => viTerm_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ?_
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_and_le_left x y a b)) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_and_le_right x y a b))
      (Nat.cast_nonneg _)

/-- **Appendix B** (`peixoto2014-hierarchical:c:vi-zero`): "a value of VI equal to zero means
that the partitions are identical": `VI = 0` if and only if two nodes have the same label in one
labelling exactly when they have the same label in the other. -/
theorem variationOfInformation_eq_zero_iff (x : Fin N → α) (y : Fin N → β) :
    variationOfInformation x y = 0 ↔ ∀ i j, (x i = x j ↔ y i = y j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [vi_eq_sum, Nat.cast_zero, div_zero, viTerm_zero, Finset.sum_const_zero,
      IsEmpty.forall_iff]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hle1 : ∀ a b, (#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N ≤
      (#(univ.filter fun i => x i = a) : ℝ) / N := fun a b =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (card_and_le_left x y a b)) hNr.le
  have hle2 : ∀ a b, (#(univ.filter fun i => x i = a ∧ y i = b) : ℝ) / N ≤
      (#(univ.filter fun i => y i = b) : ℝ) / N := fun a b =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (card_and_le_right x y a b)) hNr.le
  have hdiv : ∀ m k : ℕ, ((m : ℝ) / N = (k : ℝ) / N ↔ m = k) := fun m k => by
    rw [div_left_inj₀ hNr.ne', Nat.cast_inj]
  rw [vi_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    viTerm_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le) (hle1 a b) (hle2 a b)]
  simp only [Finset.mem_univ, true_implies]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    viTerm_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le) (hle1 _ b) (hle2 _ b)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i j
    have hpos : (0 : ℝ) < (#(univ.filter fun k => x k = x i ∧ y k = y i) : ℝ) / N :=
      div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)) hNr
    obtain ⟨h1, h2⟩ := (viTerm_eq_zero_iff hpos (hle1 _ _) (hle2 _ _)).1 (h (x i) (y i))
    rw [hdiv] at h1 h2
    have e1 := Finset.eq_of_subset_of_card_le
      (Finset.monotone_filter_right _ fun _ _ h => h.1) h1.le
    have e2 := Finset.eq_of_subset_of_card_le
      (Finset.monotone_filter_right _ fun _ _ h => h.2) h2.le
    constructor
    · intro hx
      have : j ∈ univ.filter fun k => x k = x i := by simp [hx]
      rw [← e1] at this
      simp at this
      exact this.2.symm
    · intro hy
      have : j ∈ univ.filter fun k => y k = y i := by simp [hy]
      rw [← e2] at this
      simp at this
      exact this.1.symm
  · intro h a b
    rcases Nat.eq_zero_or_pos #(univ.filter fun i => x i = a ∧ y i = b) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, viTerm_zero]
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    rw [viTerm_eq_zero_iff (div_pos (Nat.cast_pos.2 h0) hNr) (hle1 a b) (hle2 a b), hdiv, hdiv]
    constructor
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨hj, hi₀.2 ▸ (h j i₀).1 (hj.trans hi₀.1.symm)⟩
      · exact fun hj => hj.1
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨hi₀.1 ▸ (h j i₀).2 (hj.trans hi₀.2.symm), hj⟩
      · exact fun hj => hj.2

end Peixoto2014Hierarchical

end
