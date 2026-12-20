module

public import Peixoto2014Hierarchical.ModelSelection

/-! # Section II.B.1: the planted partition model

The planted partition (PP) model of Section II.B.1, `e_rs = 2E[δ_rs c / B + (1 - δ_rs)(1 - c) /
B(B - 1)]` with `n_r = N / B`. Its edge counts sum to `2E` (`sum_ppMatrix`); for `c = 1` the
threshold `[(B - 1)/(cB - 1)]^2` is `1` (`ppThreshold_one`). In the sparse form of the entropy,
`S_t = const - E ln min(B, B_true)` for the perfectly detected, merged and evenly subdivided
partitions (`sparseEntropyT_pp`, `sparseEntropyT_pp_subdivided`), which is the paper's
assumption "`S_t ≃ -E ln B`, ignoring additive constants". The "strong threshold" `<k> = 2` is
where `-E ln B + N ln B` changes sign (`strong_threshold`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset

/-- The PP block matrix `e_rs = 2E[δ_rs c / B + (1 - δ_rs)(1 - c) / (B(B - 1))]`. -/
noncomputable def ppMatrix (B : ℕ) (E c : ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  fun r s => 2 * E * (if r = s then c / B else (1 - c) / (B * (B - 1)))

theorem sum_ite_eq_const {B : ℕ} (r : Fin B) (a b : ℝ) :
    ∑ s : Fin B, (if r = s then a else b) = a + ((B : ℝ) - 1) * b := by
  have : ∀ s : Fin B, (if r = s then a else b) = b + if r = s then a - b else 0 := by
    intro s; split_ifs <;> ring
  simp_rw [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:pp-total`): the PP edge counts sum to `2E`. -/
theorem sum_ppMatrix (B : ℕ) (hB : 2 ≤ B) (E c : ℝ) :
    ∑ r, ∑ s, ppMatrix B E c r s = 2 * E := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by linarith
  simp only [ppMatrix, ← mul_sum, sum_ite_eq_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:pp-c1`): "consider the strongest possible
block structure with `c = 1` [...] In this case the detectability threshold lies at `<k> = 1`":
the threshold `[(B - 1)/(cB - 1)]^2` is `1` at `c = 1`. -/
theorem ppThreshold_one (B : ℕ) (hB : 2 ≤ B) : (((B : ℝ) - 1) / (1 * B - 1)) ^ 2 = 1 := by
  have hB1 : (B : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  rw [one_mul, div_self hB1, one_pow]

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:pp-entropy`): for `B` isolated blocks of
`N / B` nodes and `E / B` edges each (the PP model with `c = 1`, perfectly detected, or the
uniform merge of a finer one), the sparse entropy is `E - E ln(2E / N^2) - E ln B`. -/
theorem sparseEntropyT_pp (B : ℕ) (hB : 0 < B) (N E : ℝ) (hN : 0 < N) (hE : 0 < E) :
    sparseEntropyT (ppMatrix B E 1) (fun _ => N / B) =
      E - E * Real.log (2 * E / N ^ 2) - E * Real.log B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hpp : ∀ r s, ppMatrix B E 1 r s = if r = s then 2 * E / B else 0 := by
    intro r s; simp only [ppMatrix]; split_ifs <;> ring
  have hterm : ∀ r s : Fin B, ppMatrix B E 1 r s *
      Real.log (ppMatrix B E 1 r s / (N / B * (N / B))) =
        if r = s then 2 * E / B * Real.log (2 * E * B / N ^ 2) else 0 := by
    intro r s
    rw [hpp]
    split_ifs
    · congr 2; field_simp
    · simp
  simp only [sparseEntropyT]
  simp_rw [hterm, hpp]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 2 * E * (B : ℝ) / N ^ 2 = 2 * E / N ^ 2 * B by ring,
    Real.log_mul (by positivity) hB0.ne']
  field_simp
  ring

/-- The even subdivision of each of `B` isolated blocks into `s` parts: blocks `i` and `j` of
the `B s` parts share `2E / (B s^2)` edge ends when they come from the same block. -/
noncomputable def ppSubdivided (B s : ℕ) (E : ℝ) : Matrix (Fin (B * s)) (Fin (B * s)) ℝ :=
  fun i j => if i.val / s = j.val / s then 2 * E / (B * s ^ 2) else 0

/-- In the even subdivision, a part shares its block with `s` parts, itself included: the parts
`j` with `j / s = i / s` are those in `[k s, k s + s)`, `k = i / s < B`. -/
private theorem card_filter_div_eq {B s : ℕ} (hs : 0 < s) (i : Fin (B * s)) :
    #(univ.filter fun j : Fin (B * s) => i.val / s = j.val / s) = s := by
  have hk : i.val / s < B := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))
  have hm : (univ.filter fun j : Fin (B * s) => i.val / s = j.val / s).map Fin.valEmbedding =
      (Iio (B * s)).filter (fun j => i.val / s = j / s) := by
    rw [← Fin.map_valEmbedding_univ, filter_map]; rfl
  have hI : (Iio (B * s)).filter (fun j => i.val / s = j / s) =
      Ico (i.val / s * s) (i.val / s * s + s) := by
    ext j
    simp only [mem_filter, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨-, h⟩
      have h1 := Nat.div_add_mod j s
      have h2 := Nat.mod_lt j hs
      rw [h]
      constructor
      · exact Nat.div_mul_le_self j s
      · linarith
    · rintro ⟨h1, h2⟩
      have h3 : i.val / s * s + s ≤ B * s := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s hk
      exact ⟨by omega, (Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)).symm⟩
  rw [← card_map Fin.valEmbedding, hm, hI, Nat.card_Ico]
  omega

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:pp-entropy`): "If a value of `B > B_true` is
used, we assume that the inferred partition corresponds to regular subdivisions of the planted
one, such that the entropy remains approximately unchanged `S_t ≃ -E ln B_true`": with the edges
spread evenly, the sparse entropy is exactly that of the planted partition. -/
theorem sparseEntropyT_pp_subdivided (B s : ℕ) (hB : 0 < B) (hs : 0 < s) (N E : ℝ)
    (hN : 0 < N) (hE : 0 < E) :
    sparseEntropyT (ppSubdivided B s E) (fun _ => N / (B * s)) =
      E - E * Real.log (2 * E / N ^ 2) - E * Real.log B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  -- every nonzero term has `e_ij / (n_i n_j) = 2EB / N^2`
  have hterm : ∀ i j : Fin (B * s), ppSubdivided B s E i j *
      Real.log (ppSubdivided B s E i j / (N / (B * s) * (N / (B * s)))) =
        if i.val / s = j.val / s then
          2 * E / (B * s ^ 2) * Real.log (2 * E * B / N ^ 2) else 0 := by
    intro i j
    simp only [ppSubdivided]
    split_ifs
    · congr 2; field_simp
    · simp
  -- each row has `s` nonzero terms
  have hrow : ∀ (i : Fin (B * s)) (a : ℝ),
      ∑ j : Fin (B * s), (if i.val / s = j.val / s then a else 0) = s * a := by
    intro i a
    rw [← sum_filter, sum_const, card_filter_div_eq hs i, nsmul_eq_mul]
  simp only [sparseEntropyT]
  simp_rw [hterm]
  simp only [ppSubdivided]
  simp_rw [hrow]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 2 * E * (B : ℝ) / N ^ 2 = 2 * E / N ^ 2 * B by ring,
    Real.log_mul (by positivity) hB0.ne']
  push_cast
  field_simp
  ring

/-- **Footnote to Section II.B.1** (`peixoto2014-hierarchical:c:strong-threshold`): "for uniform
blocks `-E ln B + N ln B = 0`, which leads to `E = N` and hence `<k> = 2`"; below it the term is
positive, so no `B > 1` shortens the description. -/
theorem strong_threshold {B N E : ℝ} (hB : 1 < B) (hN : 0 < N) :
    (-E * Real.log B + N * Real.log B = 0 ↔ 2 * E / N = 2) ∧
      (0 < -E * Real.log B + N * Real.log B ↔ 2 * E / N < 2) := by
  have hl : 0 < Real.log B := Real.log_pos hB
  have e1 : -E * Real.log B + N * Real.log B = (N - E) * Real.log B := by ring
  rw [e1]
  constructor
  · rw [mul_eq_zero, div_eq_iff hN.ne']
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h hl.ne'
    · intro h; left; linarith
  · rw [mul_pos_iff_of_pos_right hl, div_lt_iff₀ hN]
    constructor <;> intro h <;> linarith

end Peixoto2014Hierarchical

end
