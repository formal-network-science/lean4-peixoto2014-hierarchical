module

public import Peixoto2014Hierarchical.AppendixA
public import Peixoto2014Hierarchical.Basic.InformationTheory.MethodOfTypes
public import Mathlib.Data.Nat.Choose.Cast
public import Peixoto2012.SimpleGraphs.Standard

/-! # The closed forms of the entropies, Eqs. (1) and (C3)

The paper takes the entropy of the lowest level from Peixoto 2012 in two closed forms: Eq. (1),
`(1/2) ∑_rs n_r n_s H_b(e_rs / (n_r n_s))`, "assuming `n_r ≫ 1`", and its sparse limit (C3),
`E - (1/2) ∑_rs e_rs ln(e_rs / (n_r n_s))`. Their precise content:

* Eq. (1) is never below the exact entropy `S_t = ln Ω_t`, and exceeds it by at most
  `∑_{r ≥ s} ln(M_rs + 1)` (Stirling's error, `M_rs` the numbers of node pairs) plus, for each
  block, the error of replacing its `C(n_r, 2)` pairs by `n_r^2 / 2`, which is at most
  `(n_r / 2) ln(C(n_r, 2) / (C(n_r, 2) - e_rr / 2))`, about `e_rr / (2(n_r - 1))` for a sparse
  block, and at most `(n_r/2)(1 + 2 ln(n_r + 1))` in any case (`denseEntropyT_sub_entropyT`);
* Eq. (C3) is never below Eq. (1), and exceeds it by at most `(1/2) ∑_rs e_rs^2 / (n_r n_s)`,
  the order of the terms that Peixoto 2012 drops in the sparse limit
  (`sparseEntropyT_sub_denseEntropyT`, from Peixoto 2012's Eq. (7), `Peixoto2012.equation7`).

The bound on Eq. (1) is proved here, by the argument of Peixoto 2012's Eq. (5) (the bounds of
each binomial coefficient by the binary entropy) applied to the `C(n_r, 2)` pairs of nodes inside
each block. `Peixoto2012.equation5` bounds Eq. (1) by Stirling's error over all ordered pairs of
blocks and by `e_rr (1 + ln n_r) / (2(n_r - 1))` for each block; the bound here takes Stirling's
error over the unordered pairs, and its diagonal term is smaller than Peixoto 2012's for sparse
blocks and larger for nearly complete ones. -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset

/-- The error of replacing the `C(n, 2)` node pairs of a block with `k` internal edges by `n^2 / 2`
in `x H_b(k / x)`. -/
noncomputable def diagReplacementError (n k : ℕ) : ℝ :=
  if k < n.choose 2 then
    min ((n : ℝ) / 2 * Real.log ((n.choose 2 : ℝ) / (n.choose 2 - k)))
      ((n : ℝ) / 2 * (1 + 2 * Real.log (n + 1)))
  else (n : ℝ) / 2 * (1 + 2 * Real.log (n + 1))

/-- `x H_b(k / x) = -k ln k - (x - k) ln(x - k) + x ln x`, as a function of `x` for fixed `k`. -/
private noncomputable def entrF (k x : ℝ) : ℝ :=
  Real.negMulLog k + Real.negMulLog (x - k) - Real.negMulLog x

/-- `x H_b(k / x) = f_k(x)` for `x ≠ 0`, from `-(xy) ln(xy) = y (-x ln x) + x (-y ln y)`. -/
private lemma mul_binEntropy_eq_entrF (k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x * Real.binEntropy (k / x) = entrF k x := by
  have h1 : Real.negMulLog k = (k / x) * Real.negMulLog x + x * Real.negMulLog (k / x) := by
    rw [← Real.negMulLog_mul]; congr 1; field_simp
  have h2 : Real.negMulLog (x - k) =
      (1 - k / x) * Real.negMulLog x + x * Real.negMulLog (1 - k / x) := by
    rw [← Real.negMulLog_mul]; congr 1; field_simp
  have h3 : (k / x) * Real.negMulLog x + (1 - k / x) * Real.negMulLog x =
      Real.negMulLog x := by
    ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, entrF, mul_add]
  linarith

/-- `f_0 = 0`. -/
private lemma entrF_zero (x : ℝ) : entrF 0 x = 0 := by simp [entrF]

/-- `f_k(k) = 0`. -/
private lemma entrF_self (k : ℝ) : entrF k k = 0 := by simp [entrF]

/-- The log-sum inequality for two terms with equal second parts:
`(p + k) ln((p + k)/(q + k)) ≤ p ln(p / q)`. -/
private lemma entr_logsum {p q k : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 ≤ k) :
    (p + k) * (Real.log (p + k) - Real.log (q + k)) ≤ p * (Real.log p - Real.log q) := by
  have hpk : 0 < p + k := by linarith
  have hqk : 0 < q + k := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < q * (p + k) / (p * (q + k)) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (p + k) / (q + k) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq.ne' hpk.ne',
    Real.log_mul hp.ne' hqk.ne'] at h1
  rw [Real.log_div hpk.ne' hqk.ne'] at h2
  have e : p * (q * (p + k) / (p * (q + k)) - 1) + k * ((p + k) / (q + k) - 1) = 0 := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 hk]

/-- `x ↦ x H_b(k / x)` is concave on `(k, ∞)`: it lies below its tangent at `x`, whose slope is
`ln(x / (x - k))`. -/
private lemma entrF_le_tangent {k x y : ℝ} (hk : 0 ≤ k) (hx : k < x) (hy : k < y) :
    entrF k y ≤ entrF k x + (y - x) * (Real.log x - Real.log (x - k)) := by
  have := entr_logsum (sub_pos.2 hy) (sub_pos.2 hx) hk
  simp only [sub_add_cancel] at this
  simp only [entrF, Real.negMulLog]
  nlinarith [this]

/-- `x ↦ x H_b(k / x)` is nondecreasing on `[k, ∞)`: its slope `ln(x / (x - k))` is
nonnegative. -/
private lemma entrF_mono {k C X : ℝ} (hk : 0 ≤ k) (hkC : k ≤ C) (hCX : C ≤ X) (hX : 0 < X) :
    entrF k C ≤ entrF k X := by
  rcases hkC.lt_or_eq with hkC | rfl
  · have hkX : k < X := hkC.trans_le hCX
    have ht := entrF_le_tangent hk hkX hkC
    have hl : Real.log (X - k) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
    nlinarith
  · rw [entrF_self, ← mul_binEntropy_eq_entrF _ hX.ne']
    exact mul_nonneg hX.le (Real.binEntropy_nonneg (div_nonneg hk hX.le)
      ((div_le_one hX).2 hCX))

/-- `y ln y ≥ -1/e`. -/
private lemma entr_mul_log_ge {y : ℝ} (hy : 0 ≤ y) : -Real.exp (-1) ≤ y * Real.log y := by
  rcases hy.lt_or_eq with hy | rfl
  · have he : 0 < Real.exp 1 * y := by positivity
    have h := Real.one_sub_inv_le_log_of_pos he
    rw [Real.log_mul (Real.exp_pos 1).ne' hy.ne', Real.log_exp] at h
    have h' : y * (1 - (Real.exp 1 * y)⁻¹) ≤ y * (1 + Real.log y) :=
      mul_le_mul_of_nonneg_left h hy.le
    have e : y * (1 - (Real.exp 1 * y)⁻¹) = y - Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    have : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  · simp [(Real.exp_pos (-1)).le]

/-- `y ln y` decreases by at most `1/e` between `a ≤ b`. -/
private lemma entr_mul_log_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    -Real.exp (-1) ≤ b * Real.log b - a * Real.log a := by
  have hb := entr_mul_log_ge (ha.trans hab)
  rcases le_or_gt a 1 with h1 | h1
  · have : a * Real.log a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha h1)
    linarith
  · have hl := Real.log_le_log (by linarith) hab
    have hl0 : 0 ≤ Real.log a := Real.log_nonneg h1.le
    have : a * Real.log a ≤ b * Real.log b := mul_le_mul hab hl hl0 (by linarith)
    linarith [Real.exp_pos (-1)]

/-- The increment of `x ↦ x H_b(k / x)` over `[C, X]` is at most `(X - C)(ln X + 1) + 1/e`: the
increment of `x ln x` over `[C, X]` is at most `(X - C)(ln X + 1)`, and `y ln y` decreases by at
most `1/e` over `[C - k, X - k]`. -/
private lemma entrF_sub_le {k C X : ℝ} (hk : 0 ≤ k) (hkC : k ≤ C) (hCX : C ≤ X) (hX : 0 < X) :
    entrF k X - entrF k C ≤ (X - C) * (Real.log X + 1) + Real.exp (-1) := by
  have h2 := entr_mul_log_sub_ge (sub_nonneg.2 hkC) (sub_le_sub_right hCX k)
  have h1 : C * Real.log X - C * Real.log C ≤ X - C := by
    rcases (hk.trans hkC).lt_or_eq with hC | hC
    · have := Real.log_le_sub_one_of_pos (div_pos hX hC)
      rw [Real.log_div hX.ne' hC.ne'] at this
      have h := mul_le_mul_of_nonneg_left this hC.le
      have e : C * (X / C - 1) = X - C := by field_simp
      linarith
    · rw [← hC]; simp; linarith
  simp only [entrF, Real.negMulLog]
  nlinarith


/-- The increment of `x ↦ x H_b(k / x)` from `C(n, 2)` to `n^2 / 2` is at most
`(n/2)(1 + 2 ln(n + 1))`. -/
private lemma entrF_diag_le_log (n : ℕ) {k : ℝ} (hk : 0 ≤ k) (hkC : k ≤ (n.choose 2 : ℝ)) :
    entrF k ((n : ℝ) ^ 2 / 2) - entrF k (n.choose 2 : ℝ) ≤
      (n : ℝ) / 2 * (1 + 2 * Real.log (n + 1)) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero] at hkC
    obtain rfl : k = 0 := le_antisymm hkC hk
    rw [entrF_zero, entrF_zero, sub_zero]
    have : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    positivity
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hX : (0 : ℝ) < (n : ℝ) ^ 2 / 2 := by positivity
    have hC : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
    have hCX : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hC]; nlinarith
    have h := entrF_sub_le hk hkC hCX hX
    have hd : (n : ℝ) ^ 2 / 2 - n.choose 2 = n / 2 := by rw [hC]; ring
    rw [hd] at h
    have hlogX : Real.log ((n : ℝ) ^ 2 / 2) = 2 * Real.log n - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
    rw [hlogX] at h
    have hl : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by positivity) (by linarith)
    have hl2 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢; linarith
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hee : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hexp : Real.exp (-1) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1)]
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ n),
      mul_nonneg (by linarith : (0 : ℝ) ≤ n / 2 - 1) (by linarith : (0 : ℝ) ≤ Real.log 2)]

/-- The diagonal term: for a block of `n` nodes with `e = 2k` (`k ≤ C(n, 2)` internal edges),
`(1/2) n^2 H_b(e / n^2) - ln C(C(n, 2), k)` lies in
`[0, ln(n^2/2 + 1) + diagReplacementError n k]`. It is `[f(n^2/2) - f(C(n, 2))] +
[f(C(n, 2)) - ln C(C(n, 2), k)]` with `f(x) = x H_b(k / x)`: the second bracket is Stirling's
error, the first the replacement error. -/
private lemma entr_diag (n e : ℕ) (he : Even e) (hk : e / 2 ≤ n.choose 2) :
    0 ≤ 1 / 2 * (((n * n : ℕ) : ℝ) * Real.binEntropy ((e : ℝ) / ((n * n : ℕ) : ℝ))) -
        Real.log ((n.choose 2).choose (e / 2)) ∧
    1 / 2 * (((n * n : ℕ) : ℝ) * Real.binEntropy ((e : ℝ) / ((n * n : ℕ) : ℝ))) -
        Real.log ((n.choose 2).choose (e / 2)) ≤
      Real.log ((n : ℝ) ^ 2 / 2 + 1) + diagReplacementError n (e / 2) := by
  set k := e / 2 with hkdef
  have hek : (e : ℝ) = 2 * k := by exact_mod_cast (Nat.two_mul_div_two_of_even he).symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by simpa using hk
    simp [this, diagReplacementError]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set X : ℝ := (n : ℝ) ^ 2 / 2 with hXdef
  have hX : 0 < X := by positivity
  have hfX : 1 / 2 * (((n * n : ℕ) : ℝ) * Real.binEntropy ((e : ℝ) / ((n * n : ℕ) : ℝ))) =
      entrF k X := by
    have h1 : ((n * n : ℕ) : ℝ) = 2 * X := by push_cast; rw [hXdef]; ring
    have h2 : (e : ℝ) / ((n * n : ℕ) : ℝ) = k / X := by rw [h1, hek]; field_simp
    rw [h2, h1, ← mul_binEntropy_eq_entrF _ hX.ne']
    ring
  set Cr : ℝ := (n.choose 2 : ℝ) with hCrdef
  have hC : Cr = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hCX : Cr ≤ X := by rw [hC, hXdef]; nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkC : (k : ℝ) ≤ Cr := Nat.cast_le.2 hk
  have hfC : Cr * Real.binEntropy (k / Cr) = entrF k Cr := by
    rcases (hk0.trans hkC).lt_or_eq with hCp | hC0
    · exact mul_binEntropy_eq_entrF _ hCp.ne'
    · rw [← hC0] at hkC ⊢
      obtain hk' : (k : ℝ) = 0 := le_antisymm hkC hk0
      rw [hk', zero_mul, entrF_zero]
  obtain ⟨b1, b2⟩ := Nat.log_choose_le_mul_binEntropy hk
  rw [← hCrdef, hfC] at b1 b2
  have hmono := entrF_mono hk0 hkC hCX hX
  have hlog : Real.log (Cr + 1) ≤ Real.log (X + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [hfX]
  refine ⟨by linarith, ?_⟩
  have hrepl : entrF k X - entrF k Cr ≤ diagReplacementError n k := by
    have hc := entrF_diag_le_log n hk0 hkC
    rw [diagReplacementError]
    split_ifs with hlt
    · refine le_min ?_ hc
      have hlt' : (k : ℝ) < Cr := Nat.cast_lt.2 hlt
      have ht := entrF_le_tangent hk0 hlt' (hlt'.trans_le hCX)
      have hd : X - Cr = n / 2 := by rw [hC, hXdef]; ring
      rw [Real.log_div (by linarith) (by linarith)]
      rw [← hCrdef]
      nlinarith
    · exact hc
  linarith


section Graph

variable {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (b : Fin N → Fin B)

private lemma entr_blockMatrix_eq (r s : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r s = ∑ i ∈ univ.filter (fun i => b i = r),
      ∑ j ∈ univ.filter (fun j => b j = s), if G.Adj i j then 1 else 0 := rfl

/-- The block matrix of a simple graph is symmetric. -/
private lemma entr_blockMatrix_symm (r s : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r s = blockMatrix (G.adjMatrix ℕ) b s r := by
  rw [entr_blockMatrix_eq, entr_blockMatrix_eq, Finset.sum_comm]
  simp_rw [G.adj_comm]

/-- `e_rs ≤ n_r n_s` for the block matrix of a simple graph. -/
private lemma entr_blockMatrix_le (r s : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r s ≤ blockSizes b r * blockSizes b s := by
  rw [entr_blockMatrix_eq, blockSizes, blockSizes, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> simp

/-- `e_rr` is even: each edge inside block `r` is counted twice. -/
private lemma entr_blockMatrix_diag_even (r : Fin B) :
    Even (blockMatrix (G.adjMatrix ℕ) b r r) := by
  set S := univ.filter fun i => b i = r
  have hsplit : ∀ i j, (if G.Adj i j then 1 else 0 : ℕ) =
      (if i < j ∧ G.Adj i j then 1 else 0) + (if j < i ∧ G.Adj i j then 1 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, true_and, false_and, ite_false, add_zero]
    · simp
    · simp only [h, h.not_gt, true_and, false_and, ite_false, zero_add]
  have hT : ∑ i ∈ S, ∑ j ∈ S, (if j < i ∧ G.Adj i j then 1 else 0 : ℕ) =
      ∑ i ∈ S, ∑ j ∈ S, (if i < j ∧ G.Adj i j then 1 else 0 : ℕ) := by
    rw [Finset.sum_comm]
    simp_rw [G.adj_comm]
  refine ⟨∑ i ∈ S, ∑ j ∈ S, (if i < j ∧ G.Adj i j then 1 else 0 : ℕ), ?_⟩
  rw [entr_blockMatrix_eq]
  simp_rw [hsplit _ _, Finset.sum_add_distrib]
  rw [hT]

/-- `e_rr ≤ n_r (n_r - 1)`: no self-loops. -/
private lemma entr_blockMatrix_diag_le (r : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r r ≤ blockSizes b r * (blockSizes b r - 1) := by
  rw [entr_blockMatrix_eq, blockSizes, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_erase _ (f := fun j => if G.Adj i j then 1 else 0) (a := i) (by simp),
    ← Finset.card_erase_of_mem hi, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> simp

/-- `e_rr / 2 ≤ C(n_r, 2)`. -/
private lemma entr_blockMatrix_diag_half_le (r : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r r / 2 ≤ (blockSizes b r).choose 2 := by
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (entr_blockMatrix_diag_le G b r)

end Graph

/-- `∑_rs h_rs = 2 ∑_{r > s} h_rs + ∑_r h_rr` for a symmetric `h`. -/
private lemma entr_sum_symm {B : ℕ} (h : Fin B → Fin B → ℝ) (hs : ∀ r s, h r s = h s r) :
    ∑ r, ∑ s, h r s = 2 * ∑ r, ∑ s ∈ univ.filter (· < r), h r s + ∑ r, h r r := by
  have hsplit : ∀ r s, h r s = (if s < r then h r s else 0) + (if r < s then h r s else 0) +
      (if r = s then h r s else 0) := by
    intro r s
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · simp [hrs, hrs.not_gt, hrs.ne]
    · simp
    · simp [hrs, hrs.not_gt, hrs.ne']
  have h2 : ∑ r, ∑ s, (if r < s then h r s else 0) = ∑ r, ∑ s, (if s < r then h r s else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hs]
  have h3 : ∑ r, ∑ s, h r s = ∑ r, ∑ s, ((if s < r then h r s else 0) +
      (if r < s then h r s else 0) + (if r = s then h r s else 0)) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hsplit r s
  rw [h3]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h2]
  simp only [Finset.sum_filter]
  ring

/-- The sum over the pairs `r ≥ s` splits into the pairs `r > s` and the diagonal. -/
private lemma entr_sum_blockPair {B : ℕ} (F : Fin B × Fin B → ℝ) :
    ∑ x : BlockPair B, F x.1 = ∑ r, ∑ s ∈ univ.filter (· < r), F (r, s) + ∑ r, F (r, r) := by
  rw [← Finset.sum_subtype (univ.filter fun p : Fin B × Fin B => p.2 ≤ p.1) (by simp) F,
    Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : ∀ s, (if s ≤ r then F (r, s) else 0) =
      (if s < r then F (r, s) else 0) + (if r = s then F (r, s) else 0) := by
    intro s
    rcases lt_trichotomy s r with hsr | rfl | hsr
    · simp [hsr, hsr.le, hsr.ne']
    · simp
    · simp [hsr.not_ge, hsr.not_gt, hsr.ne]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_filter]

/-- **Eq. (1)** (`peixoto2014-hierarchical:eq:st`), cited from Peixoto 2012 (`peixoto2012:eq:ss`),
"assuming `n_r ≫ 1`": for the block matrix of a simple graph, the closed form exceeds the exact
entropy by at most `∑_{r ≥ s} ln(M_rs + 1)` plus the diagonal replacement errors. Proved by the
argument of Peixoto 2012's Eq. (5), the entropy bounds of each binomial coefficient of
`Ω_t` (`Nat.log_choose_le_mul_binEntropy`), with the diagonal factors `C(C(n_r, 2), e_rr / 2)`
compared with `(n_r^2 / 2) H_b(e_rr / n_r^2)` directly. Its error term differs from that of
`Peixoto2012.equation5`: smaller for sparse diagonal blocks, larger for nearly complete ones. -/
theorem denseEntropyT_sub_entropyT {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    0 ≤ denseEntropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) -
        entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) ∧
      denseEntropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) -
          entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) ≤
        ∑ x : BlockPair B, Real.log (pairSlots (blockSizes b) x + 1) +
          ∑ r, diagReplacementError (blockSizes b r)
            (blockMatrix (G.adjMatrix ℕ) b r r / 2) := by
  set e := blockMatrix (G.adjMatrix ℕ) b with he
  set n := blockSizes b with hn
  have hle : ∀ r s, e r s ≤ n r * n s := entr_blockMatrix_le G b
  have hsym : ∀ r s, e r s = e s r := entr_blockMatrix_symm G b
  have hev : ∀ r, Even (e r r) := entr_blockMatrix_diag_even G b
  have hhalf : ∀ r, e r r / 2 ≤ (n r).choose 2 := entr_blockMatrix_diag_half_le G b
  set h : Fin B → Fin B → ℝ := fun r s =>
    ((n r * n s : ℕ) : ℝ) * Real.binEntropy ((e r s : ℝ) / ((n r * n s : ℕ) : ℝ)) with hh
  have hdense : denseEntropyT e n =
      ∑ r, ∑ s ∈ univ.filter (· < r), h r s + ∑ r, 1 / 2 * h r r := by
    have hs := entr_sum_symm h (fun r s => by simp only [hh]; rw [hsym, Nat.mul_comm])
    have hd : denseEntropyT e n = 1 / 2 * ∑ r, ∑ s, h r s := rfl
    rw [hd, hs, ← Finset.mul_sum]
    ring
  have hentropy : entropyT e n =
      ∑ r, ∑ s ∈ univ.filter (· < r), Real.log ((n r * n s).choose (e r s) : ℕ) +
        ∑ r, Real.log (((n r).choose 2).choose (e r r / 2) : ℕ) := by
    have hne1 : ∀ r, ∀ s, (((n r * n s).choose (e r s) : ℕ) : ℝ) ≠ 0 := fun r s =>
      Nat.cast_ne_zero.2 (Nat.choose_pos (hle r s)).ne'
    have hne2 : ∀ r, ((((n r).choose 2).choose (e r r / 2) : ℕ) : ℝ) ≠ 0 := fun r =>
      Nat.cast_ne_zero.2 (Nat.choose_pos (hhalf r)).ne'
    rw [entropyT, omegaT, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun r _ => by
        rw [Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => hne1 r s)
      (Finset.prod_ne_zero_iff.2 fun r _ => hne2 r)]
    rw [Real.log_prod fun r _ => by
        rw [Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => hne1 r s,
      Real.log_prod fun r _ => hne2 r]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, Real.log_prod fun s _ => hne1 r s]
  have hpairs : ∑ x : BlockPair B, Real.log (pairSlots n x + 1) =
      ∑ r, ∑ s ∈ univ.filter (· < r), Real.log (((n r * n s : ℕ) : ℝ) + 1) +
        ∑ r, Real.log ((n r : ℝ) ^ 2 / 2 + 1) := by
    have := entr_sum_blockPair (fun p : Fin B × Fin B =>
      Real.log ((if p.1 = p.2 then (n p.1 : ℝ) ^ 2 / 2 else (n p.1 : ℝ) * n p.2) + 1))
    refine this.trans ?_
    simp only [ite_true]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_filter] at hs
    simp only [hs.2.ne', ite_false, Nat.cast_mul]
  have hoff : ∀ r s, 0 ≤ h r s - Real.log ((n r * n s).choose (e r s) : ℕ) ∧
      h r s - Real.log ((n r * n s).choose (e r s) : ℕ) ≤ Real.log (((n r * n s : ℕ) : ℝ) + 1) := by
    intro r s
    obtain ⟨h1, h2⟩ := Nat.log_choose_le_mul_binEntropy (hle r s)
    exact ⟨by simp only [hh]; linarith, by simp only [hh]; linarith⟩
  have hdiag : ∀ r, 0 ≤ 1 / 2 * h r r - Real.log (((n r).choose 2).choose (e r r / 2) : ℕ) ∧
      1 / 2 * h r r - Real.log (((n r).choose 2).choose (e r r / 2) : ℕ) ≤
        Real.log ((n r : ℝ) ^ 2 / 2 + 1) + diagReplacementError (n r) (e r r / 2) :=
    fun r => entr_diag (n r) (e r r) (hev r) (hhalf r)
  rw [hdense, hentropy, hpairs]
  have key : ∑ r, ∑ s ∈ univ.filter (· < r), h r s + ∑ r, 1 / 2 * h r r -
      (∑ r, ∑ s ∈ univ.filter (· < r), Real.log ((n r * n s).choose (e r s) : ℕ) +
        ∑ r, Real.log (((n r).choose 2).choose (e r r / 2) : ℕ)) =
      ∑ r, ∑ s ∈ univ.filter (· < r), (h r s - Real.log ((n r * n s).choose (e r s) : ℕ)) +
        ∑ r, (1 / 2 * h r r - Real.log (((n r).choose 2).choose (e r r / 2) : ℕ)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [key]
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => (hoff r s).1)
      (Finset.sum_nonneg fun r _ => (hdiag r).1)
  · refine (add_le_add (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => (hoff r s).2)
      (Finset.sum_le_sum fun r _ => (hdiag r).2)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    ring

/-- **Eq. (C3)** (`peixoto2014-hierarchical:eq:st_s_a`), cited from Peixoto 2012
(`peixoto2012:eq:sss`, its theorem `Peixoto2012.equation7`), "in the sparse limit,
`e_rs ≪ n_r n_s`": the sparse form exceeds Eq. (1) by at most
`(1/2) ∑_rs e_rs^2 / (n_r n_s)`. -/
theorem sparseEntropyT_sub_denseEntropyT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ)
    (n : Fin B → ℕ) (hle : ∀ r s, e r s ≤ n r * n s) :
    0 ≤ sparseEntropyT (fun r s => (e r s : ℝ)) (fun r => n r) - denseEntropyT e n ∧
      sparseEntropyT (fun r s => (e r s : ℝ)) (fun r => n r) - denseEntropyT e n ≤
        (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  have h := Peixoto2012.equation7 n (e := e) hle
  have hc : Peixoto2012.compactSimple n e = denseEntropyT e n := by
    simp only [Peixoto2012.compactSimple, denseEntropyT, Nat.cast_mul]
  have hs : Peixoto2012.sparseSimple n e =
      sparseEntropyT (fun r s => (e r s : ℝ)) (fun r => n r) := by
    simp only [Peixoto2012.sparseSimple, Peixoto2012.undirectedEdges, Peixoto2012.edgeLogSum,
      sparseEntropyT]
  rw [hc, hs] at h
  constructor <;> linarith [h.1, h.2]

end Peixoto2014Hierarchical

end
