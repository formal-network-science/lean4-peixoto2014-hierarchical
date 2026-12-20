module

public import Peixoto2014Hierarchical.ModelSelection
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
public import Peixoto2014Hierarchical.Basic.InformationTheory.MethodOfTypes
public import Peixoto2014Hierarchical.Basic.Analysis.SpecialFunctions.LogFactorial

/-! # Appendix A: Bayesian model selection

* The dense likelihood, Eq. (A1) (with the exponent `(n_r n_s - e_rs)/2`; the paper prints
  `n_r n_r`), is maximized by `p_rs = e_rs / (n_r n_s)`, with maximum `e^{-S_t}`, `S_t` the closed
  form of Eq. (1) (`denseLikelihood_isGreatest`).
* The integrated likelihood, defined as the product (A5) of the two integrals of Eq. (A4), is the
  joint integral (A3) (`integratedLikelihood_eq_joint`, by `setIntegral_prod_mul_eq`).
* With the flat Dirichlet prior on the block probabilities, `ln P({b_i} | B) = -L^0_t`,
  Eq. (A6) (`log_partitionPrior`).
* With the flat prior on `p_rs`, the integrated dense likelihood is a product of Beta integrals,
  Eq. (A7) (with `C(n_r^2 / 2, e_rr / 2)` for the printed `C(n_r^2, e_rr / 2)`, and the bracket
  `-∑ [ln C + ln(M + 1)]` for the printed `-∑ ln C + ln(M + 1)`;
  `log_denseIntegratedLikelihood`). In Eq. (A8) the first term is exact up to
  `O(∑_{r ≥ s} ln M_rs)`, with `M_rs` the numbers of node pairs
  (`denseIntegratedLikelihood_bounds`), and `∑_{r ≥ s} ln(M_rs + 1)` is `(B + 1) ∑_r ln n_r` up to
  `O(B^2)` (`sum_log_pairCounts`); but the second term `-(B + 1) ∑_r ln n_r` is wrong in the dense
  regime, where the edge fractions stay inside `(0, 1)`: there
  `ln P = -(1/2) ∑ n_r n_s H_b - ((B + 1)/2) ∑_r ln n_r + o(ln n)`
  (`denseIntegratedLikelihood_dense_tendsto`).
* A finer partition never has a smaller maximum likelihood (`denseEntropyT_le_comp`).
* The flat prior on `p_rs` makes typical networks dense, `<k> = N/2` at `p_rs = 1/2`
  (`avgDegree_half`).
* The sparse likelihood, Eq. (A9), has its maximum at `q_rs = m_rs / E`, within
  `ln ((K, E))` below `-S_t` (`sparseLikelihood_max_bounds`).
* With the flat Dirichlet prior on `q_rs`, Eqs. (A10)-(A11), the integrated likelihood is
  `[Ω ((((B, 2)), E))]^{-1}` (`sparseIntegratedLikelihood`), and BMS and MDL agree exactly:
  `ln P(G, {b_i} | B) = -Σ_{L=1}` (`log_integratedLikelihood`), that is
  `P(G, {b_i} | B) = exp(-Σ_{L=1})` (`integratedLikelihood_eq_exp`).
* Both penalties of the dense case, measured from the exact entropies, grow as
  `B(B + 1) ln N + N ln B` up to `O(B ln N)` (`penalty_mdl_tendsto`, `penalty_bms_tendsto`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Filter Topology MeasureTheory

/-! ### Sums over the pairs of blocks, and the counts of a graph -/

/-- A product over the ordered pairs of blocks is a product over the pairs `r ≥ s`, the factors
of `(r, s)` and `(s, r)` grouped for `r ≠ s`. -/
@[to_additive /-- A sum over the ordered pairs of blocks is a sum over the pairs `r ≥ s`, the
terms of `(r, s)` and `(s, r)` grouped for `r ≠ s`. -/]
theorem appA_prod_prod_eq_prod_blockPair {M : Type*} [CommMonoid M] {B : ℕ}
    (F : Fin B → Fin B → M) :
    ∏ r, ∏ s, F r s = ∏ x : BlockPair B,
      if x.1.1 = x.1.2 then F x.1.1 x.1.1 else F x.1.1 x.1.2 * F x.1.2 x.1.1 := by
  have h1 : ∏ x : BlockPair B, (if x.1.1 = x.1.2 then F x.1.1 x.1.1 else
      F x.1.1 x.1.2 * F x.1.2 x.1.1) =
      (∏ x : BlockPair B, F x.1.1 x.1.2) *
        ∏ x : BlockPair B, if x.1.1 = x.1.2 then 1 else F x.1.2 x.1.1 := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [h, mul_one]
    · rfl
  rw [h1, ← Fintype.prod_prod_type', ← Fintype.prod_subtype_mul_prod_subtype
    (fun p : Fin B × Fin B => p.2 ≤ p.1)]
  congr 1
  rw [← Finset.prod_subtype (univ.filter fun p : Fin B × Fin B => p.2 ≤ p.1) (by simp)
      (fun p => if p.1 = p.2 then 1 else F p.2 p.1),
    ← Finset.prod_subtype (univ.filter fun p : Fin B × Fin B => ¬ p.2 ≤ p.1) (by simp)
      (fun p => F p.1 p.2),
    prod_ite, prod_const_one, one_mul, filter_filter]
  refine prod_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap, not_le,
      Fin.le_def, Fin.ext_iff] at hp ⊢
    omega
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap, not_le,
      Fin.le_def, Fin.ext_iff] at hp ⊢
    omega
  · intro p _
    rfl

/-- The pairs of blocks `r ≥ s` number `∑_r (r + 1) = B (B + 1) / 2 = ((B, 2))`. -/
theorem appA_card_blockPair (B : ℕ) : Fintype.card (BlockPair B) = B.multichoose 2 := by
  have h1 : Fintype.card (BlockPair B) = ∑ r : Fin B, ((r : ℕ) + 1) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [← card_filter, ← Fin.card_Iic]
    congr 1
    ext s
    simp
  have h2 : ∑ r : Fin B, ((r : ℕ) + 1) = ∑ i ∈ range (B + 1), i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1), sum_range_succ']
    simp
  rw [h1, h2, Finset.sum_range_id, Nat.multichoose_eq, show B + 2 - 1 = B + 1 by omega,
    Nat.choose_two_right]

/-- `2 K = B^2 + B` for the number `K` of pairs of blocks `r ≥ s`. -/
theorem appA_two_mul_card_blockPair (B : ℕ) : 2 * Fintype.card (BlockPair B) = B * B + B := by
  rw [appA_card_blockPair, Nat.multichoose_eq, show B + 2 - 1 = B + 1 by omega,
    Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.two_mul_div_two_of_even (by rw [mul_comm]; exact Nat.even_mul_succ_self B)]
  ring

/-- Each block appears in `B + 1` of the pairs `r ≥ s`, counted with multiplicity:
`∑_{r ≥ s} (g_r + g_s) = (B + 1) ∑_r g_r`. -/
theorem appA_sum_blockPair_add {B : ℕ} (g : Fin B → ℝ) :
    ∑ x : BlockPair B, (g x.1.1 + g x.1.2) = (B + 1) * ∑ r, g r := by
  have h1 := appA_sum_sum_eq_sum_blockPair (B := B) fun r _ => g r
  have h2 := appA_sum_sum_eq_sum_blockPair (B := B) fun r s => if r = s then g r else 0
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ,
    ite_true] at h1 h2
  rw [add_mul, one_mul, mul_sum, h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.1.1 = x.1.2
  · simp [h]
  · simp [h, Ne.symm h]

/-- The block matrix of a graph is symmetric. -/
theorem appA_blockMatrix_isSymm {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) : (blockMatrix (G.adjMatrix ℕ) b).IsSymm := by
  refine Matrix.IsSymm.ext fun r s => ?_
  simp only [blockMatrix]
  refine Finset.sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  exact G.isSymm_adjMatrix.apply i j

/-- For a symmetric array with zero diagonal, the sum over a square block of indices is even:
`∑_{i, j ∈ S} A_ij = 2 ∑_{i > j ∈ S} A_ij`. -/
theorem appA_even_sum_sum {N : ℕ} (A : Fin N → Fin N → ℕ) (hA : ∀ i j, A i j = A j i)
    (h0 : ∀ i, A i i = 0) (S : Finset (Fin N)) : Even (∑ i ∈ S, ∑ j ∈ S, A i j) := by
  let F : Fin N → Fin N → ℕ := fun i j => if i ∈ S ∧ j ∈ S then A i j else 0
  have hF : ∑ i ∈ S, ∑ j ∈ S, A i j = ∑ i, ∑ j, F i j := by
    rw [← Finset.sum_subset (subset_univ S) (fun i _ hi => ?_)]
    · refine sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_subset (subset_univ S) (fun j _ hj => ?_)]
      · exact sum_congr rfl fun j hj => by simp [F, hi, hj]
      · simp [F, hj]
    · exact sum_eq_zero fun j _ => by simp [F, hi]
  rw [hF, appA_sum_sum_eq_sum_blockPair]
  refine ⟨∑ x : BlockPair N, if x.1.1 = x.1.2 then 0 else F x.1.1 x.1.2, ?_⟩
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.1.1 = x.1.2
  · simp [h, F, h0]
  · simp only [h, ite_false, F]
    rw [hA x.1.2 x.1.1]
    congr 1
    exact if_congr and_comm rfl rfl

/-- The diagonal entries of the block matrix of a graph are even. -/
theorem appA_even_blockMatrix_diag {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r : Fin B) : Even (blockMatrix (G.adjMatrix ℕ) b r r) :=
  appA_even_sum_sum (fun i j => G.adjMatrix ℕ i j) (fun i j => G.isSymm_adjMatrix.apply j i)
    (fun i => by simp) _

/-- For a symmetric block matrix with even diagonal, `2 ∑_{r ≥ s} m_rs = ∑_rs e_rs`. -/
theorem appA_two_mul_sum_pairCount {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) : 2 * ∑ x, pairCount e x = ∑ r, ∑ s, e r s := by
  rw [show ∑ r, ∑ s, e r s = _ from appA_sum_sum_eq_sum_blockPair (fun r s => e r s), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold pairCount
  split_ifs with h
  · exact Nat.two_mul_div_two_of_even (hd _)
  · rw [he.apply x.1.1 x.1.2, two_mul]

/-- The edge counts `m_rs` of the pairs `r ≥ s` of a graph add up to its number of edges. -/
theorem appA_sum_pairCount {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) : ∑ x, pairCount (blockMatrix (G.adjMatrix ℕ) b) x = #G.edgeFinset := by
  have h := appA_two_mul_sum_pairCount _ (appA_blockMatrix_isSymm G b)
    (appA_even_blockMatrix_diag G b)
  rw [sum_blockMatrix, sum_adjMatrix] at h
  omega

/-- A graph has at most `n_r n_s` edge ends from block `r` to block `s`. -/
theorem appA_blockMatrix_le {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r s : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r s ≤ blockSizes b r * blockSizes b s := by
  unfold blockMatrix blockSizes
  rw [card_eq_sum_ones, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [one_mul, card_eq_sum_ones]
  refine sum_le_sum fun j _ => ?_
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Inside a block of `n_r` nodes a graph has at most `n_r (n_r - 1)` edge ends. -/
theorem appA_blockMatrix_diag_le {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r r ≤ blockSizes b r * (blockSizes b r - 1) := by
  unfold blockMatrix blockSizes
  calc _ ≤ ∑ i ∈ univ.filter (fun i => b i = r), (#(univ.filter fun i => b i = r) - 1) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sum_erase _ (by simp : G.adjMatrix ℕ i i = 0), ← card_erase_of_mem hi,
          card_eq_sum_ones]
        refine sum_le_sum fun j _ => ?_
        rw [SimpleGraph.adjMatrix_apply]
        split_ifs <;> simp
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- The number of graphs `Ω` with the block matrix and the block sizes of a graph is positive. -/
theorem appA_omegaT_pos {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) : 0 < omegaT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) := by
  unfold omegaT
  refine Nat.mul_pos (prod_pos fun r _ => prod_pos fun s _ =>
    Nat.choose_pos (appA_blockMatrix_le G b r s)) (prod_pos fun r _ => Nat.choose_pos ?_)
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (appA_blockMatrix_diag_le G b r)

/-! ### Dirichlet integrals, Gibbs' inequality and multisets -/

/-- The Dirichlet integral with natural exponents over the standard simplex:
`∫ ∏_i p_i^{k_i} = ∏_i k_i! / (∑_i k_i + |ι| - 1)!`. -/
theorem appA_simplexIntegral_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (k : ι → ℕ) :
    simplexIntegral i₀ (fun p => ∏ i, p i ^ k i) =
      (∏ i, ((k i).factorial : ℝ)) / ((∑ i, k i + Fintype.card ι - 1).factorial : ℝ) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have h := integral_lowerSimplex_rpow_of_ne i₀ (fun i => (k i : ℝ) + 1)
    (fun i => by positivity) (c := 1) one_pos
  have hsum : ∑ i, ((k i : ℝ) + 1) = ((∑ i, k i + Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), sum_add_distrib]
    push_cast
    simp
  simp only [add_sub_cancel_right, hsum, Real.Gamma_nat_eq_factorial, Real.rpow_natCast,
    one_pow, one_mul] at h
  rw [← h]
  unfold simplexIntegral
  refine setIntegral_congr_fun (measurableSet_lowerSimplex _ 1) fun x _ => ?_
  simp only
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    simp [simplexPoint, j.2]
  · simp [simplexPoint]

/-- Gibbs' inequality in the form `k (ln t - ln (k / M)) ≤ t M - k`, for `k ≥ 0` and
`t, M > 0` (from `ln y ≤ y - 1`). -/
theorem appA_mul_log_sub_le {k t M : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (hM : 0 < M) :
    k * (Real.log t - Real.log (k / M)) ≤ t * M - k := by
  rcases hk.lt_or_eq with hk | rfl
  · have h := Real.log_le_sub_one_of_pos (show 0 < t * M / k by positivity)
    rw [Real.log_div (by positivity) hk.ne', Real.log_mul ht.ne' hM.ne'] at h
    rw [Real.log_div hk.ne' hM.ne']
    have : k * (t * M / k - 1) = t * M - k := by field_simp
    nlinarith
  · simp only [zero_mul, sub_zero]
    positivity

/-- Gibbs' inequality: on the simplex, `∏_i q_i^{m_i}` is largest at `q_i = m_i / ∑ m`. -/
theorem appA_prod_pow_le_prod_div_pow {ι : Type*} [Fintype ι] (m : ι → ℕ) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i ≤ 1) :
    ∏ i, q i ^ m i ≤ ∏ i, ((m i : ℝ) / (∑ j, m j : ℕ)) ^ m i := by
  have hR : 0 ≤ ∏ i, ((m i : ℝ) / (∑ j, m j : ℕ)) ^ m i :=
    prod_nonneg fun i _ => by positivity
  by_cases hz : ∃ i, q i = 0 ∧ m i ≠ 0
  · obtain ⟨i, hi, hm⟩ := hz
    rw [prod_eq_zero (mem_univ i) (by rw [hi, zero_pow hm])]
    exact hR
  push Not at hz
  have hpos : ∀ i, 0 < q i ^ m i := by
    intro i
    rcases (hq i).lt_or_eq with h | h
    · positivity
    · rw [← h, hz i h.symm, pow_zero]; exact one_pos
  have hL : 0 < ∏ i, q i ^ m i := prod_pos fun i _ => hpos i
  have hR' : 0 < ∏ i, ((m i : ℝ) / (∑ j, m j : ℕ)) ^ m i :=
    prod_pos fun i _ => Finset.div_sum_pow_pos univ m (mem_univ i)
  rw [← Real.log_le_log_iff hL hR', Real.log_prod (fun i _ => (hpos i).ne'),
    Real.log_prod (fun i _ => (Finset.div_sum_pow_pos univ m (mem_univ i)).ne'),
    ← sub_nonpos, ← sum_sub_distrib]
  simp_rw [Real.log_pow, ← mul_sub]
  set M : ℝ := ((∑ j, m j : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  calc ∑ i, (m i : ℝ) * (Real.log (q i) - Real.log ((m i : ℝ) / M))
      ≤ ∑ i, (q i * M - m i) := sum_le_sum fun i _ => by
        rcases (m i).eq_zero_or_pos with h | h
        · rw [h, Nat.cast_zero, zero_mul, sub_zero]; exact mul_nonneg (hq i) hM
        · have hqi : 0 < q i := (hq i).lt_of_ne (fun h' => h.ne' (hz i h'.symm))
          have hMpos : 0 < M := by
            have : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
            simp only [M]; exact_mod_cast h.trans_le this
          exact appA_mul_log_sub_le (Nat.cast_nonneg _) hqi hMpos
    _ = (∑ i, q i) * M - M := by rw [sum_sub_distrib, sum_mul]; simp [M]
    _ ≤ 0 := by nlinarith

/-- `L! E! / (L + E)! = ((L + 1, E))⁻¹`. -/
theorem appA_factorial_mul_div_eq_inv_multichoose (L E : ℕ) :
    (L.factorial : ℝ) * E.factorial / (L + E).factorial =
      (((L + 1).multichoose E : ℕ) : ℝ)⁻¹ := by
  have h := Nat.add_choose_mul_factorial_mul_factorial L E
  rw [Nat.multichoose_eq, show L + 1 + E - 1 = L + E by omega]
  have hL : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  have hE : (0 : ℝ) < E.factorial := by exact_mod_cast E.factorial_pos
  have h' : (((L + E).choose E : ℕ) : ℝ) * L.factorial * E.factorial = (L + E).factorial := by
    exact_mod_cast h
  rw [← h']
  have : (0 : ℝ) < ((L + E).choose E : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp

/-- `((K, E)) > 0` for `K ≥ 1`. -/
theorem appA_multichoose_pos {K : ℕ} (hK : 1 ≤ K) (E : ℕ) : 0 < K.multichoose E := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)


/-! ### Binary entropy, the log-sum inequality and Beta integrals -/

/-- `H_b(p) = -p ln p - (1 - p) ln(1 - p)`. -/
theorem appA_binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- The log-sum inequality: for `a_i ≥ 0`, `b_i ≥ 0`, and `a_i = 0` wherever `b_i = 0`,
`(∑ a) ln((∑ a) / (∑ b)) ≤ ∑ a_i ln(a_i / b_i)` (Jensen's inequality for the convex function
`t ↦ t ln t`, with weights `b_i / ∑ b` at the points `a_i / b_i`). -/
theorem appA_logSum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  classical
  set A := ∑ i ∈ s, a i
  set Bs := ∑ i ∈ s, b i
  set t := s.filter fun i => b i ≠ 0
  -- the indices with `b_i = 0` contribute nothing
  have hA : ∑ i ∈ t, a i = A := by
    rw [sum_filter_of_ne fun i hi h => ?_]
    exact fun hb0 => h (hab i hi hb0)
  have hR : ∑ i ∈ t, a i * Real.log (a i / b i) = ∑ i ∈ s, a i * Real.log (a i / b i) := by
    rw [sum_filter_of_ne fun i hi h => ?_]
    exact fun hb0 => h (by rw [hab i hi hb0, zero_mul])
  have hBt : ∑ i ∈ t, b i = Bs := by
    rw [sum_filter_of_ne fun i _ h => h]
  rcases (sum_nonneg hb : 0 ≤ Bs).lt_or_eq with hB | hB
  · have hJ := Real.convexOn_mul_log.map_sum_le (t := t) (w := fun i => b i / Bs)
      (p := fun i => a i / b i) (fun i hi => div_nonneg (hb i (mem_filter.mp hi).1) hB.le)
      (by rw [← sum_div, hBt, div_self hB.ne'])
      (fun i hi => Set.mem_Ici.mpr (div_nonneg (ha i (mem_filter.mp hi).1)
        (hb i (mem_filter.mp hi).1)))
    have h1 : ∑ i ∈ t, (b i / Bs) • (a i / b i) = A / Bs := by
      rw [← hA, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [smul_eq_mul]
      field_simp [(mem_filter.mp hi).2]
    have h2 : ∑ i ∈ t, (b i / Bs) • (a i / b i * Real.log (a i / b i)) =
        (∑ i ∈ t, a i * Real.log (a i / b i)) / Bs := by
      rw [sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [smul_eq_mul]
      field_simp [(mem_filter.mp hi).2]
    rw [h1, h2, hR, le_div_iff₀ hB] at hJ
    have hB' : Bs ≠ 0 := ne_of_gt hB
    calc A * Real.log (A / Bs) = A / Bs * Real.log (A / Bs) * Bs := by field_simp
      _ ≤ _ := hJ
  · have hb0 : ∀ i ∈ s, b i = 0 := (sum_eq_zero_iff_of_nonneg hb).mp hB.symm
    have h0 : ∀ i ∈ s, a i = 0 := fun i hi => hab i hi (hb0 i hi)
    rw [show A = 0 from sum_eq_zero h0, zero_mul,
      sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]]

/-- `x H_b(y / x) = -(y ln(y / x) + (x - y) ln((x - y) / x))`. -/
theorem appA_mul_binEntropy_div (x y : ℝ) :
    x * Real.binEntropy (y / x) =
      -(y * Real.log (y / x) + (x - y) * Real.log ((x - y) / x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [appA_binEntropy_eq, show 1 - y / x = (x - y) / x by field_simp]
    field_simp
    ring

/-- `(x, y) ↦ x H_b(y / x)` is superadditive on `0 ≤ y ≤ x`, by the log-sum inequality. -/
theorem appA_sum_mul_binEntropy_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) :
    ∑ i ∈ s, x i * Real.binEntropy (y i / x i) ≤
      (∑ i ∈ s, x i) * Real.binEntropy ((∑ i ∈ s, y i) / ∑ i ∈ s, x i) := by
  have hx : ∀ i ∈ s, 0 ≤ x i := fun i hi => (hy i hi).trans (hyx i hi)
  have h1 := appA_logSum s y x hy hx fun i hi h => le_antisymm (h ▸ hyx i hi) (hy i hi)
  have h2 := appA_logSum s (fun i => x i - y i) x (fun i hi => sub_nonneg.mpr (hyx i hi)) hx
    fun i hi h => by
      have := hyx i hi; have := hy i hi; linarith
  simp only [sum_sub_distrib] at h2
  simp_rw [appA_mul_binEntropy_div]
  rw [sum_neg_distrib, sum_add_distrib]
  linarith

/-- The increment of `x ↦ x H_b(m / x)` is at most that of its tangent at `x`:
`y H_b(m / y) - x H_b(m / x) ≤ (y - x) ln(x / (x - m))` for `0 ≤ m < x ≤ y` (concavity, from the
log-sum inequality). -/
theorem appA_mul_binEntropy_sub_le {m x y : ℝ} (hm : 0 ≤ m) (hmx : m < x) (hxy : x ≤ y) :
    y * Real.binEntropy (m / y) - x * Real.binEntropy (m / x) ≤
      (y - x) * Real.log (x / (x - m)) := by
  rcases hm.lt_or_eq with hm | rfl
  · have hx : 0 < x := hm.trans hmx
    have hy : 0 < y := hx.trans_le hxy
    have hxm : 0 < x - m := by linarith
    have hym : 0 < y - m := by linarith
    have h := appA_logSum univ ![y - m, m] ![x - m, m]
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (fun i _ h => by fin_cases i <;> simp at h ⊢ <;> linarith)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_add_cancel, div_self hm.ne', Real.log_one, mul_zero, add_zero] at h
    rw [appA_mul_binEntropy_div, appA_mul_binEntropy_div]
    rw [Real.log_div hy.ne' hx.ne', Real.log_div hym.ne' hxm.ne'] at h
    rw [Real.log_div hm.ne' hy.ne', Real.log_div hym.ne' hy.ne', Real.log_div hm.ne' hx.ne',
      Real.log_div hxm.ne' hx.ne', Real.log_div hx.ne' hxm.ne']
    nlinarith
  · simp

/-- The maximum of `p^a (1 - p)^{M - a}` is attained at `p = a / M`, where it is
`e^{-M H_b(a / M)}`. -/
theorem appA_rpow_mul_rpow_eq {a M : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) :
    (a / M) ^ a * (1 - a / M) ^ (M - a) = Real.exp (-(M * Real.binEntropy (a / M))) := by
  rcases ha.lt_or_eq with ha | rfl
  · have hM : 0 < M := ha.trans_le haM
    rcases haM.lt_or_eq with haM | rfl
    · have hp : 0 < a / M := by positivity
      have hq : 0 < 1 - a / M := by rw [sub_pos, div_lt_one hM]; exact haM
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
      congr 1
      rw [appA_binEntropy_eq]
      have h1 : M * (a / M) = a := by field_simp
      have h2 : M * (1 - a / M) = M - a := by field_simp
      linear_combination (-Real.log (a / M)) * h1 + (-Real.log (1 - a / M)) * h2
    · simp [div_self hM.ne']
  · simp

/-- For `0 ≤ a ≤ M` and `p ∈ [0, 1]`, `p^a (1 - p)^{M - a} ≤ e^{-M H_b(a / M)}`
(Gibbs' inequality for two outcomes). -/
theorem appA_rpow_mul_rpow_le {a M p : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p ^ a * (1 - p) ^ (M - a) ≤ Real.exp (-(M * Real.binEntropy (a / M))) := by
  rcases hp0.lt_or_eq with hp0 | rfl
  · rcases hp1.lt_or_eq with hp1 | rfl
    · rcases (ha.trans haM).lt_or_eq with hM | hM
      · have hq : 0 < 1 - p := by linarith
        rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := appA_mul_log_sub_le ha hp0 hM
        have h2 := appA_mul_log_sub_le (sub_nonneg.mpr haM) hq hM
        have e2 : (M - a) / M = 1 - a / M := by field_simp
        rw [e2] at h2
        have e3 : M * (a / M) = a := by field_simp
        have e4 : M * (1 - a / M) = M - a := by field_simp
        have hexp : -(M * Real.binEntropy (a / M)) =
            a * Real.log (a / M) + (M - a) * Real.log (1 - a / M) := by
          rw [appA_binEntropy_eq]
          linear_combination (Real.log (a / M)) * e3 + (Real.log (1 - a / M)) * e4
        rw [hexp]
        linear_combination h1 + h2
      · have : a = 0 := le_antisymm (hM ▸ haM) ha
        subst this; rw [← hM]; simp
    · rcases haM.lt_or_eq with haM | rfl
      · rw [sub_self, Real.zero_rpow (by linarith), mul_zero]
        exact (Real.exp_pos _).le
      · rcases ha.lt_or_eq with ha | rfl
        · simp [div_self ha.ne']
        · simp
  · rcases ha.lt_or_eq with ha | rfl
    · rw [Real.zero_rpow ha.ne', zero_mul]
      exact (Real.exp_pos _).le
    · simp only [Real.rpow_zero, sub_zero, one_mul, zero_div, Real.binEntropy_zero, mul_zero,
        neg_zero, Real.exp_zero]
      exact Real.one_rpow _ |>.le

/-- The Beta integral `∫_0^1 t^a (1 - t)^c dt = Γ(a + 1) Γ(c + 1) / Γ(a + c + 2)`. -/
theorem appA_integral_beta {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ c =
      Real.Gamma (a + 1) * Real.Gamma (c + 1) / Real.Gamma (a + c + 2) := by
  have h := integral_Ioo_rpow_mul_rpow_sub (a := a + 1) (b := c + 1) (d := 1) (by linarith)
    (by linarith) one_pos
  simp only [add_sub_cancel_right, Real.one_rpow, one_mul] at h
  rw [integral_Icc_eq_integral_Ioo, h, show a + 1 + (c + 1) = a + c + 2 by ring]

/-- The Beta integral with natural parameters:
`∫_0^1 t^m (1 - t)^{M - m} dt = 1 / ((M + 1) C(M, m))`. -/
theorem appA_integral_beta_nat {M m : ℕ} (h : m ≤ M) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ (m : ℝ) * (1 - t) ^ ((M : ℝ) - m) =
      1 / ((M + 1) * (M.choose m : ℝ)) := by
  rw [appA_integral_beta (Nat.cast_nonneg _) (by simp [h]),
    show (M : ℝ) - m = ((M - m : ℕ) : ℝ) by push_cast [h]; ring,
    show (m : ℝ) + ((M - m : ℕ) : ℝ) + 2 = ((M + 1 : ℕ) : ℝ) + 1 by push_cast [h]; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Nat.cast_choose ℝ h, Nat.factorial_succ]
  have := (Nat.factorial_pos m)
  have := (Nat.factorial_pos (M - m))
  have := (Nat.factorial_pos M)
  push_cast
  field_simp

/-- The Beta integral is positive. -/
theorem appA_integral_beta_pos {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 < ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ c := by
  rw [appA_integral_beta ha hc]
  have := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < c + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < a + c + 2 by linarith)
  positivity

/-- The Beta integral is at most the maximum `e^{-M H_b(m / M)}` of its integrand. -/
theorem appA_integral_le_exp {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ m * (1 - t) ^ (M - m) ≤
      Real.exp (-(M * Real.binEntropy (m / M))) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (f := fun t => t ^ m * (1 - t) ^ (M - m)) (C := Real.exp (-(M * Real.binEntropy (m / M))))
    measure_Icc_lt_top fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))]
      exact appA_rpow_mul_rpow_le hm hmM ht.1 ht.2
  rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at h
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)

/-- The lower bound of the Beta integral with a natural exponent `m` and `M` a natural number or a
half-integer: `ln ∫_0^1 t^m (1 - t)^{M - m} dt ≥ -M H_b(m / M) - 2 ln(M + 2)`. -/
theorem appA_log_integral_ge {M : ℝ} {m : ℕ}
    (hM : (∃ K : ℕ, M = K) ∨ ∃ K : ℕ, M = K + 1 / 2) (hm : (m : ℝ) ≤ M) :
    -(M * Real.binEntropy (m / M)) - 2 * Real.log (M + 2) ≤
      Real.log (∫ t in Set.Icc (0 : ℝ) 1, t ^ (m : ℝ) * (1 - t) ^ (M - m)) := by
  have hM0 : 0 ≤ M := (Nat.cast_nonneg m).trans hm
  have hl2 : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
  rcases hM with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · have hmK : m ≤ K := by exact_mod_cast hm
    have hC : (0 : ℝ) < K.choose m := by exact_mod_cast Nat.choose_pos hmK
    rw [appA_integral_beta_nat hmK, one_div, Real.log_inv,
      Real.log_mul (by positivity) hC.ne']
    have h1 := (Nat.log_choose_le_mul_binEntropy hmK).1
    have h2 : Real.log ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  · have hmK : m ≤ K := by
      have : (m : ℝ) < K + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hmK' : (m : ℝ) ≤ K := by exact_mod_cast hmK
    have hC : (0 : ℝ) < (K + 1).choose m := by exact_mod_cast Nat.choose_pos (by omega)
    -- compare with the Beta integral of exponent `K + 1 - m`
    have hcomp : ∫ t in Set.Icc (0 : ℝ) 1, t ^ (m : ℝ) * (1 - t) ^ (((K + 1 : ℕ) : ℝ) - m) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, t ^ (m : ℝ) * (1 - t) ^ ((K : ℝ) + 1 / 2 - m) := by
      have hcont : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun t : ℝ => t ^ (m : ℝ) * (1 - t) ^ c)
          (Set.Icc 0 1) := fun c hc =>
        ((Real.continuous_rpow_const (Nat.cast_nonneg m)).mul
          ((Real.continuous_rpow_const hc).comp
            (continuous_const.sub continuous_id))).integrableOn_Icc
      refine setIntegral_mono_on (hcont _ (by push_cast; linarith)) (hcont _ (by linarith))
        measurableSet_Icc fun t ht => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1 _)
      exact Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        (by linarith) (by push_cast; linarith)
    rw [appA_integral_beta_nat (by omega : m ≤ K + 1), one_div] at hcomp
    have hpos : 0 < (((K + 1 : ℕ) : ℝ) + 1) * ((K + 1).choose m : ℝ) := by positivity
    have hlog := Real.log_le_log (inv_pos.mpr hpos) hcomp
    rw [Real.log_inv, Real.log_mul (by positivity) hC.ne'] at hlog
    have h1 := (Nat.log_choose_le_mul_binEntropy (show m ≤ K + 1 by omega)).1
    have hconc := appA_mul_binEntropy_sub_le (Nat.cast_nonneg m)
      (show (m : ℝ) < K + 1 / 2 by linarith) (show (K : ℝ) + 1 / 2 ≤ ((K + 1 : ℕ) : ℝ) by
        push_cast; linarith)
    have hMm : (K : ℝ) + 1 / 2 - m ≥ 1 / 2 := by linarith
    have hlog2 : Real.log (((K : ℝ) + 1 / 2) / ((K : ℝ) + 1 / 2 - m)) ≤
        2 * Real.log ((K : ℝ) + 1 / 2 + 2) := by
      rw [← Real.log_rpow (by positivity), Real.rpow_two]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hK2 : Real.log (((K + 1 : ℕ) : ℝ) + 1) ≤ Real.log ((K : ℝ) + 1 / 2 + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    push_cast at hconc hlog h1 hK2
    nlinarith

/-! ### Asymptotics -/

/-- If `u / g → L`, `g → ∞` and `f - u` stays bounded, then `f / g → L`. -/
theorem appA_tendsto_div_of_abs_sub_le {f u g : ℕ → ℝ} {L C : ℝ}
    (hg : Tendsto g atTop atTop) (hu : Tendsto (fun m => u m / g m) atTop (𝓝 L))
    (h : ∀ᶠ m in atTop, |f m - u m| ≤ C) : Tendsto (fun m => f m / g m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m => (f m - u m) / g m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hg)
    filter_upwards [h, hg.eventually_gt_atTop 0] with m hm hgm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hgm]
    exact div_le_div_of_nonneg_right hm hgm.le
  simpa using (hu.add h0).congr fun m => by ring

/-- `ln ((K, E)) = (K - 1) ln E + O(1)` for `K ≥ 1` and `E ≥ 1`. -/
theorem appA_abs_log_multichoose_sub_le {K E : ℕ} (hK : 1 ≤ K) (hE : 1 ≤ E) :
    |Real.log (K.multichoose E) - ((K - 1 : ℕ) : ℝ) * Real.log E| ≤
      ((K - 1 : ℕ) : ℝ) * Real.log (K + 1) + Real.log (K - 1).factorial := by
  obtain ⟨h1, h2⟩ := Real.log_multichoose_bounds K E hK
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : Real.log E ≤ Real.log (E + 1) := Real.log_le_log (by linarith) (by linarith)
  have h4 : Real.log (E + K) ≤ Real.log E + Real.log (K + 1) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h5 : 0 ≤ Real.log (K - 1 : ℕ).factorial := Real.log_natCast_nonneg _
  have h6 : 0 ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- Stirling's formula in the form `ln n! = n ln n - n + (ln n)/2 + θ` with `0 ≤ θ ≤ 1`. -/
theorem appA_log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    n * Real.log n - n + Real.log n / 2 ≤ Real.log n.factorial ∧
      Real.log n.factorial ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨h1, h2⟩ := Real.log_factorial_bounds n hn
  have : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) (by norm_num)
  exact ⟨by linarith, h2⟩

/-- The partition terms of both penalties: for `B` blocks of `m ≥ 1` nodes,
`ln ((B, B m)) + ln (B m)! - B ln m! - B m ln B = ((B - 1)/2) ln (B m) + O(1)`. -/
theorem appA_abs_partition_sub_le {B m : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) :
    |Real.log (B.multichoose (B * m)) + Real.log (B * m).factorial - B * Real.log m.factorial -
        (B * m : ℕ) * Real.log B - ((B : ℝ) - 1) / 2 * Real.log (B * m)| ≤
      ((B - 1 : ℕ) : ℝ) * Real.log (B + 1) + Real.log (B - 1).factorial + B * Real.log B + 1 +
        B := by
  have hBm : 1 ≤ B * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT := appA_abs_log_multichoose_sub_le hB hBm
  obtain ⟨s1, s2⟩ := appA_log_factorial_bounds (B * m) hBm
  obtain ⟨t1, t2⟩ := appA_log_factorial_bounds m hm
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((B * m : ℕ) : ℝ) = B * m := by push_cast; ring
  have hlog : Real.log ((B : ℝ) * m) = Real.log B + Real.log m :=
    Real.log_mul (by linarith) (by linarith)
  have hB1 : ((B - 1 : ℕ) : ℝ) = B - 1 := by rw [Nat.cast_sub hB]; simp
  rw [hcast, hlog] at s1 s2 hT ⊢
  rw [hB1] at hT ⊢
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB'
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm'
  rw [abs_le] at hT ⊢
  constructor <;> nlinarith

/-- `((B, 2)) = B (B + 1) / 2` in the reals. -/
theorem appA_multichoose_two_cast (B : ℕ) : ((B.multichoose 2 : ℕ) : ℝ) = B * (B + 1) / 2 := by
  have h := appA_two_mul_card_blockPair B
  rw [appA_card_blockPair] at h
  have h' : (2 : ℝ) * (B.multichoose 2 : ℕ) = B * B + B := by exact_mod_cast h
  linarith

/-- `ln(B m) → ∞`. -/
theorem appA_tendsto_log_mul (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun m : ℕ => Real.log (B * m)) atTop atTop := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hB')

/-- `ln(m^2 + 1) = 2 ln m + O(1)` and `ln(m^2/2 + 1) = 2 ln m + O(1)` for `m ≥ 1`. -/
theorem appA_abs_log_sq_add_one_sub_le {m : ℕ} (hm : 1 ≤ m) :
    |Real.log ((m : ℝ) ^ 2 + 1) - 2 * Real.log m| ≤ Real.log 2 ∧
      |Real.log ((m : ℝ) ^ 2 / 2 + 1) - 2 * Real.log m| ≤ Real.log 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have e1 : 2 * Real.log m = Real.log ((m : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
  rw [e1, abs_le, abs_le]
  have a1 : Real.log ((m : ℝ) ^ 2) ≤ Real.log ((m : ℝ) ^ 2 + 1) :=
    Real.log_le_log hsq (by linarith)
  have a2 : Real.log ((m : ℝ) ^ 2 + 1) ≤ Real.log 2 + Real.log ((m : ℝ) ^ 2) := by
    rw [← Real.log_mul (by norm_num) hsq.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have a3 : Real.log ((m : ℝ) ^ 2) - Real.log 2 ≤ Real.log ((m : ℝ) ^ 2 / 2 + 1) := by
    rw [← Real.log_div hsq.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have a4 : Real.log ((m : ℝ) ^ 2 / 2 + 1) ≤ Real.log 2 + Real.log ((m : ℝ) ^ 2) := by
    rw [← Real.log_mul (by norm_num) hsq.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `x > 0` and `d ≥ 0`: `0 ≤ ln(x + d) - ln x` and `x (ln(x + d) - ln x) ≤ d`, from
`ln y ≤ y - 1`. -/
theorem appA_log_add_sub_log_le {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    0 ≤ Real.log (x + d) - Real.log x ∧ x * (Real.log (x + d) - Real.log x) ≤ d := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + d) / x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  refine ⟨sub_nonneg.mpr (Real.log_le_log hx (by linarith)), ?_⟩
  calc x * (Real.log (x + d) - Real.log x) ≤ x * ((x + d) / x - 1) :=
        mul_le_mul_of_nonneg_left h hx.le
    _ = d := by field_simp; ring

/-- **Stirling's formula** at the integers and half-integers `y ≥ 1`:
`|ln Γ(y + 1) - (y ln y - y + (ln y)/2)| ≤ 3`. At the half-integers it follows from the integers
by the log-convexity of `Γ` (Wendel's bounds `ln Γ(K + 3/2) = ln K! + (1/2) ln (K + 1) + O(1)`). -/
theorem appA_abs_log_Gamma_sub_le {y : ℝ} (hy : 1 ≤ y) (h2y : ∃ j : ℕ, y = j / 2) :
    |Real.log (Real.Gamma (y + 1)) - (y * Real.log y - y + Real.log y / 2)| ≤ 3 := by
  obtain ⟨j, rfl⟩ := h2y
  rcases Nat.even_or_odd j with ⟨K, hK⟩ | ⟨K, hK⟩
  · have hy' : ((j : ℝ) / 2) = K := by rw [hK]; push_cast; ring
    rw [hy'] at hy ⊢
    have hK1 : 1 ≤ K := by exact_mod_cast hy
    obtain ⟨h1, h2⟩ := appA_log_factorial_bounds K hK1
    rw [Real.Gamma_nat_eq_factorial, abs_le]
    constructor <;> linarith
  · have hy' : ((j : ℝ) / 2) = K + 1 / 2 := by rw [hK]; push_cast; ring
    rw [hy'] at hy ⊢
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) / 2 ≤ K := by linarith
      have : (0 : ℝ) < K := by linarith
      exact_mod_cast this
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    obtain ⟨h1, h2⟩ := appA_log_factorial_bounds K hK1
    have hF : 0 < Real.Gamma ((K : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG : 0 < Real.Gamma ((K : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hF2 : Real.Gamma ((K : ℝ) + 2) = (K + 1) * Real.Gamma (K + 1) := by
      rw [show (K : ℝ) + 2 = (K + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hG2 : Real.Gamma ((K : ℝ) + 5 / 2) = (K + 3 / 2) * Real.Gamma (K + 3 / 2) := by
      rw [show (K : ℝ) + 5 / 2 = (K + 3 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    -- Wendel's bounds from the log-convexity of `Γ`
    have w1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (K : ℝ) + 1)
      (t := (K : ℝ) + 2) (a := 1 / 2) (b := 1 / 2) (by linarith) (by linarith) (by norm_num)
      (by norm_num) (by norm_num)
    have w2 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (K : ℝ) + 3 / 2)
      (t := (K : ℝ) + 5 / 2) (a := 1 / 2) (b := 1 / 2) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show 1 / 2 * ((K : ℝ) + 1) + 1 / 2 * (K + 2) = K + 3 / 2 by ring, hF2] at w1
    rw [show 1 / 2 * ((K : ℝ) + 3 / 2) + 1 / 2 * (K + 5 / 2) = K + 2 by ring, hG2, hF2] at w2
    have l1 := Real.log_le_log hG w1
    have l2 := Real.log_le_log (by positivity) w2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hF, Real.log_rpow
      (by positivity), Real.log_mul (by positivity) hF.ne'] at l1
    rw [Real.log_mul (by positivity) hF.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hG, Real.log_rpow (by positivity), Real.log_mul (by positivity) hG.ne']
      at l2
    rw [Real.Gamma_nat_eq_factorial] at l1 l2
    rw [show (K : ℝ) + 1 / 2 + 1 = K + 3 / 2 by ring]
    obtain ⟨a1, a2⟩ := appA_log_add_sub_log_le (x := (K : ℝ)) (d := 1 / 2) (by linarith)
      (by norm_num)
    obtain ⟨b1, b2⟩ := appA_log_add_sub_log_le (x := (K : ℝ) + 1 / 2) (d := 1 / 2)
      (by linarith) (by norm_num)
    obtain ⟨c1, c2⟩ := appA_log_add_sub_log_le (x := (K : ℝ) + 1) (d := 1 / 2)
      (by linarith) (by norm_num)
    rw [show (K : ℝ) + 1 / 2 + 1 / 2 = K + 1 by ring] at b1 b2
    rw [show (K : ℝ) + 1 + 1 / 2 = K + 3 / 2 by ring] at c1 c2
    have hlK : 0 ≤ Real.log K := Real.log_nonneg hK'
    rw [abs_le]
    constructor <;> nlinarith

/-! ### The dense model, Eqs. (A1), (A7), (A8) -/

/-- The likelihood of Eq. (A1), `∏_rs p_rs^{e_rs / 2} (1 - p_rs)^{(n_r n_s - e_rs)/2}`, over
ordered pairs of blocks (the paper prints `n_r n_r` for `n_r n_s`). -/
noncomputable def denseLikelihood {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ)
    (p : Matrix (Fin B) (Fin B) ℝ) : ℝ :=
  ∏ r, ∏ s, p r s ^ ((e r s : ℝ) / 2) * (1 - p r s) ^ (((n r * n s : ℕ) - (e r s : ℝ)) / 2)

/-- The closed form of **Eq. (1)** (`peixoto2014-hierarchical:eq:st`),
`(1/2) ∑_rs n_r n_s H_b(e_rs / (n_r n_s))`. -/
noncomputable def denseEntropyT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℝ :=
  (1 / 2) * ∑ r, ∑ s, ((n r * n s : ℕ) : ℝ) * Real.binEntropy ((e r s : ℝ) / (n r * n s : ℕ))

/-- The factor of the pair `(r, s)` in Eq. (A1) is at most
`e^{-(n_r n_s / 2) H_b(e_rs / (n_r n_s))}`. -/
theorem appA_denseFactor_le {e M p : ℝ} (he : 0 ≤ e) (heM : e ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ (e / 2) * (1 - p) ^ ((M - e) / 2) ≤
      Real.exp (-(M / 2 * Real.binEntropy (e / M))) := by
  have h := appA_rpow_mul_rpow_le (a := e / 2) (M := M / 2) (by positivity) (by linarith) hp0 hp1
  rw [show (e / 2) / (M / 2) = e / M by ring, show M / 2 - e / 2 = (M - e) / 2 by ring] at h
  exact h

/-- The factor of the pair `(r, s)` in Eq. (A1) at `p_rs = e_rs / (n_r n_s)`. -/
theorem appA_denseFactor_eq {e M : ℝ} (he : 0 ≤ e) (heM : e ≤ M) :
    (e / M) ^ (e / 2) * (1 - e / M) ^ ((M - e) / 2) =
      Real.exp (-(M / 2 * Real.binEntropy (e / M))) := by
  have h := appA_rpow_mul_rpow_eq (a := e / 2) (M := M / 2) (by positivity) (by linarith)
  rw [show (e / 2) / (M / 2) = e / M by ring, show M / 2 - e / 2 = (M - e) / 2 by ring] at h
  exact h

/-- `e^{-S_t} = ∏_rs e^{-(n_r n_s / 2) H_b(e_rs / (n_r n_s))}`. -/
theorem appA_exp_neg_denseEntropyT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) :
    Real.exp (-denseEntropyT e n) = ∏ r, ∏ s,
      Real.exp (-(((n r * n s : ℕ) : ℝ) / 2 *
        Real.binEntropy ((e r s : ℝ) / (n r * n s : ℕ)))) := by
  unfold denseEntropyT
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun r _ => ?_
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun s _ => ?_
  ring_nf

/-- **Appendix A** (`peixoto2014-hierarchical:c:bern-max`): "if one maximizes Eq. (A1) with
respect to `{p_rs}`, one recovers `max ln P(G | {b_i}, {p_rs}, B) = -S_t`, given in Eq. (1)". -/
theorem denseLikelihood_isGreatest {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (n : Fin B → ℕ) (hle : ∀ r s, e r s ≤ n r * n s) :
    IsGreatest {x | ∃ p : Matrix (Fin B) (Fin B) ℝ, p.IsSymm ∧ (∀ r s, p r s ∈ Set.Icc 0 1) ∧
        x = denseLikelihood e n p}
      (Real.exp (-denseEntropyT e n)) := by
  have hle' : ∀ r s, (e r s : ℝ) ≤ ((n r * n s : ℕ) : ℝ) := fun r s => by exact_mod_cast hle r s
  rw [appA_exp_neg_denseEntropyT]
  refine ⟨⟨Matrix.of fun r s => (e r s : ℝ) / (n r * n s : ℕ), ?_,
    fun r s => ⟨by simp only [Matrix.of_apply]; positivity, ?_⟩, ?_⟩, ?_⟩
  · refine Matrix.IsSymm.ext fun r s => ?_
    simp only [Matrix.of_apply]
    rw [he.apply r s, mul_comm (n s)]
  · simp only [Matrix.of_apply]
    rcases (Nat.cast_nonneg (n r * n s) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact div_le_one_of_le₀ (hle' r s) h.le
    · rw [← h, div_zero]; exact zero_le_one
  · unfold denseLikelihood
    refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
    simp only [Matrix.of_apply]
    exact (appA_denseFactor_eq (Nat.cast_nonneg _) (hle' r s)).symm
  · rintro x ⟨p, -, hp, rfl⟩
    unfold denseLikelihood
    refine prod_le_prod₀ (fun r _ => prod_nonneg fun s _ => ?_) fun r _ => ?_
    · exact mul_nonneg (Real.rpow_nonneg (hp r s).1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr (hp r s).2) _)
    refine prod_le_prod₀ (fun s _ => ?_) fun s _ => ?_
    · exact mul_nonneg (Real.rpow_nonneg (hp r s).1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr (hp r s).2) _)
    · exact appA_denseFactor_le (Nat.cast_nonneg _) (hle' r s) (hp r s).1 (hp r s).2

/-- **Appendix A** (`peixoto2014-hierarchical:c:refine-likelihood`): "models with a larger number
of blocks `B` will invariably possess a larger likelihood": the maximum `e^{-S_t}` of Eq. (A1),
with `S_t` the closed form of Eq. (1), does not decrease when the partition is refined. -/
theorem denseEntropyT_le_comp {N B C : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (c : Fin B → Fin C) :
    denseEntropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) ≤
      denseEntropyT (blockMatrix (G.adjMatrix ℕ) (c ∘ b)) (blockSizes (c ∘ b)) := by
  set e := blockMatrix (G.adjMatrix ℕ) b
  set n := blockSizes b
  let x : Fin B → Fin B → ℝ := fun r s => ((n r * n s : ℕ) : ℝ)
  let y : Fin B → Fin B → ℝ := fun r s => (e r s : ℝ)
  have hy : ∀ r s, 0 ≤ y r s := fun r s => Nat.cast_nonneg _
  have hyx : ∀ r s, y r s ≤ x r s := fun r s => by
    simp only [x, y]; exact_mod_cast appA_blockMatrix_le G b r s
  have hfib : ∀ t u, ((blockSizes (c ∘ b) t * blockSizes (c ∘ b) u : ℕ) : ℝ) =
      ∑ r ∈ univ.filter (fun r => c r = t), ∑ s ∈ univ.filter (fun s => c s = u), x r s := by
    intro t u
    rw [blockSizes_comp, blockSizes_comp, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, sum_mul_sum]
    simp [x, n]
  have hfib' : ∀ t u, ((blockMatrix (G.adjMatrix ℕ) (c ∘ b) t u : ℕ) : ℝ) =
      ∑ r ∈ univ.filter (fun r => c r = t), ∑ s ∈ univ.filter (fun s => c s = u), y r s := by
    intro t u
    rw [← blockMatrix_comp]
    simp [blockMatrix, y, e]
  unfold denseEntropyT
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsplit : ∑ r, ∑ s, x r s * Real.binEntropy (y r s / x r s) =
      ∑ t, ∑ u, ∑ r ∈ univ.filter (fun r => c r = t), ∑ s ∈ univ.filter (fun s => c s = u),
        x r s * Real.binEntropy (y r s / x r s) := by
    rw [← sum_fiberwise univ c (fun r => ∑ s, x r s * Real.binEntropy (y r s / x r s))]
    refine sum_congr rfl fun t _ => ?_
    symm
    rw [sum_comm]
    exact sum_congr rfl fun r _ =>
      sum_fiberwise univ c (fun s => x r s * Real.binEntropy (y r s / x r s))
  change ∑ r, ∑ s, x r s * Real.binEntropy (y r s / x r s) ≤ _
  rw [hsplit]
  refine sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
  rw [hfib, hfib']
  calc _ ≤ ∑ r ∈ univ.filter (fun r => c r = t),
        (∑ s ∈ univ.filter (fun s => c s = u), x r s) *
          Real.binEntropy ((∑ s ∈ univ.filter (fun s => c s = u), y r s) /
            ∑ s ∈ univ.filter (fun s => c s = u), x r s) :=
        sum_le_sum fun r _ => appA_sum_mul_binEntropy_le _ _ _ (fun s _ => hy r s)
          (fun s _ => hyx r s)
    _ ≤ _ := appA_sum_mul_binEntropy_le _ _ _ (fun r _ => sum_nonneg fun s _ => hy r s)
          (fun r _ => sum_le_sum fun s _ => hyx r s)

/-- The number of node pairs `M_rs` of a pair of blocks `r ≥ s` in the dense model: `n_r n_s` if
`r ≠ s`, and `n_r^2 / 2` if `r = s`. -/
noncomputable def pairSlots {B : ℕ} (n : Fin B → ℕ) (x : BlockPair B) : ℝ :=
  if x.1.1 = x.1.2 then (n x.1.1 : ℝ) ^ 2 / 2 else n x.1.1 * n x.1.2

/-- The generalized binomial coefficient `C(a, k) = Γ(a + 1) / (Γ(k + 1) Γ(a - k + 1))`. -/
noncomputable def realChoose (a k : ℝ) : ℝ :=
  Real.Gamma (a + 1) / (Real.Gamma (k + 1) * Real.Gamma (a - k + 1))

/-- The symmetric matrix of a vector of parameters indexed by the pairs `r ≥ s`. -/
def symmOfPairs {B : ℕ} (q : BlockPair B → ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  fun r s => if h : s ≤ r then q ⟨(r, s), h⟩ else q ⟨(s, r), (not_le.mp h).le⟩

/-- The integrated dense likelihood `P(G | {b_i}, B)` with the flat prior `P({p_rs} | B) = 1`:
the integral of Eq. (A1) over the parameters `p_rs ∈ [0, 1]`, `r ≥ s`. -/
noncomputable def denseIntegratedLikelihood {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ)
    (n : Fin B → ℕ) : ℝ :=
  ∫ q in Set.univ.pi (fun _ : BlockPair B => Set.Icc (0 : ℝ) 1),
    denseLikelihood e n (symmOfPairs q)

/-- On the box `[0, 1]^{r ≥ s}`, the likelihood of Eq. (A1) at the symmetric matrix of `q` is
`∏_{r ≥ s} q_rs^{m_rs} (1 - q_rs)^{M_rs - m_rs}`. -/
theorem appA_denseLikelihood_symmOfPairs {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ) (q : BlockPair B → ℝ)
    (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    denseLikelihood e n (symmOfPairs q) = ∏ x : BlockPair B,
      q x ^ (pairCount e x : ℝ) * (1 - q x) ^ (pairSlots n x - pairCount e x) := by
  unfold denseLikelihood
  rw [appA_prod_prod_eq_prod_blockPair]
  refine prod_congr rfl fun x _ => ?_
  obtain ⟨⟨r, s⟩, hx⟩ := x
  simp only at hx ⊢
  have hq0 := (hq ⟨(r, s), hx⟩).1
  have hq1 : 0 ≤ 1 - q ⟨(r, s), hx⟩ := sub_nonneg.mpr (hq ⟨(r, s), hx⟩).2
  have hrs : symmOfPairs q r s = q ⟨(r, s), hx⟩ := by simp [symmOfPairs, hx]
  unfold pairCount pairSlots
  split_ifs with h
  · subst h
    simp only [hrs]
    obtain ⟨k, hk⟩ := hd r
    have hk' : e r r / 2 = k := by omega
    rw [hk', hk]
    push_cast
    congr 2 <;> ring
  · have hsr : symmOfPairs q s r = q ⟨(r, s), hx⟩ := by
      have : ¬ r ≤ s := fun h' => h (le_antisymm h' hx)
      simp [symmOfPairs, this]
    simp only [hrs, hsr]
    rw [he.apply s r, mul_comm (n s) (n r)]
    have h2 : ∀ (a : ℝ) (y : ℝ), 0 ≤ a → a ^ (y / 2) * a ^ (y / 2) = a ^ y := by
      intro a y ha
      rw [← sq, ← Real.rpow_two, ← Real.rpow_mul ha]
      ring_nf
    rw [mul_mul_mul_comm, h2 _ _ hq0, h2 _ _ hq1]
    push_cast
    ring_nf

/-- The integrated dense likelihood is a product of one-dimensional integrals over `[0, 1]`. -/
theorem appA_denseIntegratedLikelihood_eq {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ) :
    denseIntegratedLikelihood e n = ∏ x : BlockPair B, ∫ t in Set.Icc (0 : ℝ) 1,
      t ^ (pairCount e x : ℝ) * (1 - t) ^ (pairSlots n x - pairCount e x) := by
  unfold denseIntegratedLikelihood
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    fun q hq => appA_denseLikelihood_symmOfPairs e he hd n q fun x => hq x (Set.mem_univ x)]
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod
    (fun x t => t ^ (pairCount e x : ℝ) * (1 - t) ^ (pairSlots n x - pairCount e x))

/-- `m_rs ≤ M_rs`: a pair of blocks has no more edges than node pairs. -/
theorem appA_pairCount_le_pairSlots {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ)
    (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ) (hle : ∀ r s, e r s ≤ n r * n s)
    (x : BlockPair B) : (pairCount e x : ℝ) ≤ pairSlots n x := by
  unfold pairCount pairSlots
  split_ifs with h
  · rw [Nat.cast_div_charZero (even_iff_two_dvd.mp (hd _))]
    have : (e x.1.1 x.1.1 : ℝ) ≤ n x.1.1 * n x.1.1 := by exact_mod_cast hle _ _
    rw [sq]
    push_cast
    linarith
  · exact_mod_cast hle _ _

/-- The numbers of node pairs are natural numbers or half-integers. -/
theorem appA_pairSlots_cases {B : ℕ} (n : Fin B → ℕ) (x : BlockPair B) :
    (∃ K : ℕ, pairSlots n x = K) ∨ ∃ K : ℕ, pairSlots n x = K + 1 / 2 := by
  unfold pairSlots
  split_ifs
  · rcases Nat.even_or_odd (n x.1.1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨2 * j ^ 2, by rw [hj]; push_cast; ring⟩
    · exact Or.inr ⟨2 * j ^ 2 + 2 * j, by rw [hj]; push_cast; ring⟩
  · exact Or.inl ⟨n x.1.1 * n x.1.2, by push_cast; ring⟩

/-- The closed form of Eq. (1) as a sum over the pairs `r ≥ s`:
`S_t = ∑_{r ≥ s} M_rs H_b(m_rs / M_rs)`. -/
theorem appA_denseEntropyT_eq_sum {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ) :
    denseEntropyT e n = ∑ x : BlockPair B,
      pairSlots n x * Real.binEntropy ((pairCount e x : ℝ) / pairSlots n x) := by
  unfold denseEntropyT
  rw [appA_sum_sum_eq_sum_blockPair, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold pairCount pairSlots
  split_ifs with h
  · rw [Nat.cast_div_charZero (even_iff_two_dvd.mp (hd _))]
    push_cast
    rw [show ((e x.1.1 x.1.1 : ℝ) / 2) / ((n x.1.1 : ℝ) ^ 2 / 2) =
      (e x.1.1 x.1.1 : ℝ) / (n x.1.1 * n x.1.1) by rw [sq]; ring]
    ring
  · rw [he.apply x.1.1 x.1.2, mul_comm (n x.1.2)]
    push_cast
    ring

/-- **Eq. (A7)** (`peixoto2014-hierarchical:eq:A7`): the integral "can be evaluated exactly",
`ln P(G | {b_i}, B) = -∑_{r > s} [ln C(n_r n_s, e_rs) + ln(n_r n_s + 1)] - ∑_r [ln C(n_r^2 / 2,
e_rr / 2) + ln(n_r^2 / 2 + 1)]` (the paper prints `C(n_r^2, e_rr / 2)`). -/
theorem log_denseIntegratedLikelihood {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ) (hle : ∀ r s, e r s ≤ n r * n s) :
    Real.log (denseIntegratedLikelihood e n) =
      -∑ x : BlockPair B, (Real.log (realChoose (pairSlots n x) (pairCount e x)) +
        Real.log (pairSlots n x + 1)) := by
  have hI : ∀ x : BlockPair B, ∫ t in Set.Icc (0 : ℝ) 1,
      t ^ (pairCount e x : ℝ) * (1 - t) ^ (pairSlots n x - pairCount e x) =
        ((pairSlots n x + 1) * realChoose (pairSlots n x) (pairCount e x))⁻¹ := by
    intro x
    have hmM := appA_pairCount_le_pairSlots e hd n hle x
    set M := pairSlots n x
    set m : ℝ := (pairCount e x : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    rw [appA_integral_beta hm (sub_nonneg.mpr hmM), show m + (M - m) + 2 = (M + 1) + 1 by ring,
      Real.Gamma_add_one (s := M + 1) (by linarith), realChoose]
    have h1 := Real.Gamma_pos_of_pos (show 0 < m + 1 by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < M - m + 1 by linarith)
    have h3 := Real.Gamma_pos_of_pos (show 0 < M + 1 by linarith)
    have h4 : 0 < M + 1 := by linarith
    field_simp
  have hpos : ∀ x : BlockPair B,
      0 < (pairSlots n x + 1) * realChoose (pairSlots n x) (pairCount e x) := by
    intro x
    have hmM := appA_pairCount_le_pairSlots e hd n hle x
    have hm : (0 : ℝ) ≤ pairCount e x := Nat.cast_nonneg _
    have h1 := Real.Gamma_pos_of_pos (show 0 < (pairCount e x : ℝ) + 1 by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < pairSlots n x - pairCount e x + 1 by linarith)
    have h3 := Real.Gamma_pos_of_pos (show 0 < pairSlots n x + 1 by linarith)
    unfold realChoose
    have : 0 < pairSlots n x + 1 := by linarith
    positivity
  rw [appA_denseIntegratedLikelihood_eq e he hd n, Real.log_prod fun x _ => by
    rw [hI]; exact (inv_pos.mpr (hpos x)).ne', ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hmM := appA_pairCount_le_pairSlots e hd n hle x
  have hm : (0 : ℝ) ≤ pairCount e x := Nat.cast_nonneg _
  have h1 := Real.Gamma_pos_of_pos (show 0 < (pairCount e x : ℝ) + 1 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < pairSlots n x - pairCount e x + 1 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show 0 < pairSlots n x + 1 by linarith)
  rw [hI, Real.log_inv, Real.log_mul (by linarith) (by unfold realChoose; positivity)]
  ring

/-- **Eq. (A8)** (`peixoto2014-hierarchical:eq:bms_dense`), first term: the integrated dense
likelihood lies between `-(1/2) ∑ n_r n_s H_b - 2 ∑_{r ≥ s} ln(M_rs + 2)` and
`-(1/2) ∑ n_r n_s H_b`, with `M_rs` the numbers of node pairs. -/
theorem denseIntegratedLikelihood_bounds {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ)
    (he : e.IsSymm) (hd : ∀ r, Even (e r r)) (n : Fin B → ℕ)
    (hle : ∀ r s, e r s ≤ n r * n s) :
    -denseEntropyT e n - 2 * ∑ x : BlockPair B, Real.log (pairSlots n x + 2) ≤
        Real.log (denseIntegratedLikelihood e n) ∧
      Real.log (denseIntegratedLikelihood e n) ≤ -denseEntropyT e n := by
  have hpos : ∀ x : BlockPair B, 0 < ∫ t in Set.Icc (0 : ℝ) 1,
      t ^ (pairCount e x : ℝ) * (1 - t) ^ (pairSlots n x - pairCount e x) := fun x =>
    appA_integral_beta_pos (Nat.cast_nonneg _)
      (sub_nonneg.mpr (appA_pairCount_le_pairSlots e hd n hle x))
  rw [appA_denseIntegratedLikelihood_eq e he hd n, Real.log_prod fun x _ => (hpos x).ne',
    appA_denseEntropyT_eq_sum e he hd n, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  constructor
  · exact sum_le_sum fun x _ => appA_log_integral_ge (appA_pairSlots_cases n x)
      (appA_pairCount_le_pairSlots e hd n hle x)
  · refine sum_le_sum fun x _ => ?_
    rw [Real.log_le_iff_le_exp (hpos x)]
    exact appA_integral_le_exp (Nat.cast_nonneg _) (appA_pairCount_le_pairSlots e hd n hle x)

/-- **Eq. (A8)** (`peixoto2014-hierarchical:eq:bms_dense`), the sum in Eq. (A7): for nonempty
blocks, `∑_{r ≥ s} ln(M_rs + 1) = (B + 1) ∑_r ln n_r` up to `B(B + 1)/2 ⋅ ln 2`. -/
theorem sum_log_pairCounts {B : ℕ} (n : Fin B → ℕ) (hn : ∀ r, 1 ≤ n r) :
    |∑ x : BlockPair B, Real.log (pairSlots n x + 1) - (B + 1) * ∑ r, Real.log (n r)| ≤
      B * (B + 1) / 2 * Real.log 2 := by
  have hcard : (Fintype.card (BlockPair B) : ℝ) = B * (B + 1) / 2 := by
    have := appA_two_mul_card_blockPair B
    have h' : (2 : ℝ) * Fintype.card (BlockPair B) = B * B + B := by exact_mod_cast this
    linarith
  rw [← appA_sum_blockPair_add, ← sum_sub_distrib, ← hcard, ← nsmul_eq_mul, ← card_univ,
    ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hr : (1 : ℝ) ≤ n x.1.1 := by exact_mod_cast hn _
  have hs : (1 : ℝ) ≤ n x.1.2 := by exact_mod_cast hn _
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [abs_le]
  unfold pairSlots
  split_ifs with h
  · rw [← h, ← two_mul]
    have hsq : (0 : ℝ) < (n x.1.1 : ℝ) ^ 2 := by positivity
    have e1 : 2 * Real.log (n x.1.1) = Real.log ((n x.1.1 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e1]
    constructor
    · have : Real.log ((n x.1.1 : ℝ) ^ 2) - Real.log 2 ≤
          Real.log ((n x.1.1 : ℝ) ^ 2 / 2 + 1) := by
        rw [← Real.log_div hsq.ne' (by norm_num)]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith
    · have : Real.log ((n x.1.1 : ℝ) ^ 2 / 2 + 1) ≤
          Real.log 2 + Real.log ((n x.1.1 : ℝ) ^ 2) := by
        rw [← Real.log_mul (by norm_num) hsq.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      linarith
  · have hP : (1 : ℝ) ≤ n x.1.1 * n x.1.2 := by nlinarith
    have e1 : Real.log (n x.1.1) + Real.log (n x.1.2) = Real.log (n x.1.1 * n x.1.2) := by
      rw [Real.log_mul (by positivity) (by positivity)]
    rw [e1]
    constructor
    · have : Real.log (n x.1.1 * n x.1.2) ≤ Real.log (n x.1.1 * n x.1.2 + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    · have : Real.log (n x.1.1 * n x.1.2 + 1) ≤ Real.log 2 + Real.log (n x.1.1 * n x.1.2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith

/-- Edge counts of the dense regime: blocks of `m` nodes, and on each pair of blocks `r ≥ s` the
fraction `f_rs` of its node pairs (`e_rs = ⌊f_rs m^2⌋`, `e_rr = 2 ⌊f_rr m^2 / 2⌋`). -/
noncomputable def denseEdgeCounts (B m : ℕ) (f : BlockPair B → ℝ) : Matrix (Fin B) (Fin B) ℕ :=
  fun r s => if h : s ≤ r then
      (if r = s then 2 * ⌊f ⟨(r, s), h⟩ * ((m : ℝ) ^ 2 / 2)⌋₊ else ⌊f ⟨(r, s), h⟩ * (m : ℝ) ^ 2⌋₊)
    else ⌊f ⟨(s, r), (not_le.mp h).le⟩ * (m : ℝ) ^ 2⌋₊

/-- The contribution of one pair of blocks in the dense regime: with `k = ⌊f M⌋`, `0 < f < 1`
and `M` a large natural number or half-integer,
`-ln C(M, k) - ln(M + 1) + M H_b(k / M) = -(1/2) ln M + O(1)`. -/
theorem appA_abs_pair_add_half_log_le {f M : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (hM : 2 / f ≤ M)
    (hM' : 1 / (1 - f) ≤ M) (h2M : ∃ j : ℕ, M = j / 2) :
    |-(Real.log (realChoose M ⌊f * M⌋₊) + Real.log (M + 1)) +
        M * Real.binEntropy (⌊f * M⌋₊ / M) + Real.log M / 2| ≤
      9 + Real.log 2 - Real.log (f / 2) / 2 - Real.log (1 - f) / 2 := by
  obtain ⟨j, hj⟩ := h2M
  set k := ⌊f * M⌋₊ with hkdef
  have h1f : 0 < 1 - f := by linarith
  have hfM : 2 ≤ f * M := by rwa [div_le_iff₀ hf0, mul_comm] at hM
  have h1fM : 1 ≤ (1 - f) * M := by rwa [div_le_iff₀ h1f, mul_comm] at hM'
  have hM2 : 2 ≤ M := by nlinarith
  have hk1 : (k : ℝ) ≤ f * M := Nat.floor_le (by positivity)
  have hk2 : f * M - 1 < k := by
    have := Nat.lt_floor_add_one (f * M); rw [← hkdef] at this; linarith
  have hkpos : 1 ≤ (k : ℝ) := by linarith
  have hkM : 1 ≤ M - k := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hMk0 : 0 < M - k := by linarith
  have hM0 : 0 < M := by linarith
  -- Stirling at `k`, `M - k` and `M`
  have s1 := appA_abs_log_Gamma_sub_le hkpos ⟨2 * k, by push_cast; ring⟩
  have s2 := appA_abs_log_Gamma_sub_le hkM ⟨j - 2 * k, by
    have : 2 * k ≤ j := by
      have : (2 * k : ℝ) ≤ j := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub this]; push_cast; linarith⟩
  have s3 := appA_abs_log_Gamma_sub_le (by linarith : 1 ≤ M) ⟨j, hj⟩
  have g1 := Real.Gamma_pos_of_pos (show 0 < (k : ℝ) + 1 by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < M - k + 1 by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < M + 1 by linarith)
  have hrc : Real.log (realChoose M k) = Real.log (Real.Gamma (M + 1)) -
      Real.log (Real.Gamma (k + 1)) - Real.log (Real.Gamma (M - k + 1)) := by
    unfold realChoose
    rw [Real.log_div g3.ne' (by positivity), Real.log_mul g1.ne' g2.ne']
    ring
  have hH : M * Real.binEntropy (k / M) = -((k : ℝ) * (Real.log k - Real.log M) +
      (M - k) * (Real.log (M - k) - Real.log M)) := by
    rw [appA_mul_binEntropy_div, Real.log_div hk0.ne' hM0.ne', Real.log_div hMk0.ne' hM0.ne']
  -- the ratios `k / M` and `(M - k) / M` stay in `[f / 2, 1]` and `[1 - f, 1]`
  have r1 : Real.log (f / 2) ≤ Real.log k - Real.log M := by
    rw [← Real.log_div hk0.ne' hM0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hM0]; linarith
  have r2 : Real.log k ≤ Real.log M := Real.log_le_log hk0 (by nlinarith)
  have r3 : Real.log (1 - f) ≤ Real.log (M - k) - Real.log M := by
    rw [← Real.log_div hMk0.ne' hM0.ne']
    refine Real.log_le_log h1f ?_
    rw [le_div_iff₀ hM0]; nlinarith
  have r4 : Real.log (M - k) ≤ Real.log M := Real.log_le_log hMk0 (by linarith)
  have r5 : Real.log M ≤ Real.log (M + 1) := Real.log_le_log hM0 (by linarith)
  have r6 : Real.log (M + 1) ≤ Real.log 2 + Real.log M := by
    rw [← Real.log_mul (by norm_num) hM0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  rw [hrc, hH]
  rw [abs_le] at s1 s2 s3 ⊢
  constructor <;> nlinarith

/-- The edge counts of the dense regime: `m_rs = ⌊f_rs M_rs⌋`. -/
theorem appA_pairCount_denseEdgeCounts (B m : ℕ) (f : BlockPair B → ℝ) (x : BlockPair B) :
    pairCount (denseEdgeCounts B m f) x = ⌊f x * pairSlots (fun _ => m) x⌋₊ := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  unfold pairCount pairSlots
  simp only
  split_ifs with h
  · subst h
    simp [denseEdgeCounts]
  · simp [denseEdgeCounts, hx, h, sq]

/-- **Eq. (A8)**, its second term in the dense regime (`peixoto2014-hierarchical:eq:bms_dense`):
for `B` blocks of `m` nodes and edge fractions fixed in `(0, 1)`,
`(ln P(G | {b_i}, B) + (1/2) ∑ n_r n_s H_b) / ln m → -B(B + 1)/2`, so the second term is
`-((B + 1)/2) ∑_r ln n_r`, half the paper's `-(B + 1) ∑_r ln n_r`. -/
theorem denseIntegratedLikelihood_dense_tendsto (B : ℕ) (f : BlockPair B → ℝ)
    (hf : ∀ x, 0 < f x ∧ f x < 1) :
    Tendsto (fun m : ℕ =>
        (Real.log (denseIntegratedLikelihood (denseEdgeCounts B m f) (fun _ => m)) +
          denseEntropyT (denseEdgeCounts B m f) (fun _ => m)) / Real.log m)
      atTop (𝓝 (-((B : ℝ) * (B + 1) / 2))) := by
  have he : ∀ m, (denseEdgeCounts B m f).IsSymm := fun m => Matrix.IsSymm.ext fun r s => by
    unfold denseEdgeCounts
    rcases lt_trichotomy r s with h | rfl | h
    · simp [not_le.mpr h, h.le, h.ne']
    · rfl
    · simp [not_le.mpr h, h.le, h.ne']
  have hd : ∀ m r, Even (denseEdgeCounts B m f r r) := fun m r => by
    simp [denseEdgeCounts]
  have hle : ∀ m r s, denseEdgeCounts B m f r s ≤ m * m := fun m r s => by
    have hfl : ∀ y : ℝ, 0 ≤ y → y < 1 → ⌊y * (m : ℝ) ^ 2⌋₊ ≤ m * m := fun y hy0 hy1 => by
      refine Nat.floor_le_of_le ?_
      push_cast
      nlinarith [sq_nonneg (m : ℝ)]
    unfold denseEdgeCounts
    split_ifs with h1 h2
    · have h3 : ((2 * ⌊f ⟨(r, s), h1⟩ * ((m : ℝ) ^ 2 / 2)⌋₊ : ℕ) : ℝ) ≤ m * m := by
        push_cast
        have := Nat.floor_le (show 0 ≤ f ⟨(r, s), h1⟩ * ((m : ℝ) ^ 2 / 2) by
          have := (hf ⟨(r, s), h1⟩).1; positivity)
        nlinarith [(hf ⟨(r, s), h1⟩).2, sq_nonneg (m : ℝ)]
      exact_mod_cast h3
    · exact hfl _ (hf _).1.le (hf _).2
    · exact hfl _ (hf _).1.le (hf _).2
  -- the sum over the pairs of blocks
  set c : BlockPair B → ℕ → ℝ := fun x m =>
    -(Real.log (realChoose (pairSlots (fun _ => m) x) (pairCount (denseEdgeCounts B m f) x)) +
        Real.log (pairSlots (fun _ => m) x + 1)) +
      pairSlots (fun _ => m) x * Real.binEntropy
        ((pairCount (denseEdgeCounts B m f) x : ℝ) / pairSlots (fun _ => m) x) with hc
  have hsum : ∀ m : ℕ,
      Real.log (denseIntegratedLikelihood (denseEdgeCounts B m f) (fun _ => m)) +
        denseEntropyT (denseEdgeCounts B m f) (fun _ => m) = ∑ x, c x m := fun m => by
    rw [log_denseIntegratedLikelihood _ (he m) (hd m) _ (hle m),
      appA_denseEntropyT_eq_sum _ (he m) (hd m), ← sum_neg_distrib, ← sum_add_distrib]
  have hfun : (fun m : ℕ =>
      (Real.log (denseIntegratedLikelihood (denseEdgeCounts B m f) (fun _ => m)) +
        denseEntropyT (denseEdgeCounts B m f) (fun _ => m)) / Real.log m) =
      fun m : ℕ => (∑ x, c x m) / Real.log m := funext fun m => by rw [hsum m]
  rw [hfun]
  have hcard : (Fintype.card (BlockPair B) : ℝ) = B * (B + 1) / 2 := by
    rw [appA_card_blockPair, appA_multichoose_two_cast]
  have hg : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C : BlockPair B → ℝ := fun x => 9 + Real.log 2 - Real.log (f x / 2) / 2 -
    Real.log (1 - f x) / 2 + Real.log 2 / 2
  refine appA_tendsto_div_of_abs_sub_le
    (u := fun m => -(Fintype.card (BlockPair B) : ℝ) * Real.log m) (C := ∑ x, C x) hg ?_ ?_
  · rw [← hcard]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with m hm
    field_simp
  · have hev : ∀ x : BlockPair B, ∀ᶠ m : ℕ in atTop, |c x m + Real.log m| ≤ C x := by
      intro x
      obtain ⟨hf0, hf1⟩ := hf x
      have hT : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num)
      filter_upwards [hT.eventually_ge_atTop (max (2 / f x) (1 / (1 - f x))),
        eventually_ge_atTop 1] with m hm hm1
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hM : ∃ j : ℕ, pairSlots (fun _ => m) x = j / 2 := by
        unfold pairSlots
        split_ifs
        · exact ⟨m ^ 2, by push_cast; ring⟩
        · exact ⟨2 * (m * m), by push_cast; ring⟩
      have hMge : max (2 / f x) (1 / (1 - f x)) ≤ pairSlots (fun _ => m) x := by
        unfold pairSlots
        split_ifs
        · exact hm
        · refine hm.trans ?_; nlinarith
      have key := appA_abs_pair_add_half_log_le hf0 hf1 ((le_max_left _ _).trans hMge)
        ((le_max_right _ _).trans hMge) hM
      rw [← appA_pairCount_denseEdgeCounts] at key
      have hlogM : |Real.log m - Real.log (pairSlots (fun _ => m) x) / 2| ≤ Real.log 2 / 2 := by
        have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        unfold pairSlots
        split_ifs
        · rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
          push_cast
          rw [abs_le]; constructor <;> linarith
        · rw [Real.log_mul (by positivity) (by positivity)]
          rw [abs_le]; constructor <;> linarith
      calc |c x m + Real.log m| = |(c x m + Real.log (pairSlots (fun _ => m) x) / 2) +
            (Real.log m - Real.log (pairSlots (fun _ => m) x) / 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add key hlogM
    filter_upwards [(Filter.eventually_all (ι := BlockPair B)).mpr hev] with m hm
    calc |∑ x, c x m - -(Fintype.card (BlockPair B) : ℝ) * Real.log m| =
          |∑ x, (c x m + Real.log m)| := by
          congr 1
          rw [Finset.sum_add_distrib (s := univ) (f := fun x => c x m)
            (g := fun _ => Real.log m), sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ x, |c x m + Real.log m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, C x := sum_le_sum fun x _ => hm x

/-- **Appendix A** (`peixoto2014-hierarchical:c:dense-degree`): "typical parameters with
`p_rs = 1/2` sampled by this prior will result in dense networks with average degree `<k> =
∑_rs p_rs n_r n_s / N = N / 2`". -/
theorem avgDegree_half {B : ℕ} (n : Fin B → ℕ) (hN : 0 < ∑ r, n r) :
    (∑ r, ∑ s, (1 / 2 : ℝ) * n r * n s) / (∑ r, n r : ℕ) = (∑ r, n r : ℕ) / 2 := by
  have h : ∑ r, ∑ s, (1 / 2 : ℝ) * n r * n s = (1 / 2) * ((∑ r, n r : ℕ) : ℝ) ^ 2 := by
    rw [sq, Nat.cast_sum, sum_mul_sum, mul_sum]
    simp_rw [mul_sum, mul_assoc]
  have hN' : (0 : ℝ) < (∑ r, n r : ℕ) := by exact_mod_cast hN
  rw [h]
  field_simp

/-! ### The factorization, Eqs. (A3)-(A5) -/

/-- The integral over a product of sets of a product of functions of each coordinate is the
product of the two integrals: the step from Eq. (A3) to Eq. (A4). -/
theorem setIntegral_prod_mul_eq {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (S : Set X) (T : Set Y) (f : X → ℝ) (g : Y → ℝ) :
    ∫ z in S ×ˢ T, f z.1 * g z.2 = (∫ x in S, f x) * ∫ y in T, g y := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

/-! ### The partition prior, Eq. (A6) -/

/-- The integral of Eq. (A6): `B! ∫ ∏_r p_r^{n_r} = B! ∏_r n_r! / (N + B)!`. -/
theorem appA_partitionPrior_eq {N B : ℕ} (b : Fin N → Fin (B + 1)) :
    (B.factorial : ℝ) * simplexIntegral (0 : Fin (B + 1)) (partitionLikelihood (blockSizes b)) =
      B.factorial * (∏ r, ((blockSizes b r).factorial : ℝ)) / ((N + B).factorial : ℝ) := by
  have h := appA_simplexIntegral_prod_pow (0 : Fin (B + 1)) (blockSizes b)
  rw [sum_blockSizes, Fintype.card_fin, show N + (B + 1) - 1 = N + B by omega] at h
  rw [mul_div_assoc, ← h]
  rfl

/-- **Eq. (A6)** (`peixoto2014-hierarchical:eq:A6`): with `P({p_r} | B) = Dirichlet(1, …, 1)`,
"`ln P({b_i} | B) = -ln ((B, N)) - ln N! + ∑_r ln n_r!`, which is identical to the partition
description length of Eq. (7), i.e., `ln P({b_i} | B) = -L^0_t`". The labels are `Fin (B + 1)`. -/
theorem log_partitionPrior {N B : ℕ} (b : Fin N → Fin (B + 1)) :
    Real.log (B.factorial *
        simplexIntegral (0 : Fin (B + 1)) (partitionLikelihood (blockSizes b))) =
      -partitionDL b := by
  rw [appA_partitionPrior_eq]
  have hprod : (0 : ℝ) < ∏ r, ((blockSizes b r).factorial : ℝ) :=
    prod_pos fun r _ => by exact_mod_cast (blockSizes b r).factorial_pos
  have hB : (0 : ℝ) < B.factorial := by exact_mod_cast B.factorial_pos
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hNB : (0 : ℝ) < (N + B).factorial := by exact_mod_cast (N + B).factorial_pos
  have hmc : ((B + 1).multichoose N : ℝ) * N.factorial * B.factorial = (N + B).factorial := by
    rw [Nat.multichoose_eq, show B + 1 + N - 1 = N + B by omega]
    have := Nat.add_choose_mul_factorial_mul_factorial B N
    rw [add_comm B N, mul_assoc, mul_comm B.factorial, ← mul_assoc] at this
    exact_mod_cast this
  have hmcpos : (0 : ℝ) < (B + 1).multichoose N := by
    exact_mod_cast appA_multichoose_pos (by omega) N
  unfold partitionDL
  rw [Real.log_div (by positivity) hNB.ne', Real.log_mul hB.ne' hprod.ne', Real.log_prod
    (fun r _ => by positivity), ← hmc, Real.log_mul (by positivity) hB.ne',
    Real.log_mul hmcpos.ne' hN.ne']
  ring

/-! ### The sparse model, Eqs. (A9)-(A11) -/

/-- **Appendix A** (`peixoto2014-hierarchical:c:sparse-max`): "by maximizing Eq. (A9) with
respect to `{q_rs}`, one obtains `max ln P ≃ -ln Ω = -S_t`, as long as `m_rs ≫ 1` or `m_rs = 0`":
the maximum over the simplex is attained at `q_rs = m_rs / E`, and its logarithm is within
`ln ((K, E))` below `-ln Ω`, `K = B(B + 1)/2`. -/
theorem sparseLikelihood_max_bounds {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    let e := blockMatrix (G.adjMatrix ℕ) b
    let E := #G.edgeFinset
    let qhat : BlockPair (B + 1) → ℝ := fun x => (pairCount e x : ℝ) / E
    IsGreatest {y | ∃ q : BlockPair (B + 1) → ℝ, (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 ∧
        y = sparseLikelihood e (blockSizes b) E q} (sparseLikelihood e (blockSizes b) E qhat) ∧
      -entropyT e (blockSizes b) -
          Real.log ((Fintype.card (BlockPair (B + 1))).multichoose E) ≤
        Real.log (sparseLikelihood e (blockSizes b) E qhat) ∧
      Real.log (sparseLikelihood e (blockSizes b) E qhat) ≤ -entropyT e (blockSizes b) := by
  intro e E qhat
  set m := pairCount e with hm
  have hsum : ∑ x, m x = E := appA_sum_pairCount G b
  have hΩ : (0 : ℝ) < omegaT e (blockSizes b) := by exact_mod_cast appA_omegaT_pos G b
  have hfac : ∀ q : BlockPair (B + 1) → ℝ, sparseLikelihood e (blockSizes b) E q =
      (E.factorial : ℝ) / omegaT e (blockSizes b) / (∏ x, ((m x).factorial : ℝ)) *
        ∏ x, q x ^ m x := fun q => by
    unfold sparseLikelihood; ring
  have hD : (0 : ℝ) < ∏ x, ((m x).factorial : ℝ) :=
    prod_pos fun x _ => by exact_mod_cast (m x).factorial_pos
  have hc : (0 : ℝ) <
      (E.factorial : ℝ) / omegaT e (blockSizes b) / ∏ x, ((m x).factorial : ℝ) := by
    have : (0 : ℝ) < E.factorial := by exact_mod_cast E.factorial_pos
    positivity
  have hqhat : qhat = fun x => (m x : ℝ) / (∑ j, m j : ℕ) := by
    funext x; simp only [qhat, hsum, m]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos E with hE | hE
    · have hm0 : ∀ x, m x = 0 := fun x => by
        have := single_le_sum (fun j (_ : j ∈ univ) => Nat.zero_le (m j)) (mem_univ x)
        omega
      refine ⟨fun x => if x = ⟨(0, 0), le_rfl⟩ then 1 else 0, fun x => by positivity,
        by simp, ?_⟩
      rw [hfac, hfac]
      simp [hm0]
    · refine ⟨qhat, fun x => by positivity, ?_, rfl⟩
      simp only [qhat]
      rw [← sum_div, ← Nat.cast_sum]
      change ((∑ x, m x : ℕ) : ℝ) / E = 1
      rw [hsum]
      exact div_self (by exact_mod_cast hE.ne')
  · rintro y ⟨q, hq, hq1, rfl⟩
    rw [hfac, hfac, hqhat]
    exact mul_le_mul_of_nonneg_left (appA_prod_pow_le_prod_div_pow m q hq hq1.le) hc.le
  · have hP : 0 < ∏ x, ((m x : ℝ) / (∑ j, m j : ℕ)) ^ m x :=
      prod_pos fun i _ => Finset.div_sum_pow_pos univ m (mem_univ i)
    have hlogP := Finset.log_prod_div_pow_eq_neg_mul_entropy univ m
    have hup := Finset.log_multinomial_le_mul_entropy univ m
    have hlo := Finset.mul_entropy_le_log_multinomial_add univ m
    have hspec : (∏ x, ((m x).factorial : ℝ)) * (Nat.multinomial univ m : ℝ) =
        ((∑ x, m x : ℕ).factorial : ℝ) := by exact_mod_cast Nat.multinomial_spec univ m
    have hmpos : (0 : ℝ) < Nat.multinomial univ m := by
      exact_mod_cast Nat.multinomial_pos _ _
    have hlogval : Real.log (sparseLikelihood e (blockSizes b) E qhat) =
        -entropyT e (blockSizes b) + Real.log (Nat.multinomial univ m) +
          Real.log (∏ x, ((m x : ℝ) / (∑ j, m j : ℕ)) ^ m x) := by
      rw [hfac, hqhat, ← hsum, ← hspec]
      unfold entropyT
      rw [Real.log_mul (by positivity) hP.ne', Real.log_div (by positivity) hD.ne',
        Real.log_div (by positivity) hΩ.ne', Real.log_mul hD.ne' hmpos.ne']
      ring
    rw [hlogval, hlogP]
    rw [card_univ] at hlo
    simp only [hsum] at hlo hup ⊢
    constructor <;> linarith

/-- **Eqs. (A10)-(A11)** (`peixoto2014-hierarchical:eq:bms_sparse`): with the flat Dirichlet
prior on `{q_rs}`, "the integrated likelihood can be computed exactly",
`P(G | {b_i}, B) = [Ω({e_rs}, {n_r}) × ((((B, 2)), E))]^{-1}`. -/
theorem sparseIntegratedLikelihood {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    (Fintype.card (BlockPair (B + 1)) - 1).factorial *
        simplexIntegral (⟨(0, 0), le_rfl⟩ : BlockPair (B + 1))
          (sparseLikelihood (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) (#G.edgeFinset)) =
      ((omegaT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) : ℝ) *
        (((B + 1).multichoose 2).multichoose (#G.edgeFinset) : ℝ))⁻¹ := by
  set e := blockMatrix (G.adjMatrix ℕ) b
  set Ω := omegaT e (blockSizes b)
  have hΩ : (0 : ℝ) < Ω := by exact_mod_cast appA_omegaT_pos G b
  have hprod : (0 : ℝ) < ∏ x, ((pairCount e x).factorial : ℝ) :=
    prod_pos fun x _ => by exact_mod_cast (pairCount e x).factorial_pos
  have hfun : sparseLikelihood e (blockSizes b) #G.edgeFinset = fun q =>
      (((#G.edgeFinset).factorial : ℝ) / Ω / ∏ x, ((pairCount e x).factorial : ℝ)) *
        ∏ x, q x ^ pairCount e x := by
    funext q
    unfold sparseLikelihood
    ring
  have hint := appA_simplexIntegral_prod_pow (⟨(0, 0), le_rfl⟩ : BlockPair (B + 1))
    (pairCount e)
  rw [appA_sum_pairCount G b] at hint
  obtain ⟨L, hL⟩ : ∃ L, Fintype.card (BlockPair (B + 1)) = L + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨⟨(0, 0), le_rfl⟩⟩)).symm⟩
  rw [hfun, ← appA_card_blockPair, hL]
  unfold simplexIntegral
  rw [integral_const_mul]
  unfold simplexIntegral at hint
  rw [hint, hL, mul_inv, ← appA_factorial_mul_div_eq_inv_multichoose,
    show #G.edgeFinset + (L + 1) - 1 = L + #G.edgeFinset by omega, Nat.add_sub_cancel]
  field_simp

theorem card_blockPair (B : ℕ) : Fintype.card (BlockPair B) = B.multichoose 2 := by
  exact appA_card_blockPair B

/-- **Appendix A** (`peixoto2014-hierarchical:c:bms-equals-mdl`): "by inserting Eq. (A11) into
Eq. (A5), and comparing with Eq. (10), we see that `ln P(G, {b_i} | B) = -Σ_{L=1}`, and we
conclude reassuringly that the MDL approach is fully equivalent to BMS when all model constraints
are compatible". -/
theorem log_integratedLikelihood {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    Real.log (integratedLikelihood G b) =
      -(entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        flatModelDL b #G.edgeFinset) := by
  have hΩ : (0 : ℝ) < omegaT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) := by
    exact_mod_cast appA_omegaT_pos G b
  have hC : (0 : ℝ) < (((B + 1).multichoose 2).multichoose (#G.edgeFinset) : ℕ) := by
    exact_mod_cast appA_multichoose_pos (appA_multichoose_pos (by omega) 2) _
  have hP : (0 : ℝ) <
      B.factorial * simplexIntegral (0 : Fin (B + 1)) (partitionLikelihood (blockSizes b)) := by
    rw [appA_partitionPrior_eq]
    have := prod_pos fun r (_ : r ∈ univ) => (by
      exact_mod_cast (blockSizes b r).factorial_pos : (0 : ℝ) < (blockSizes b r).factorial)
    have := (by exact_mod_cast B.factorial_pos : (0 : ℝ) < B.factorial)
    have := (by exact_mod_cast (N + B).factorial_pos : (0 : ℝ) < (N + B).factorial)
    positivity
  unfold integratedLikelihood
  rw [sparseIntegratedLikelihood, Real.log_mul (by positivity) hP.ne', log_partitionPrior,
    Real.log_inv, Real.log_mul hΩ.ne' hC.ne']
  unfold entropyT flatModelDL partitionDL
  ring

/-- The integrated likelihood is positive. -/
theorem integratedLikelihood_pos {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) : 0 < integratedLikelihood G b := by
  have hΩ : (0 : ℝ) < omegaT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) := by
    exact_mod_cast appA_omegaT_pos G b
  have hC : (0 : ℝ) < (((B + 1).multichoose 2).multichoose (#G.edgeFinset) : ℕ) := by
    exact_mod_cast appA_multichoose_pos (appA_multichoose_pos (by omega) 2) _
  have hP : (0 : ℝ) <
      B.factorial * simplexIntegral (0 : Fin (B + 1)) (partitionLikelihood (blockSizes b)) := by
    rw [appA_partitionPrior_eq]
    have := prod_pos fun r (_ : r ∈ univ) => (by
      exact_mod_cast (blockSizes b r).factorial_pos : (0 : ℝ) < (blockSizes b r).factorial)
    have := (by exact_mod_cast B.factorial_pos : (0 : ℝ) < B.factorial)
    have := (by exact_mod_cast (N + B).factorial_pos : (0 : ℝ) < (N + B).factorial)
    positivity
  unfold integratedLikelihood
  rw [sparseIntegratedLikelihood]
  positivity

/-- **Appendix A** (`peixoto2014-hierarchical:c:bms-equals-mdl`), in exponential form: the
integrated likelihood is `P(G, {b_i} | B) = exp(-Σ_{L=1})`, positive, with
`Σ_{L=1} = S_t + L_{L=1}` the description length of Eq. (10). -/
theorem integratedLikelihood_eq_exp {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    integratedLikelihood G b =
      Real.exp (-(entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        flatModelDL b #G.edgeFinset)) := by
  rw [← log_integratedLikelihood, Real.exp_log (integratedLikelihood_pos G b)]

/-- **Eqs. (A3)-(A5)** (`peixoto2014-hierarchical:eq:il_summary`): the integrated likelihood,
defined as the product (A5) of the two integrals of Eq. (A4), is the integral (A3) of the joint
probability `P(G | {q_rs}, {b_i}) P({b_i} | {p_r}) P({q_rs}) P({p_r})` over both sets of
parameters, with the flat Dirichlet densities `(K - 1)!` and `B!` (`K = ((B + 1, 2))` pairs of
blocks, `B + 1` blocks). -/
theorem integratedLikelihood_eq_joint {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    integratedLikelihood G b =
      ∫ z in {x : {i // i ≠ (⟨(0, 0), le_rfl⟩ : BlockPair (B + 1))} → ℝ |
          (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ×ˢ
        {y : {i // i ≠ (0 : Fin (B + 1))} → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1},
        sparseLikelihood (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) #G.edgeFinset
            (simplexPoint _ z.1) *
          partitionLikelihood (blockSizes b) (simplexPoint _ z.2) *
          ((Fintype.card (BlockPair (B + 1)) - 1).factorial * B.factorial) := by
  rw [integral_mul_const, setIntegral_prod_mul_eq (f := fun x =>
      sparseLikelihood (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) #G.edgeFinset
        (simplexPoint _ x)) (g := fun y => partitionLikelihood (blockSizes b) (simplexPoint _ y))]
  unfold integratedLikelihood simplexIntegral
  ring

/-! ### The penalties in the dense case -/

/-- The MDL penalty of the flat model with `B` blocks of `m` nodes and `E` edges:
`L_{L=1} = ln ((((B, 2)), E)) + ln ((B, N)) + ln N! - B ln m!`, `N = B m`. -/
noncomputable def penaltyMDL (B m E : ℕ) : ℝ :=
  Real.log ((B.multichoose 2).multichoose E) + Real.log (B.multichoose (B * m)) +
    Real.log (B * m).factorial - B * Real.log m.factorial

/-- The penalty of dense BMS with `B` blocks of `m` nodes, measured from the exact entropy
`∑_{r ≥ s} ln C(M_rs, m_rs)` of the ensemble of Eq. (A1): by Eq. (A7) it is
`∑_{r ≥ s} ln(M_rs + 1)`, plus the partition term `-ln P({b_i} | B)` of Eq. (A6). -/
noncomputable def penaltyBMS (B m : ℕ) : ℝ :=
  (B * (B - 1) / 2 : ℕ) * Real.log ((m : ℝ) ^ 2 + 1) + B * Real.log ((m : ℝ) ^ 2 / 2 + 1) +
    Real.log (B.multichoose (B * m)) + Real.log (B * m).factorial - B * Real.log m.factorial

/-- **Appendix A** (`peixoto2014-hierarchical:c:dense-penalties`), MDL: "if one assumes
`N ≫ B^2`, `E ∝ N^2`, and equal block sizes `n_r = N/B`, both penalties become `∼ B(B + 1) ln N +
N ln B`": as `N = B m → ∞` with `B ≥ 1` fixed and `ln E / ln N → 2`,
`(L_{L=1} - N ln B) / ln N → B(B + 1) - 2 + (B - 1)/2`. -/
theorem penalty_mdl_tendsto (B : ℕ) (hB : 1 ≤ B) (E : ℕ → ℕ)
    (hE : Tendsto (fun m => Real.log (E m) / Real.log (B * m)) atTop (𝓝 2)) :
    Tendsto (fun m => (penaltyMDL B m (E m) - (B * m : ℕ) * Real.log B) / Real.log (B * m))
      atTop (𝓝 ((B : ℝ) * (B + 1) - 2 + ((B : ℝ) - 1) / 2)) := by
  set K := B.multichoose 2 with hKdef
  have hK : 1 ≤ K := appA_multichoose_pos hB 2
  have hKc : ((K - 1 : ℕ) : ℝ) = B * (B + 1) / 2 - 1 := by
    rw [Nat.cast_sub hK, hKdef, appA_multichoose_two_cast]; simp
  have hg := appA_tendsto_log_mul B hB
  have hEpos : ∀ᶠ m in atTop, 1 ≤ E m := by
    filter_upwards [hE.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      hg.eventually_gt_atTop 0] with m hm hgm
    by_contra h
    have : E m = 0 := by omega
    rw [this, Nat.cast_zero, Real.log_zero, zero_div] at hm
    linarith
  refine appA_tendsto_div_of_abs_sub_le (u := fun m => ((K - 1 : ℕ) : ℝ) * Real.log (E m) +
      ((B : ℝ) - 1) / 2 * Real.log (B * m))
    (C := ((K - 1 : ℕ) : ℝ) * Real.log (K + 1) + Real.log (K - 1).factorial +
      (((B - 1 : ℕ) : ℝ) * Real.log (B + 1) + Real.log (B - 1).factorial + B * Real.log B + 1 +
        B)) hg ?_ ?_
  · have hlim := (hE.const_mul ((K - 1 : ℕ) : ℝ)).add_const (((B : ℝ) - 1) / 2)
    rw [hKc] at hlim ⊢
    convert hlim.congr' ?_ using 2
    · ring
    · filter_upwards [hg.eventually_gt_atTop 0] with m hm
      field_simp
  · filter_upwards [hEpos, eventually_ge_atTop 1] with m hEm hm
    have h1 := appA_abs_log_multichoose_sub_le hK hEm
    have h2 := appA_abs_partition_sub_le hB hm
    unfold penaltyMDL
    calc _ ≤ |Real.log (K.multichoose (E m)) - ((K - 1 : ℕ) : ℝ) * Real.log (E m)| +
          |Real.log (B.multichoose (B * m)) + Real.log (B * m).factorial -
            B * Real.log m.factorial - (B * m : ℕ) * Real.log B -
              ((B : ℝ) - 1) / 2 * Real.log (B * m)| := by
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          congr 1
          ring
      _ ≤ _ := add_le_add h1 h2

/-- **Appendix A** (`peixoto2014-hierarchical:c:dense-penalties`), dense BMS: the same with
`(penalty - N ln B) / ln N → B(B + 1) + (B - 1)/2`. -/
theorem penalty_bms_tendsto (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun m => (penaltyBMS B m - (B * m : ℕ) * Real.log B) / Real.log (B * m))
      atTop (𝓝 ((B : ℝ) * (B + 1) + ((B : ℝ) - 1) / 2)) := by
  have hg := appA_tendsto_log_mul B hB
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hc : ((B * (B - 1) / 2 : ℕ) : ℝ) = B * (B - 1) / 2 := by
    rw [Nat.cast_div_charZero (even_iff_two_dvd.mp (Nat.even_mul_pred_self B)), Nat.cast_mul,
      Nat.cast_sub hB, Nat.cast_one, Nat.cast_ofNat]
  refine appA_tendsto_div_of_abs_sub_le
    (u := fun m => ((B : ℝ) * (B + 1) + ((B : ℝ) - 1) / 2) * Real.log (B * m))
    (C := B * (B - 1) / 2 * Real.log 2 + B * Real.log 2 + B * (B + 1) * Real.log B +
      (((B - 1 : ℕ) : ℝ) * Real.log (B + 1) + Real.log (B - 1).factorial + B * Real.log B + 1 +
        B)) hg ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with m hm
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    obtain ⟨h1, h2⟩ := appA_abs_log_sq_add_one_sub_le hm
    have h3 := appA_abs_partition_sub_le hB hm
    have hlog : Real.log ((B : ℝ) * m) = Real.log B + Real.log m :=
      Real.log_mul (by linarith) (by linarith)
    have hlB : 0 ≤ Real.log B := Real.log_nonneg hB'
    have hBB : 0 ≤ (B : ℝ) * (B - 1) / 2 := by
      have : (0 : ℝ) ≤ B - 1 := by linarith
      positivity
    unfold penaltyBMS
    rw [hc]
    rw [abs_le] at h1 h2 h3 ⊢
    rw [hlog] at h3 ⊢
    constructor <;> nlinarith

end Peixoto2014Hierarchical

end
