module

public import Peixoto2014Hierarchical.ModelSelection
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section II.B.1: merging two small isolated blocks

Two fully isolated blocks of `n_c` nodes and `e_c / 2` edges each, beside a remaining network
whose lowest level has `B` blocks and whose next level has `B₁` blocks; the top of the hierarchy
splits into the branch of the two small blocks and the branch of the rest (Fig. 3(d)). Merging
the two small blocks changes the nested description length, Eq. (5), by `mergeDelta B B₁ M n_c
e_c` (`descriptionLength_merge`), where `M` is the total number of nodes. The expression does
not involve the number of edges of the remaining network (`descriptionLength_merge_eq`).

The paper prints `ΔΣ_nested = ΔS_t + ln n_c - ln ((3, e_c)) + ln(B + 1) - ln(B + N - 1) -
ln(B₁ + B + 2)`. That expression is not the difference of Eq. (5): it lacks the change of the
lowest partition term, `-ln C(2n_c, n_c)`, and the `ln 2` of the next level, and has `ln n_c` in
their place; and its node term is `-ln(B + N - 1)` where the difference has
`-ln(N + 2n_c + B + 1)`. It always exceeds the exact difference (`mergeDelta_lt_printed`). The
exact difference is within `2 ln 2` of `ΔS_t - ln C(2n_c, n_c) - ln[(e_c + 2)(e_c + 1)] - ln(M +
B)` (`mergeDelta_approx`), so its dependence on `N` and `B` is logarithmic, as the paper says, and
the sign of that expression decides the merge up to `2 ln 2` (`mergeDelta_neg_of`,
`mergeDelta_pos_of`). With `ΔS_t ≃ e_c ln 2` (`mergeEntropy_tendsto`,
`log_two_mul_le_mergeEntropyLimit`) and `ln C(2n_c, n_c) = 2 n_c ln 2 - (1/2) ln(π n_c) + o(1)`,
the threshold is `(e_c - 2 n_c) ln 2 ≃ ln(M + B) + ln[(e_c + 2)(e_c + 1)] - (1/2) ln(π n_c)`, all
logarithmic terms; the paper's `e*_c ≃ [ln(B + N) - ln n_c] / ln 2` has neither the term
`-2 n_c ln 2` nor the `ln[(e_c + 2)(e_c + 1)]` of its own expression.

In the flat model the same merge changes Eq. (10) by an amount that decreases strictly with the
number of edges `E` and of nodes `M` (`flatMergeDelta_strictAnti_edges`): the denser or larger
the remaining network, the more the flat model favours the merge.

The proof of `descriptionLength_merge` computes the difference of Eq. (5) level by level: the
entropy of the lowest level changes by `ΔS_t` (`merge_entropyT`), that of the next level by
`-ln ((3, e_c))` (`merge_entropyM`), the two partition terms by `ln(B + 1) - ln(M + B + 1) -
ln C(2n_c, n_c)` (`merge_partitionDL_zero`) and `ln 2 - ln(B + B₁ + 2)`
(`merge_partitionDL_one`), and the levels above are unchanged. -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Hierarchy Filter Topology

/-! ### Multisets and binomial coefficients -/

/-- `((K, E)) ≥ 1` for `K ≥ 1`. -/
theorem merge_multichoose_pos {K E : ℕ} (hK : 1 ≤ K) : 0 < K.multichoose E := by
  rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)

/-- `((K, E + 1)) (E + 1) = ((K, E)) (K + E)`. -/
theorem merge_multichoose_succ_mul (K E : ℕ) :
    K.multichoose (E + 1) * (E + 1) = K.multichoose E * (K + E) := by
  rcases K with _ | K
  · rcases E with _ | E <;> simp
  · rw [Nat.multichoose_eq, Nat.multichoose_eq,
      show K + 1 + (E + 1) - 1 = K + E + 1 by omega, show K + 1 + E - 1 = K + E by omega,
      ← Nat.add_one_mul_choose_eq]
    ring

/-- `((B + 1, M)) (M + B + 1) = ((B + 2, M)) (B + 1)`. -/
theorem merge_multichoose_succ_left (B M : ℕ) :
    (B + 1).multichoose M * (M + B + 1) = (B + 2).multichoose M * (B + 1) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show B + 1 + M - 1 = B + M by omega,
    show B + 2 + M - 1 = B + M + 1 by omega, ← Nat.choose_symm_add,
    show B + M + 1 = B + 1 + M by omega, ← Nat.choose_symm_add,
    show B + 1 + M = B + M + 1 by omega, ← Nat.add_one_mul_choose_eq]
  ring

/-- `ln ((B + 1, M)) - ln ((B + 2, M)) = ln(B + 1) - ln(M + B + 1)`. -/
theorem merge_log_multichoose_sub (B M : ℕ) :
    Real.log ((B + 1).multichoose M) - Real.log ((B + 2).multichoose M) =
      Real.log (B + 1) - Real.log (M + B + 1) := by
  have h : ((B + 1).multichoose M : ℝ) * ((M : ℝ) + B + 1) =
      ((B + 2).multichoose M : ℝ) * ((B : ℝ) + 1) := by
    exact_mod_cast merge_multichoose_succ_left B M
  have h1 : (0 : ℝ) < (B + 1).multichoose M := by exact_mod_cast merge_multichoose_pos (by omega)
  have h2 : (0 : ℝ) < (B + 2).multichoose M := by exact_mod_cast merge_multichoose_pos (by omega)
  have := congrArg Real.log h
  rw [Real.log_mul h1.ne' (by positivity), Real.log_mul h2.ne' (by positivity)] at this
  linarith

/-- `ln ((K, E + 1)) = ln ((K, E)) + ln(K + E) - ln(E + 1)` for `K ≥ 1`. -/
theorem merge_log_multichoose_succ {K : ℕ} (hK : 1 ≤ K) (E : ℕ) :
    Real.log (K.multichoose (E + 1)) =
      Real.log (K.multichoose E) + Real.log (K + E) - Real.log (E + 1) := by
  have h : (K.multichoose (E + 1) : ℝ) * ((E : ℝ) + 1) =
      (K.multichoose E : ℝ) * ((K : ℝ) + E) := by
    exact_mod_cast merge_multichoose_succ_mul K E
  have h1 : (0 : ℝ) < K.multichoose (E + 1) := by exact_mod_cast merge_multichoose_pos hK
  have h2 : (0 : ℝ) < K.multichoose E := by exact_mod_cast merge_multichoose_pos hK
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have := congrArg Real.log h
  rw [Real.log_mul h1.ne' (by positivity), Real.log_mul h2.ne' (by positivity)] at this
  linarith

/-- `2 ((3, e)) = (e + 2)(e + 1)`. -/
theorem merge_two_mul_multichoose_three (ec : ℕ) :
    2 * Nat.multichoose 3 ec = (ec + 2) * (ec + 1) := by
  have h := Nat.add_one_mul_choose_eq (ec + 1) 1
  rw [Nat.choose_one_right] at h
  rw [Nat.multichoose_eq, show 3 + ec - 1 = ec + 2 by omega, Nat.choose_symm_add, h]
  ring

/-- `ln C(2n, n) = ln (2n)! - 2 ln n!`. -/
theorem merge_log_choose_two_mul (n : ℕ) :
    Real.log ((2 * n).choose n) = Real.log (2 * n).factorial - 2 * Real.log n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have h' : ((2 * n).choose n : ℝ) * n.factorial * n.factorial = (2 * n).factorial := by
    exact_mod_cast h
  have hc : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [← h', Real.log_mul (by positivity) hf.ne', Real.log_mul hc.ne' hf.ne']
  ring

/-- `ln (n + 1)! = ln(n + 1) + ln n!`. -/
theorem merge_log_factorial_succ (n : ℕ) :
    Real.log (n + 1).factorial = Real.log ((n : ℝ) + 1) + Real.log n.factorial := by
  rw [Nat.factorial_succ]; push_cast
  exact Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')

/-! ### The labelling `mergeLast` -/

/-- The fibre of `mergeLast B` over a block `i < B` is the block `i` itself. -/
theorem merge_mergeLast_eq_castSucc_iff {B : ℕ} (r : Fin (B + 2)) (i : Fin B) :
    mergeLast B r = i.castSucc ↔ r = i.castSucc.castSucc := by
  simp only [mergeLast]
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    omega

/-- The fibre of `mergeLast B` over the block `B` is the pair of small blocks `B` and `B + 1`. -/
theorem merge_mergeLast_eq_last_iff {B : ℕ} (r : Fin (B + 2)) :
    mergeLast B r = Fin.last B ↔ r = (Fin.last B).castSucc ∨ r = Fin.last (B + 1) := by
  simp only [mergeLast]
  split_ifs with h
  · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    omega
  · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, true_iff]
    omega

/-- The fibre of `mergeLast B` over a block `i < B`, as a finset. -/
theorem merge_filter_castSucc {B : ℕ} (i : Fin B) :
    univ.filter (fun r => mergeLast B r = i.castSucc) = {i.castSucc.castSucc} := by
  ext r; simp [merge_mergeLast_eq_castSucc_iff]

/-- The fibre of `mergeLast B` over the block `B`, as a finset. -/
theorem merge_filter_last (B : ℕ) :
    univ.filter (fun r => mergeLast B r = Fin.last B) =
      {(Fin.last B).castSucc, Fin.last (B + 1)} := by
  ext r; simp [merge_mergeLast_eq_last_iff]

/-- The two small blocks are distinct. -/
theorem merge_castSucc_last_ne (B : ℕ) : (Fin.last B).castSucc ≠ Fin.last (B + 1) :=
  (Fin.castSucc_lt_last _).ne

/-- After the merge, a block other than the merged one keeps its size. -/
theorem merge_blockSizes_castSucc {M B : ℕ} (b : Fin M → Fin (B + 2)) (i : Fin B) :
    blockSizes (mergeLast B ∘ b) i.castSucc = blockSizes b i.castSucc.castSucc := by
  rw [blockSizes_comp, merge_filter_castSucc, sum_singleton]

/-- The merged block has the nodes of both small blocks. -/
theorem merge_blockSizes_last {M B : ℕ} (b : Fin M → Fin (B + 2)) :
    blockSizes (mergeLast B ∘ b) (Fin.last B) =
      blockSizes b (Fin.last B).castSucc + blockSizes b (Fin.last (B + 1)) := by
  rw [blockSizes_comp, merge_filter_last, sum_pair (merge_castSucc_last_ne B)]

/-- After the merge, the edge counts between blocks other than the merged one are unchanged. -/
theorem merge_blockMatrix_castSucc {B : ℕ} (A : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (i j : Fin B) :
    blockMatrix A (mergeLast B) i.castSucc j.castSucc =
      A i.castSucc.castSucc j.castSucc.castSucc := by
  simp only [blockMatrix, merge_filter_castSucc, sum_singleton]

/-- The merged diagonal entry of two isolated blocks is the sum of their diagonal entries. -/
theorem merge_blockMatrix_last_last {B : ℕ} (A : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (hA : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) → A x y = 0) :
    blockMatrix A (mergeLast B) (Fin.last B) (Fin.last B) =
      A (Fin.last B).castSucc (Fin.last B).castSucc +
        A (Fin.last (B + 1)) (Fin.last (B + 1)) := by
  have hne := merge_castSucc_last_ne B
  simp only [blockMatrix, merge_filter_last, sum_pair hne]
  rw [hA _ _ hne (Or.inl rfl), hA _ _ hne.symm (Or.inr rfl)]
  ring

/-- The merged block of two isolated blocks is isolated. -/
theorem merge_blockMatrix_last_ne {B : ℕ} (A : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (hA : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) → A x y = 0)
    (s : Fin (B + 1)) (hs : s ≠ Fin.last B) :
    blockMatrix A (mergeLast B) (Fin.last B) s = 0 := by
  simp only [blockMatrix]
  refine sum_eq_zero fun r hr => sum_eq_zero fun s' hs' => ?_
  rw [mem_filter, merge_mergeLast_eq_last_iff] at hr
  rw [mem_filter] at hs'
  refine hA r s' ?_ hr.2
  rintro rfl
  rcases hr.2 with h | h
  · exact hs (hs'.2 ▸ (merge_mergeLast_eq_last_iff r).2 (Or.inl h))
  · exact hs (hs'.2 ▸ (merge_mergeLast_eq_last_iff r).2 (Or.inr h))

/-! ### Positivity of the counts -/

/-- Between two blocks there are at most `n_r n_s` edges: `e_rs ≤ n_r n_s`. -/
theorem merge_blockMatrix_le_mul {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r s : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r s ≤ blockSizes b r * blockSizes b s := by
  simp only [blockMatrix, blockSizes]
  calc ∑ i ∈ univ.filter (fun i => b i = r), ∑ j ∈ univ.filter (fun j => b j = s),
        G.adjMatrix ℕ i j
      ≤ ∑ i ∈ univ.filter (fun i => b i = r), ∑ j ∈ univ.filter (fun j => b j = s), 1 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    _ = _ := by simp only [sum_const, smul_eq_mul, mul_one]

/-- Inside a block the edge ends number at most `n_r (n_r - 1)`, since the adjacency matrix has a
zero diagonal: `e_rr ≤ n_r (n_r - 1) = 2 C(n_r, 2)`. -/
theorem merge_blockMatrix_diag_le {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r : Fin B) :
    blockMatrix (G.adjMatrix ℕ) b r r ≤ blockSizes b r * (blockSizes b r - 1) := by
  simp only [blockMatrix, blockSizes]
  set S := univ.filter (fun i => b i = r)
  calc ∑ i ∈ S, ∑ j ∈ S, G.adjMatrix ℕ i j ≤ ∑ i ∈ S, (#S - 1) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sum_erase S (f := fun j => G.adjMatrix ℕ i j) (a := i) (by simp),
          ← card_erase_of_mem hi, card_eq_sum_ones]
        refine sum_le_sum fun j _ => ?_
        rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    _ = #S * (#S - 1) := by rw [sum_const, smul_eq_mul]

/-- Every factor of `Ω_t` of the block matrix of a simple graph is at least `1`, so `Ω_t ≥ 1`. -/
theorem merge_omegaT_pos {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    0 < omegaT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) := by
  refine Nat.mul_pos (prod_pos fun r _ => prod_pos fun s _ =>
    Nat.choose_pos (merge_blockMatrix_le_mul G b r s)) (prod_pos fun r _ => Nat.choose_pos ?_)
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (merge_blockMatrix_diag_le G b r)

/-- A nonzero entry of a block matrix lies between two nonempty blocks. -/
theorem merge_blockSizes_pos_of_ne_zero {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (c : Fin n → Fin B) {r s : Fin B} (h : blockMatrix A c r s ≠ 0) :
    1 ≤ blockSizes c r ∧ 1 ≤ blockSizes c s := by
  simp only [blockMatrix] at h
  simp only [blockSizes, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]
  constructor
  · intro h'; rw [h', sum_empty] at h; exact h rfl
  · intro h'; simp only [h', sum_empty, sum_const_zero] at h; exact h rfl

/-- Every factor of `Ω_m` of a block matrix is at least `1`, so `Ω_m ≥ 1`. -/
theorem merge_omegaM_pos {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n → Fin B) :
    0 < omegaM (blockMatrix A c) (blockSizes c) := by
  refine Nat.mul_pos (prod_pos fun r _ => prod_pos fun s _ => ?_) (prod_pos fun r _ => ?_)
  · rcases eq_or_ne (blockMatrix A c r s) 0 with h | h
    · rw [h, Nat.multichoose_zero_right]; exact Nat.one_pos
    · obtain ⟨h1, h2⟩ := merge_blockSizes_pos_of_ne_zero A c h
      exact merge_multichoose_pos
        (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  · rcases eq_or_ne (blockMatrix A c r r / 2) 0 with h | h
    · rw [h, Nat.multichoose_zero_right]; exact Nat.one_pos
    · have h' : blockMatrix A c r r ≠ 0 := by intro h'; rw [h'] at h; exact h rfl
      exact merge_multichoose_pos
        (merge_multichoose_pos (merge_blockSizes_pos_of_ne_zero A c h').1)

/-- `∏_r ∏_{s < r} F r s` is the product over the first `k` blocks times the row of the last. -/
theorem merge_prod_lower {k : ℕ} (F : Fin (k + 1) → Fin (k + 1) → ℕ) :
    ∏ r, ∏ s ∈ univ.filter (· < r), F r s =
      (∏ i : Fin k, ∏ j ∈ univ.filter (· < i), F i.castSucc j.castSucc) *
        ∏ s ∈ univ.filter (· < Fin.last k), F (Fin.last k) s := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [filter_gt_eq_Iio, filter_gt_eq_Iio, ← Fin.map_castSuccEmb_Iio, prod_map]
  rfl

/-! ### The lowest level: `ΔS_t` -/

/-- `Ω_t` before the merge: the factors of the other blocks, times `C(C(n_c, 2), e_c / 2)` for
each small block; the factors between a small block and another block are `C(·, 0) = 1`. -/
theorem merge_omegaT_unmerged {B : ℕ} (e : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (n : Fin (B + 2) → ℕ) (nc ec : ℕ) (hsize₁ : n (Fin.last B).castSucc = nc)
    (hsize₂ : n (Fin.last (B + 1)) = nc)
    (hint₁ : e (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : e (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) → e x y = 0) :
    omegaT e n =
      (∏ i : Fin B, ∏ j ∈ univ.filter (· < i),
        (n i.castSucc.castSucc * n j.castSucc.castSucc).choose
          (e i.castSucc.castSucc j.castSucc.castSucc)) *
      (∏ i : Fin B, ((n i.castSucc.castSucc).choose 2).choose
        (e i.castSucc.castSucc i.castSucc.castSucc / 2)) *
      ((nc.choose 2).choose (ec / 2) * (nc.choose 2).choose (ec / 2)) := by
  simp only [omegaT]
  rw [merge_prod_lower, merge_prod_lower, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have h1 : ∏ s ∈ univ.filter (· < Fin.last (B + 1)),
      (n (Fin.last (B + 1)) * n s).choose (e (Fin.last (B + 1)) s) = 1 :=
    prod_eq_one fun s hs => by
      rw [hiso _ _ (mem_filter.1 hs).2.ne' (Or.inr rfl), Nat.choose_zero_right]
  have h2 : ∏ s ∈ univ.filter (· < Fin.last B),
      (n (Fin.last B).castSucc * n s.castSucc).choose (e (Fin.last B).castSucc s.castSucc) = 1 :=
    prod_eq_one fun s hs => by
      rw [hiso _ _ (Fin.castSucc_lt_castSucc_iff.2 (mem_filter.1 hs).2).ne' (Or.inl rfl),
        Nat.choose_zero_right]
  rw [h1, h2, hsize₁, hsize₂, hint₁, hint₂]
  ring

/-- `Ω_t` after the merge: the same factors of the other blocks, times `C(C(2 n_c, 2), e_c)` for
the merged block; its factors with the other blocks are `C(·, 0) = 1`. -/
theorem merge_omegaT_merged {B : ℕ} (e : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (n : Fin (B + 2) → ℕ) (n' : Fin (B + 1) → ℕ) (nc ec : ℕ)
    (hn : ∀ i : Fin B, n' i.castSucc = n i.castSucc.castSucc) (hlast : n' (Fin.last B) = 2 * nc)
    (hint₁ : e (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : e (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) → e x y = 0) :
    omegaT (blockMatrix e (mergeLast B)) n' =
      (∏ i : Fin B, ∏ j ∈ univ.filter (· < i),
        (n i.castSucc.castSucc * n j.castSucc.castSucc).choose
          (e i.castSucc.castSucc j.castSucc.castSucc)) *
      (∏ i : Fin B, ((n i.castSucc.castSucc).choose 2).choose
        (e i.castSucc.castSucc i.castSucc.castSucc / 2)) *
      ((2 * nc).choose 2).choose ec := by
  simp only [omegaT]
  rw [merge_prod_lower, Fin.prod_univ_castSucc]
  have h1 : ∏ s ∈ univ.filter (· < Fin.last B),
      (n' (Fin.last B) * n' s).choose (blockMatrix e (mergeLast B) (Fin.last B) s) = 1 :=
    prod_eq_one fun s hs => by
      rw [merge_blockMatrix_last_ne e hiso s (mem_filter.1 hs).2.ne, Nat.choose_zero_right]
  rw [h1, merge_blockMatrix_last_last e hiso, hint₁, hint₂, hlast]
  simp only [merge_blockMatrix_castSucc, hn]
  rw [show (ec + ec) / 2 = ec by omega]
  ring

/-- `ln(P Q X) - ln(P Q Y²) = ln X - 2 ln Y` when no factor vanishes. -/
theorem merge_log_sub {P Q X Y : ℕ} (h1 : 0 < P * Q * X) (h2 : 0 < P * Q * (Y * Y)) :
    Real.log ((P * Q * X : ℕ) : ℝ) - Real.log ((P * Q * (Y * Y) : ℕ) : ℝ) =
      Real.log X - 2 * Real.log Y := by
  have hP : (P : ℝ) ≠ 0 := by norm_cast; rintro rfl; simp at h1
  have hQ : (Q : ℝ) ≠ 0 := by norm_cast; rintro rfl; simp at h1
  have hX : (X : ℝ) ≠ 0 := by norm_cast; rintro rfl; simp at h1
  have hY : (Y : ℝ) ≠ 0 := by norm_cast; rintro rfl; simp at h2
  push_cast
  rw [Real.log_mul (mul_ne_zero hP hQ) hX, Real.log_mul (mul_ne_zero hP hQ) (mul_ne_zero hY hY),
    Real.log_mul hY hY]
  ring

/-- The entropy of the lowest level changes by `ΔS_t = ln C(C(2n_c, 2), e_c) -
2 ln C(C(n_c, 2), e_c / 2)`: every other factor of `Ω_t` is unchanged, and none vanishes. -/
theorem merge_entropyT {M B : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj]
    (b : Fin M → Fin (B + 2)) (nc ec : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc)
    (hint₁ : blockMatrix (G.adjMatrix ℕ) b (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : blockMatrix (G.adjMatrix ℕ) b (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) →
      blockMatrix (G.adjMatrix ℕ) b x y = 0) :
    entropyT (blockMatrix (G.adjMatrix ℕ) (mergeLast B ∘ b)) (blockSizes (mergeLast B ∘ b)) -
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) = mergeEntropy nc ec := by
  have hlast : blockSizes (mergeLast B ∘ b) (Fin.last B) = 2 * nc := by
    rw [merge_blockSizes_last, hsize₁, hsize₂, two_mul]
  have hpos' := merge_omegaT_pos G (mergeLast B ∘ b)
  have hpos := merge_omegaT_pos G b
  rw [← blockMatrix_comp, merge_omegaT_merged _ (blockSizes b) _ nc ec
    (merge_blockSizes_castSucc b) hlast hint₁ hint₂ hiso] at hpos'
  rw [merge_omegaT_unmerged _ _ nc ec hsize₁ hsize₂ hint₁ hint₂ hiso] at hpos
  simp only [entropyT]
  rw [← blockMatrix_comp, merge_omegaT_merged _ (blockSizes b) _ nc ec
    (merge_blockSizes_castSucc b) hlast hint₁ hint₂ hiso,
    merge_omegaT_unmerged _ _ nc ec hsize₁ hsize₂ hint₁ hint₂ hiso, merge_log_sub hpos' hpos]
  rfl

/-! ### The next level: `-ln ((3, e_c))` -/

/-- `Ω_m` with an isolated last block: the factors of the other blocks, times the factor
`((((n, 2)), e / 2))` of the last block; its factors with the other blocks are `((·, 0)) = 1`. -/
theorem merge_omegaM_split {B₁ : ℕ} (E : Matrix (Fin (B₁ + 1)) (Fin (B₁ + 1)) ℕ)
    (n : Fin (B₁ + 1) → ℕ) (hrow : ∀ u, u ≠ Fin.last B₁ → E (Fin.last B₁) u = 0) :
    omegaM E n =
      (∏ i : Fin B₁, ∏ j ∈ univ.filter (· < i),
        (n i.castSucc * n j.castSucc).multichoose (E i.castSucc j.castSucc)) *
      (∏ i : Fin B₁, ((n i.castSucc).multichoose 2).multichoose (E i.castSucc i.castSucc / 2)) *
      ((n (Fin.last B₁)).multichoose 2).multichoose (E (Fin.last B₁) (Fin.last B₁) / 2) := by
  simp only [omegaM]
  rw [merge_prod_lower, Fin.prod_univ_castSucc]
  have h1 : ∏ s ∈ univ.filter (· < Fin.last B₁),
      (n (Fin.last B₁) * n s).multichoose (E (Fin.last B₁) s) = 1 :=
    prod_eq_one fun s hs => by
      rw [hrow s (mem_filter.1 hs).2.ne, Nat.multichoose_zero_right]
  rw [h1]
  ring

/-- The level-1 block `B₁` holds exactly the block `B` of the merged partition. -/
theorem merge_filter_c_last {B B₁ : ℕ} (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) :
    univ.filter (fun r => c r = Fin.last B₁) = {Fin.last B} := by
  ext r; simp [hc]

/-- A block `i < B` of the merged partition holds one block before the merge. -/
theorem merge_blockSizes_mergeLast_castSucc {B : ℕ} (i : Fin B) :
    blockSizes (mergeLast B) i.castSucc = 1 := by
  rw [blockSizes, merge_filter_castSucc, card_singleton]

/-- The merged block holds two blocks before the merge. -/
theorem merge_blockSizes_mergeLast_last (B : ℕ) :
    blockSizes (mergeLast B) (Fin.last B) = 2 := by
  rw [blockSizes, merge_filter_last, card_pair (merge_castSucc_last_ne B)]

/-- Before the merge, a level-1 block other than `B₁` has as many lowest blocks as after. -/
theorem merge_blockSizes_comp_ne {B B₁ : ℕ} (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) (t : Fin (B₁ + 1)) (ht : t ≠ Fin.last B₁) :
    blockSizes (c ∘ mergeLast B) t = blockSizes c t := by
  rw [blockSizes_comp, blockSizes, card_eq_sum_ones]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≠ Fin.last B := fun h => ht ((mem_filter.1 hr).2 ▸ (hc r).2 h)
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hr'
  exact merge_blockSizes_mergeLast_castSucc i

/-- After the merge, the level-1 block `B₁` holds one block. -/
theorem merge_blockSizes_c_last {B B₁ : ℕ} (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) : blockSizes c (Fin.last B₁) = 1 := by
  rw [blockSizes, merge_filter_c_last c hc, card_singleton]

/-- Before the merge, the level-1 block `B₁` holds the two small blocks. -/
theorem merge_blockSizes_comp_last {B B₁ : ℕ} (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) :
    blockSizes (c ∘ mergeLast B) (Fin.last B₁) = 2 := by
  rw [blockSizes_comp, merge_filter_c_last c hc, sum_singleton, merge_blockSizes_mergeLast_last]

/-- The level-1 entries of the block `B₁`: `0` to the other blocks, and the sum of the diagonal
entries of the two small blocks on the diagonal. -/
theorem merge_blockMatrix_c_last {B B₁ : ℕ} (A : Matrix (Fin (B + 2)) (Fin (B + 2)) ℕ)
    (c : Fin (B + 1) → Fin (B₁ + 1)) (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B)
    (hA : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) → A x y = 0)
    (u : Fin (B₁ + 1)) :
    blockMatrix (blockMatrix A (mergeLast B)) c (Fin.last B₁) u =
      if u = Fin.last B₁ then
        A (Fin.last B).castSucc (Fin.last B).castSucc + A (Fin.last (B + 1)) (Fin.last (B + 1))
      else 0 := by
  rw [blockMatrix, merge_filter_c_last c hc, sum_singleton]
  split_ifs with hu
  · subst hu
    rw [merge_filter_c_last c hc, sum_singleton, merge_blockMatrix_last_last A hA]
  · refine sum_eq_zero fun s hs => merge_blockMatrix_last_ne A hA s fun h => hu ?_
    rw [← (mem_filter.1 hs).2, (hc s).2 h]

/-- The entropy of level 1 changes by `-ln ((3, e_c))`: the level-1 block matrix is the same
before and after the merge, and the block `B₁` has `2` nodes before and `1` after, so the only
factor of `Ω_m` that changes is `((((2, 2)), e_c)) = ((3, e_c))` against `((((1, 2)), e_c)) = 1`. -/
theorem merge_entropyM {M B B₁ : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj]
    (b : Fin M → Fin (B + 2)) (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) (ec : ℕ)
    (hint₁ : blockMatrix (G.adjMatrix ℕ) b (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : blockMatrix (G.adjMatrix ℕ) b (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) →
      blockMatrix (G.adjMatrix ℕ) b x y = 0) :
    entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) (mergeLast B ∘ b)) c) (blockSizes c) -
      entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) (mergeLast B ∘ b)) c)
        (blockSizes (c ∘ mergeLast B)) = -Real.log (Nat.multichoose 3 ec) := by
  have hpos := merge_omegaM_pos (blockMatrix (G.adjMatrix ℕ) (mergeLast B ∘ b)) c
  rw [← blockMatrix_comp (G.adjMatrix ℕ) b (mergeLast B)] at hpos ⊢
  have hrow : ∀ u, u ≠ Fin.last B₁ → blockMatrix (blockMatrix (blockMatrix (G.adjMatrix ℕ) b)
      (mergeLast B)) c (Fin.last B₁) u = 0 := fun u hu => by
    simp only [merge_blockMatrix_c_last _ c hc hiso, hu, ↓reduceIte]
  have hdiag : blockMatrix (blockMatrix (blockMatrix (G.adjMatrix ℕ) b) (mergeLast B)) c
      (Fin.last B₁) (Fin.last B₁) / 2 = ec := by
    simp only [merge_blockMatrix_c_last _ c hc hiso, ↓reduceIte, hint₁, hint₂]; omega
  have hsz : ∀ i : Fin B₁, blockSizes (c ∘ mergeLast B) i.castSucc = blockSizes c i.castSucc :=
    fun i => merge_blockSizes_comp_ne c hc _ (Fin.castSucc_lt_last i).ne
  simp only [entropyM]
  rw [merge_omegaM_split _ _ hrow] at hpos
  rw [merge_omegaM_split _ _ hrow, merge_omegaM_split _ _ hrow]
  simp only [hsz, hdiag, merge_blockSizes_c_last c hc, merge_blockSizes_comp_last c hc]
    at hpos ⊢
  simp only [Nat.multichoose_one, Nat.multichoose_two, mul_one] at hpos ⊢
  have h3 : (0 : ℝ) < Nat.multichoose 3 ec := by exact_mod_cast merge_multichoose_pos (by omega)
  have hpos' : (0 : ℝ) < _ := Nat.cast_pos.2 hpos
  push_cast at hpos' ⊢
  rw [Real.log_mul hpos'.ne' h3.ne']
  ring

/-! ### The partition terms -/

/-- `∑_r ln n_r!` after the merge exceeds that before by `ln (2n_c)! - 2 ln n_c! =
ln C(2n_c, n_c)`. -/
theorem merge_sum_log_factorial {M B : ℕ} (b : Fin M → Fin (B + 2)) (nc : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc) :
    ∑ r, Real.log (blockSizes (mergeLast B ∘ b) r).factorial =
      ∑ r, Real.log (blockSizes b r).factorial + Real.log ((2 * nc).choose nc) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [merge_blockSizes_castSucc, merge_blockSizes_last, hsize₁, hsize₂,
    merge_log_choose_two_mul, ← two_mul]
  ring

/-- The partition term of the lowest level changes by
`ln ((B + 1, M)) - ln ((B + 2, M)) - ln C(2n_c, n_c) = ln(B + 1) - ln(M + B + 1) -
ln C(2n_c, n_c)`. -/
theorem merge_partitionDL_zero {M B : ℕ} (b : Fin M → Fin (B + 2)) (nc : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc) :
    partitionDL (mergeLast B ∘ b) - partitionDL b =
      Real.log (B + 1) - Real.log (M + B + 1) - Real.log ((2 * nc).choose nc) := by
  simp only [partitionDL]
  rw [merge_sum_log_factorial b nc hsize₁ hsize₂]
  have := merge_log_multichoose_sub B M
  linarith

/-- The partition term of level 1 changes by `ln ((B₁ + 1, B + 1)) - ln ((B₁ + 1, B + 2)) +
ln (B + 1)! - ln (B + 2)! + ln 2! - ln 1! = ln 2 - ln(B + B₁ + 2)`. -/
theorem merge_partitionDL_one {B B₁ : ℕ} (c : Fin (B + 1) → Fin (B₁ + 1))
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) :
    partitionDL c - partitionDL (c ∘ mergeLast B) = Real.log 2 - Real.log (B + B₁ + 2) := by
  have hsz : ∀ i : Fin B₁, blockSizes (c ∘ mergeLast B) i.castSucc = blockSizes c i.castSucc :=
    fun i => merge_blockSizes_comp_ne c hc _ (Fin.castSucc_lt_last i).ne
  simp only [partitionDL]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun t =>
    Real.log (blockSizes (c ∘ mergeLast B) t).factorial)]
  simp only [hsz, merge_blockSizes_c_last c hc, merge_blockSizes_comp_last c hc]
  have hm := merge_log_multichoose_succ (K := B₁ + 1) (by omega) (B + 1)
  have hf := merge_log_factorial_succ (B + 1)
  push_cast at hm hf
  simp only [show B + 1 + 1 = B + 2 by rfl] at hm hf
  rw [hm, hf]
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Real.log_one, Nat.cast_ofNat]
  ring_nf

/-! ### The change of the description length -/

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge`), the exact form: the change of the
nested description length, Eq. (5), when the two small blocks (the labels `B` and `B + 1` of the
lowest level, alone in the level-1 block `B₁`) are merged. -/
theorem descriptionLength_merge {M B B₁ B₂ : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj]
    (b : Fin M → Fin (B + 2)) (c : Fin (B + 1) → Fin (B₁ + 1)) (c₂ : Fin (B₁ + 1) → Fin B₂)
    (H : Hierarchy B₂) (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) (nc ec : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc)
    (hint₁ : blockMatrix (G.adjMatrix ℕ) b (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : blockMatrix (G.adjMatrix ℕ) b (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) →
      blockMatrix (G.adjMatrix ℕ) b x y = 0) :
    descriptionLength G (level (B + 1) (mergeLast B ∘ b) (level (B₁ + 1) c (level B₂ c₂ H))) -
        descriptionLength G (level (B + 2) b (level (B₁ + 1) (c ∘ mergeLast B)
          (level B₂ c₂ H))) =
      mergeDelta B B₁ M nc ec := by
  have hE : blockMatrix (blockMatrix (G.adjMatrix ℕ) b) (c ∘ mergeLast B) =
      blockMatrix (blockMatrix (G.adjMatrix ℕ) (mergeLast B ∘ b)) c := by
    rw [blockMatrix_comp, blockMatrix_comp]; rfl
  have h0 := merge_entropyT G b nc ec hsize₁ hsize₂ hint₁ hint₂ hiso
  have h1 := merge_entropyM G b c hc ec hint₁ hint₂ hiso
  have h2 := merge_partitionDL_zero b nc hsize₁ hsize₂
  have h3 := merge_partitionDL_one c hc
  simp only [descriptionLength, modelDL, upperEntropy, partitionTerms]
  rw [hE]
  simp only [mergeDelta]
  linarith

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-E`): "this expression is independent of
`E`, and, hence, the density of the remaining network cannot influence the merging decision":
two networks with the same block sizes, small blocks and numbers of blocks have the same
change, whatever their numbers of edges. -/
theorem descriptionLength_merge_eq {M B B₁ B₂ : ℕ} (G G' : SimpleGraph (Fin M))
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (b b' : Fin M → Fin (B + 2))
    (c c' : Fin (B + 1) → Fin (B₁ + 1)) (c₂ c₂' : Fin (B₁ + 1) → Fin B₂) (H H' : Hierarchy B₂)
    (hc : ∀ r, c r = Fin.last B₁ ↔ r = Fin.last B) (hc' : ∀ r, c' r = Fin.last B₁ ↔ r = Fin.last B)
    (nc ec : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc)
    (hint₁ : blockMatrix (G.adjMatrix ℕ) b (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂ : blockMatrix (G.adjMatrix ℕ) b (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) →
      blockMatrix (G.adjMatrix ℕ) b x y = 0)
    (hsize₁' : blockSizes b' (Fin.last B).castSucc = nc)
    (hsize₂' : blockSizes b' (Fin.last (B + 1)) = nc)
    (hint₁' : blockMatrix (G'.adjMatrix ℕ) b' (Fin.last B).castSucc (Fin.last B).castSucc = ec)
    (hint₂' : blockMatrix (G'.adjMatrix ℕ) b' (Fin.last (B + 1)) (Fin.last (B + 1)) = ec)
    (hiso' : ∀ x y, x ≠ y → (x = (Fin.last B).castSucc ∨ x = Fin.last (B + 1)) →
      blockMatrix (G'.adjMatrix ℕ) b' x y = 0) :
    descriptionLength G (level (B + 1) (mergeLast B ∘ b) (level (B₁ + 1) c (level B₂ c₂ H))) -
        descriptionLength G (level (B + 2) b (level (B₁ + 1) (c ∘ mergeLast B)
          (level B₂ c₂ H))) =
      descriptionLength G' (level (B + 1) (mergeLast B ∘ b') (level (B₁ + 1) c'
          (level B₂ c₂' H'))) -
        descriptionLength G' (level (B + 2) b' (level (B₁ + 1) (c' ∘ mergeLast B)
          (level B₂ c₂' H'))) := by
  rw [descriptionLength_merge G b c c₂ H hc nc ec hsize₁ hsize₂ hint₁ hint₂ hiso,
    descriptionLength_merge G' b' c' c₂' H' hc' nc ec hsize₁' hsize₂' hint₁' hint₂' hiso']

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-printed`): the printed expression
always exceeds the exact change, for the remaining network of `N` nodes and `M = N + 2 n_c`. -/
theorem mergeDelta_lt_printed (B B₁ N nc ec : ℕ) (hnc : 1 ≤ nc) :
    mergeDelta B B₁ (N + 2 * nc) nc ec < printedMergeDelta B B₁ N nc ec := by
  have hC : (2 : ℝ) ≤ ((2 * nc).choose nc : ℕ) := by
    have := Nat.two_le_centralBinom nc hnc
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hnc' : (1 : ℝ) ≤ nc := by exact_mod_cast hnc
  -- `ln 2 - ln C(2n_c, n_c) - ln n_c ≤ 0`
  have h1 : Real.log 2 ≤ Real.log ((2 * nc).choose nc) := Real.log_le_log (by norm_num) hC
  have h1' : 0 ≤ Real.log nc := Real.log_nonneg hnc'
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `ln(B + N - 1) < ln(N + 2n_c + B + 1)`, with `Real.log x = Real.log |x|`
  have h2 : Real.log ((B : ℝ) + N - 1) < Real.log ((N : ℝ) + 2 * nc + B + 1) := by
    rcases eq_or_ne ((B : ℝ) + N - 1) 0 with h | h
    · rw [h, Real.log_zero]; exact Real.log_pos (by linarith)
    · rw [← Real.log_abs]
      refine Real.log_lt_log (abs_pos.mpr h) ?_
      rw [abs_lt]; constructor <;> linarith
  have h4 : ((B₁ : ℝ) + B + 2) = B + B₁ + 2 := by ring
  simp only [mergeDelta, printedMergeDelta]
  push_cast
  rw [h4]
  linarith

/-- The exact change minus its leading expression:
`2 ln 2 + [ln(B + 1) - ln(B + B₁ + 2)] + [ln(M + B) - ln(M + B + 1)]`, since
`ln ((3, e_c)) = ln[(e_c + 2)(e_c + 1)] - ln 2`. -/
theorem merge_mergeDelta_sub_lead (B B₁ M nc ec : ℕ) :
    mergeDelta B B₁ M nc ec - (mergeEntropy nc ec - Real.log ((2 * nc).choose nc) -
        Real.log ((ec + 2) * (ec + 1)) - Real.log (M + B)) =
      2 * Real.log 2 + (Real.log (B + 1) - Real.log (B + B₁ + 2)) +
        (Real.log (M + B) - Real.log (M + B + 1)) := by
  have h3 : Real.log (Nat.multichoose 3 ec) = Real.log ((ec + 2) * (ec + 1)) - Real.log 2 := by
    have h : (2 : ℝ) * Nat.multichoose 3 ec = ((ec : ℝ) + 2) * (ec + 1) := by
      exact_mod_cast merge_two_mul_multichoose_three ec
    have h1 : (0 : ℝ) < Nat.multichoose 3 ec := by
      exact_mod_cast merge_multichoose_pos (by omega)
    rw [← h, Real.log_mul two_ne_zero h1.ne']
    ring
  simp only [mergeDelta]
  rw [h3]
  ring

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-approx`), "since `B₁ ≤ B`, and
assuming `B ≫ 1`, we obtain `ΔΣ ≃ ΔS_t + ln n_c - ln[(e_c + 2)(e_c + 1)] - ln(B + N)`", in its
corrected form: for `B₁ ≤ B` the exact change exceeds
`ΔS_t - ln C(2 n_c, n_c) - ln[(e_c + 2)(e_c + 1)] - ln(M + B)` by at least `0` and less than
`2 ln 2`. -/
theorem mergeDelta_approx (B B₁ M nc ec : ℕ) (hB : B₁ ≤ B) :
    0 ≤ mergeDelta B B₁ M nc ec - (mergeEntropy nc ec - Real.log ((2 * nc).choose nc) -
        Real.log ((ec + 2) * (ec + 1)) - Real.log (M + B)) ∧
      mergeDelta B B₁ M nc ec - (mergeEntropy nc ec - Real.log ((2 * nc).choose nc) -
        Real.log ((ec + 2) * (ec + 1)) - Real.log (M + B)) < 2 * Real.log 2 := by
  rw [merge_mergeDelta_sub_lead]
  have hB' : (B₁ : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB10 : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg B₁
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- the bracket of level 1 lies in `[-ln 2, 0)`
  have hb1 : Real.log ((B : ℝ) + 1) < Real.log ((B : ℝ) + B₁ + 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hb2 : Real.log ((B : ℝ) + B₁ + 2) ≤ Real.log 2 + Real.log ((B : ℝ) + 1) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  -- the bracket of the nodes lies in `[-ln 2, 0]`
  have hn : -Real.log 2 ≤ Real.log ((M : ℝ) + B) - Real.log ((M : ℝ) + B + 1) ∧
      Real.log ((M : ℝ) + B) - Real.log ((M : ℝ) + B + 1) ≤ 0 := by
    rcases eq_or_lt_of_le (add_nonneg hM0 hB0) with h | h
    · rw [← h, zero_add, Real.log_zero, Real.log_one]
      constructor
      · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      · simp
    · have h1 : (1 : ℝ) ≤ M + B := by
        have : (0 : ℕ) < M + B := by exact_mod_cast h
        exact_mod_cast this
      constructor
      · have : Real.log ((M : ℝ) + B + 1) ≤ Real.log 2 + Real.log ((M : ℝ) + B) := by
          rw [← Real.log_mul two_ne_zero (by positivity)]
          exact Real.log_le_log (by positivity) (by linarith)
        linarith
      · linarith [Real.log_le_log h (show (M : ℝ) + B ≤ M + B + 1 by linarith)]
  constructor <;> linarith [hn.1, hn.2]

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-threshold`), the merge decision: the two
blocks are merged (`ΔΣ < 0`) when the leading expression is below `-2 ln 2`. -/
theorem mergeDelta_neg_of (B B₁ M nc ec : ℕ) (hB : B₁ ≤ B)
    (h : mergeEntropy nc ec - Real.log ((2 * nc).choose nc) - Real.log ((ec + 2) * (ec + 1)) -
      Real.log (M + B) + 2 * Real.log 2 < 0) :
    mergeDelta B B₁ M nc ec < 0 := by
  have := (mergeDelta_approx B B₁ M nc ec hB).2
  linarith

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-threshold`): the blocks are kept apart
(`ΔΣ > 0`) when the leading expression is positive. -/
theorem mergeDelta_pos_of (B B₁ M nc ec : ℕ) (hB : B₁ ≤ B)
    (h : 0 < mergeEntropy nc ec - Real.log ((2 * nc).choose nc) - Real.log ((ec + 2) * (ec + 1)) -
      Real.log (M + B)) :
    0 < mergeDelta B B₁ M nc ec := by
  have := (mergeDelta_approx B B₁ M nc ec hB).1
  linarith

/-- The limit of `ΔS_t` when the blocks grow and their edges stay fixed (`e_c ≪ n_c^2`):
`e_c ln 4 - ln C(e_c, e_c / 2)`. -/
noncomputable def mergeEntropyLimit (ec : ℕ) : ℝ :=
  ec * Real.log 4 - Real.log (ec.choose (ec / 2))

/-- For `j` fixed, `C(m, j) j! / m^j → 1` as `m → ∞`, that is,
`ln C(m, j) - (j ln m - ln j!) → 0`: the ratio is `m^{(j)} / m^j`, between
`((m + 1 - j)/m)^j` and `1`. -/
theorem merge_tendsto_log_choose_sub (j : ℕ) :
    Tendsto (fun m : ℕ => Real.log (m.choose j) - (j * Real.log m - Real.log j.factorial))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun m : ℕ => (m.descFactorial j : ℝ) / (m : ℝ) ^ j) atTop (𝓝 1) := by
    have hlow : Tendsto (fun m : ℕ => (((m : ℝ) + 1 - j) / m) ^ j) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1 - j) / m) atTop (𝓝 1) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (1 - (j : ℝ))).const_add 1
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
      simpa using h1.pow j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop j, eventually_gt_atTop 0] with m hjm hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
      have h1 := Nat.pow_sub_le_descFactorial m j
      have h2 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) + 1 - j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h2]
      exact_mod_cast h1
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.descFactorial_le_pow m j
  have hl := hg.log one_ne_zero
  rw [Real.log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop j, eventually_gt_atTop 0] with m hjm hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos hjm
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hf.ne' hc.ne', Real.log_pow]
  ring

/-- `C(n, 2) → ∞`. -/
theorem merge_tendsto_choose_two : Tendsto (fun n : ℕ => n.choose 2) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at this
  omega

/-- `C(2n, 2) / C(n, 2) = 2(2n - 1)/(n - 1) → 4`. -/
theorem merge_tendsto_choose_two_ratio :
    Tendsto (fun n : ℕ => ((2 * n).choose 2 : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 4) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := ((tendsto_const_nhds (x := (4 : ℝ))).sub (h0.const_mul 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)
  rw [mul_zero, sub_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  show (4 - 2 * (1 / (n : ℝ))) / (1 - 1 / (n : ℝ)) = _
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  field_simp
  ring

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:dS-merge`), "the entropy difference for the
merge is simply `ΔS_t = e_c ln 2` (where we assume `e_c ≪ n_c^2`)": as `n_c → ∞` with `e_c` even
and fixed, `ΔS_t` tends to `e_c ln 4 - ln C(e_c, e_c / 2)`. -/
theorem mergeEntropy_tendsto (ec : ℕ) (hec : Even ec) :
    Tendsto (fun nc => mergeEntropy nc ec) atTop (𝓝 (mergeEntropyLimit ec)) := by
  obtain ⟨k, rfl⟩ := hec
  have hk : (k + k) / 2 = k := by omega
  have ha : Tendsto (fun n : ℕ => (2 * n).choose 2) atTop atTop :=
    merge_tendsto_choose_two.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  -- `ln C(m, j) = j ln m - ln j! + o(1)` at `m = C(2n, 2)`, `j = 2k` and `m = C(n, 2)`, `j = k`
  have T1 := (merge_tendsto_log_choose_sub (k + k)).comp ha
  have T2 := (merge_tendsto_log_choose_sub k).comp merge_tendsto_choose_two
  have hr : Tendsto (fun n : ℕ => Real.log ((2 * n).choose 2) - Real.log (n.choose 2))
      atTop (𝓝 (Real.log 4)) := by
    refine (merge_tendsto_choose_two_ratio.log (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (0 : ℝ) < (2 * n).choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    exact Real.log_div h1.ne' h2.ne'
  have hlim := ((T1.sub (T2.const_mul 2)).add (hr.const_mul ((k + k : ℕ) : ℝ))).add_const
    (- Real.log (k + k).factorial + 2 * Real.log k.factorial)
  convert hlim using 1
  · ext n
    simp only [mergeEntropy, Function.comp, hk]
    push_cast
    ring
  · congr 1
    simp only [mergeEntropyLimit, hk]
    rw [show k + k = 2 * k by ring, merge_log_choose_two_mul]
    push_cast
    ring

/-- The limit is `e_c ln 2` up to `ln(e_c + 1)`. -/
theorem log_two_mul_le_mergeEntropyLimit (ec : ℕ) (hec : Even ec) :
    ec * Real.log 2 ≤ mergeEntropyLimit ec ∧
      mergeEntropyLimit ec ≤ ec * Real.log 2 + Real.log (ec + 1) := by
  obtain ⟨k, rfl⟩ := hec
  set ec := k + k
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hpos : (0 : ℝ) < ec.choose (ec / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self ec 2)
  -- `C(e_c, e_c / 2) ≤ 2^{e_c}`
  have hup : ec.choose (ec / 2) ≤ 2 ^ ec := Nat.choose_le_two_pow ec (ec / 2)
  -- the middle coefficient is the largest of the `e_c + 1` terms that sum to `2^{e_c}`
  have hlow : 2 ^ ec ≤ (ec + 1) * ec.choose (ec / 2) := by
    rw [← Nat.sum_range_choose]
    calc ∑ m ∈ range (ec + 1), ec.choose m ≤ ∑ m ∈ range (ec + 1), ec.choose (ec / 2) :=
          sum_le_sum fun m _ => Nat.choose_le_middle m ec
      _ = (ec + 1) * ec.choose (ec / 2) := by simp
  have hup' : Real.log (ec.choose (ec / 2)) ≤ ec * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos (by exact_mod_cast hup)
  have hlow' : ec * Real.log 2 ≤ Real.log (ec + 1) + Real.log (ec.choose (ec / 2)) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) hpos.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlow)
  simp only [mergeEntropyLimit, h4]
  constructor <;> linarith

/-- The change of the flat description length, Eq. (10), under the merge, for `M` nodes and `E`
edges in all: `ΔL_flat = L_{L=1}(E, M, B + 1, {n_r} ∪ {2 n_c}) - L_{L=1}(E, M, B + 2, {n_r} ∪
{n_c, n_c})`. -/
noncomputable def flatMergeDelta (B M E nc : ℕ) : ℝ :=
  Real.log (((B + 1).multichoose 2).multichoose E) -
    Real.log (((B + 2).multichoose 2).multichoose E) +
    Real.log ((B + 1).multichoose M) - Real.log ((B + 2).multichoose M) -
    Real.log ((2 * nc).choose nc)

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-flat`): `ΔL_flat` computed with
Eq. (10). -/
theorem flatModelDL_merge {M B : ℕ} (b : Fin M → Fin (B + 2)) (nc E : ℕ)
    (hsize₁ : blockSizes b (Fin.last B).castSucc = nc)
    (hsize₂ : blockSizes b (Fin.last (B + 1)) = nc) :
    flatModelDL (mergeLast B ∘ b) E - flatModelDL b E = flatMergeDelta B M E nc := by
  simp only [flatModelDL, flatMergeDelta]
  rw [merge_sum_log_factorial b nc hsize₁ hsize₂]
  ring

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-flat-dense`): "the denser or larger
the remaining network, the harder it becomes to detect the smaller blocks with the flat variant
of the model": `ΔL_flat` decreases strictly with the number of edges and with the number of
nodes. -/
theorem flatMergeDelta_strictAnti_edges (B M nc : ℕ) :
    StrictAnti (fun E => flatMergeDelta B M E nc) := by
  refine strictAnti_nat_of_succ_lt fun E => ?_
  -- `K₁ = ((B + 1, 2)) < K₂ = ((B + 2, 2))`, and each step in `E` adds `ln(K₁ + E) - ln(K₂ + E)`
  have hK1 : 1 ≤ (B + 1).multichoose 2 := merge_multichoose_pos (by omega)
  have hK : (B + 1).multichoose 2 < (B + 2).multichoose 2 := by
    have : (B + 2).multichoose 2 = (B + 1).multichoose 2 + (B + 2) := by
      simpa using Nat.multichoose_succ_succ (B + 1) 1
    omega
  have hlt : Real.log (((B + 1).multichoose 2 : ℕ) + E : ℝ) <
      Real.log (((B + 2).multichoose 2 : ℕ) + E : ℝ) := by
    have : (1 : ℝ) ≤ ((B + 1).multichoose 2 : ℕ) := by exact_mod_cast hK1
    exact Real.log_lt_log (by positivity) (by exact_mod_cast
      (by omega : (B + 1).multichoose 2 + E < (B + 2).multichoose 2 + E))
  simp only [flatMergeDelta]
  rw [merge_log_multichoose_succ hK1, merge_log_multichoose_succ (hK1.trans hK.le)]
  linarith

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-flat-dense`), the number of nodes. -/
theorem flatMergeDelta_strictAnti_nodes (B E nc : ℕ) :
    StrictAnti (fun M => flatMergeDelta B M E nc) := by
  intro a b hab
  -- `ln ((B + 1, M)) - ln ((B + 2, M)) = ln(B + 1) - ln(M + B + 1)`
  have ha := merge_log_multichoose_sub B a
  have hb := merge_log_multichoose_sub B b
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have : Real.log ((a : ℝ) + B + 1) < Real.log ((b : ℝ) + B + 1) :=
    Real.log_lt_log (by positivity) (by linarith)
  simp only [flatMergeDelta]
  linarith

end Peixoto2014Hierarchical

end
