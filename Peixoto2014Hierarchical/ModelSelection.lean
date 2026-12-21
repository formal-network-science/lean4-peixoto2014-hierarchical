module

public import Peixoto2014Hierarchical.Model
public import Peixoto2014Hierarchical.External.Peixoto2013.DescriptionLength
public import Peixoto2014Hierarchical.Basic.InformationTheory.MethodOfTypes
public import Peixoto2014Hierarchical.Basic.Analysis.SpecialFunctions.LogFactorial
public import Peixoto2014Hierarchical.Basic.Probability.Distributions.PoissonEntropy
public import NetworkScience.ForMathlib.Probability.PoissonSplitting
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Section II.B: model selection

The partition description length, Eq. (7), counts the vectors of block sizes and the partitions
with given sizes (`card_sizeVectors`, `card_labellings_of_sizes`, `partitionDL_eq_log_card`). It
lies between `B_{l-1} H` and `B_{l-1} H + ln ((B_l, B_{l-1}))`, which is the precise content of
Eq. (8) (`partitionDL_bounds`). The degree-corrected model adds the degree term of Eq. (9); for
Poisson degrees the two models have the same description length (`sparse_dc_poisson`). The flat
hierarchy `{B, 1}` gives Eq. (10) (`descriptionLength_flat`), so the nested model never needs a
longer description (`iInf_descriptionLength_le_iInf_flat`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Hierarchy Filter Topology

/-! ### The partition description length, Eqs. (7) and (8) -/

/-- **Section II.B** (`peixoto2014-hierarchical:c:sizes-count`): "the total number of different
block sizes is `((B_l, B_{l-1}))`": the vectors of `B` block sizes summing to `M`. -/
theorem card_sizeVectors (B M : ℕ) :
    Nat.card {k : Fin B → ℕ // ∑ r, k r = M} = B.multichoose M := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin B) M), Sym.natCard_sym_eq_multichoose,
    Nat.card_fin]

/-- **Section II.B** (`peixoto2014-hierarchical:c:partition-count`): "the total number of
partitions with the same block sizes `{n_r}` is `B_{l-1}! / ∏_r n_r!`". -/
theorem card_labellings_of_sizes (M B : ℕ) (k : Fin B → ℕ) (hk : ∑ r, k r = M) :
    #(univ.filter fun b : Fin M → Fin B => blockSizes b = k) * ∏ r, (k r).factorial =
      M.factorial := by
  have h := ProbabilityTheory.card_countVec_eq M k
  rw [ite_eq_left hk] at h
  rw [← hk, ← Nat.multinomial_spec, mul_comm, hk]
  exact congrArg _ h

/-- **Eq. (7)** (`peixoto2014-hierarchical:eq:dli`): the partition description length is the
logarithm of the number of vectors of block sizes times the number of partitions with the sizes
of `b`. -/
theorem partitionDL_eq_log_card {M B : ℕ} (b : Fin M → Fin B) :
    partitionDL b = Real.log (Nat.card {k : Fin B → ℕ // ∑ r, k r = M}) +
      Real.log #(univ.filter fun b' : Fin M → Fin B => blockSizes b' = blockSizes b) := by
  have h := card_labellings_of_sizes M B (blockSizes b) (sum_blockSizes b)
  have hP : (0 : ℝ) < ∏ r, ((blockSizes b r).factorial : ℝ) :=
    prod_pos fun r _ => by exact_mod_cast (blockSizes b r).factorial_pos
  have hC : (0 : ℝ) < #(univ.filter fun b' : Fin M → Fin B => blockSizes b' = blockSizes b) := by
    have : 0 < #(univ.filter fun b' : Fin M → Fin B => blockSizes b' = blockSizes b) := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, zero_mul] at h
      exact M.factorial_ne_zero h.symm
    exact_mod_cast this
  have hR : (#(univ.filter fun b' : Fin M → Fin B => blockSizes b' = blockSizes b) : ℝ) *
      ∏ r, ((blockSizes b r).factorial : ℝ) = M.factorial := by exact_mod_cast h
  have hlog := congrArg Real.log hR
  rw [Real.log_mul hC.ne' hP.ne', Real.log_prod (fun r _ => by positivity)] at hlog
  rw [card_sizeVectors, partitionDL]
  linarith

/-- **Section II.B** (`peixoto2014-hierarchical:c:uniform-code`): Peixoto 2013 and Rosvall and
Bergstrom 2007 "considered all possible `B_l^{B_{l-1}}` partitions to be equally likely, and,
hence, the necessary amount of information was computed as `B_{l-1} ln B_l`". -/
theorem log_card_labellings (M B : ℕ) :
    Real.log (Fintype.card (Fin M → Fin B)) = M * Real.log B := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

/-- The entropy `H({n_r / M})` of the block sizes of a labelling of `M` nodes. -/
noncomputable def sizeEntropy {M B : ℕ} (b : Fin M → Fin B) : ℝ :=
  ∑ r, Real.negMulLog ((blockSizes b r : ℝ) / M)

/-- **Eq. (8)** (`peixoto2014-hierarchical:eq:dli-approx`), "for `B_{l-1} ≫ 1`,
`L^l_t ≃ B_{l-1} H({n^l_r / B_{l-1}})`", in the precise form of two bounds: the partition
description length exceeds `B_{l-1} H` by at most `ln ((B_l, B_{l-1}))`, which is at most
`B_l ln(B_{l-1} + 1)`. -/
theorem partitionDL_bounds {M B : ℕ} (b : Fin M → Fin B) :
    M * sizeEntropy b ≤ partitionDL b ∧
      partitionDL b ≤ M * sizeEntropy b + Real.log (B.multichoose M) := by
  have hsum := sum_blockSizes b
  have hspec := Nat.multinomial_spec (univ : Finset (Fin B)) (blockSizes b)
  rw [hsum] at hspec
  have hP : (0 : ℝ) < ∏ r, ((blockSizes b r).factorial : ℝ) :=
    prod_pos fun r _ => by exact_mod_cast (blockSizes b r).factorial_pos
  have hm : (0 : ℝ) < Nat.multinomial univ (blockSizes b) := by
    exact_mod_cast Nat.multinomial_pos _ _
  have hR : (∏ r, ((blockSizes b r).factorial : ℝ)) * Nat.multinomial univ (blockSizes b) =
      M.factorial := by exact_mod_cast hspec
  have hlog := congrArg Real.log hR
  rw [Real.log_mul hP.ne' hm.ne', Real.log_prod (fun r _ => by positivity)] at hlog
  have hup := Finset.log_multinomial_le_mul_entropy (univ : Finset (Fin B)) (blockSizes b)
  have hlo := Finset.mul_entropy_le_log_multinomial_add (univ : Finset (Fin B)) (blockSizes b)
  rw [hsum] at hup hlo
  rw [card_univ, Fintype.card_fin] at hlo
  have hS : sizeEntropy b = ∑ r, Real.negMulLog ((blockSizes b r : ℝ) / M) := rfl
  rw [partitionDL, hS]
  constructor <;> linarith

/-- A block of a labelling of `M` nodes has at most `M` nodes. -/
theorem modelSel_blockSizes_le {M B : ℕ} (b : Fin M → Fin B) (r : Fin B) :
    blockSizes b r ≤ M :=
  (card_filter_le _ _).trans (by simp)

/-- The entropy of the block sizes is nonnegative: each `n_r / M` lies in `[0, 1]`. -/
theorem modelSel_sizeEntropy_nonneg {M B : ℕ} (b : Fin M → Fin B) : 0 ≤ sizeEntropy b :=
  sum_nonneg fun r _ => Real.negMulLog_nonneg (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast modelSel_blockSizes_le b r) (Nat.cast_nonneg _))

/-- The partition description length is nonnegative, being at least `M H({n_r / M})`. -/
theorem modelSel_partitionDL_nonneg {M B : ℕ} (b : Fin M → Fin B) : 0 ≤ partitionDL b :=
  (mul_nonneg (Nat.cast_nonneg M) (modelSel_sizeEntropy_nonneg b)).trans
    (partitionDL_bounds b).1

/-- **Eq. (8)** (`peixoto2014-hierarchical:eq:dli-approx`), the size of the gap: the number of
vectors of block sizes contributes at most `B_l ln(B_{l-1} + 1)`, which is `o(B_{l-1})` when
`B_l ln B_{l-1} = o(B_{l-1})`. -/
theorem log_multichoose_le (B M : ℕ) : Real.log (B.multichoose M) ≤ B * Real.log (M + 1) := by
  refine (Real.log_multichoose_le B M).trans ?_
  have h1 : (((B - 1 : ℕ) : ℝ)) ≤ B := by exact_mod_cast Nat.sub_le B 1
  have h2 : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  exact mul_le_mul_of_nonneg_right h1 h2

/-- The entropy of uniform block sizes is `ln B`. -/
theorem sizeEntropy_of_uniform {M B : ℕ} (b : Fin M → Fin B) (hM : 0 < M)
    (hb : ∀ r, blockSizes b r * B = M) : sizeEntropy b = Real.log B := by
  have hB : 0 < B := Fin.pos (b ⟨0, hM⟩)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have h : ∀ r, ((blockSizes b r : ℝ) / M) = 1 / B := by
    intro r
    have := hb r
    have hn : 0 < blockSizes b r := by
      rcases Nat.eq_zero_or_pos (blockSizes b r) with h0 | h0
      · rw [h0, zero_mul] at this; omega
      · exact h0
    have hR : ((blockSizes b r : ℝ)) * B = M := by exact_mod_cast this
    rw [← hR]
    have : (blockSizes b r : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  simp only [sizeEntropy, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.negMulLog, one_div, Real.log_inv]
  field_simp

/-- **Section II.B** (`peixoto2014-hierarchical:c:uniform-recover`): "for uniform blocks
`n^l_r = B_{l-1} / B_l`, we recover asymptotically the value `L^l_t ≃ B_{l-1} ln B_l`": by Eq. (8)
and the entropy `ln B_l` of uniform sizes, the partition description length lies between
`B_{l-1} ln B_l` and `B_{l-1} ln B_l + ln ((B_l, B_{l-1}))`. -/
theorem partitionDL_of_uniform {M B : ℕ} (b : Fin M → Fin B) (hM : 0 < M)
    (hb : ∀ r, blockSizes b r * B = M) :
    M * Real.log B ≤ partitionDL b ∧
      partitionDL b ≤ M * Real.log B + Real.log (B.multichoose M) := by
  rw [← sizeEntropy_of_uniform b hM hb]
  exact partitionDL_bounds b

/-- The labelling of `M + B` nodes into `B + 1` blocks with `B` singletons and one block of size
`M`. -/
def skewed (M B : ℕ) : Fin (M + B) → Fin (B + 1) :=
  fun i => if h : i.val < B then ⟨i.val, by omega⟩ else Fin.last B

/-- Each of the first `B` blocks of `skewed M B` is a singleton. -/
theorem modelSel_blockSizes_skewed_castSucc (M B : ℕ) (j : Fin B) :
    blockSizes (skewed M B) j.castSucc = 1 := by
  unfold blockSizes
  rw [card_eq_one]
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  ext i
  rw [mem_filter, mem_singleton]
  simp only [mem_univ, true_and, skewed]
  constructor
  · intro h
    split_ifs at h with hi
    · simp only [Fin.ext_iff, Fin.val_castSucc] at h
      exact Fin.ext h
    · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at h
      omega
  · rintro rfl
    simp [Fin.ext_iff]

/-- The last block of `skewed M B` has the remaining `M` nodes. -/
theorem modelSel_blockSizes_skewed_last (M B : ℕ) :
    blockSizes (skewed M B) (Fin.last B) = M := by
  have h := sum_blockSizes (skewed M B)
  rw [Fin.sum_univ_castSucc] at h
  simp only [modelSel_blockSizes_skewed_castSucc, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  omega

/-- The partition description length of `skewed M B`:
`ln ((B + 1, M + B)) + ln (M + B)! - ln M!`. -/
theorem modelSel_partitionDL_skewed (M B : ℕ) :
    partitionDL (skewed M B) = Real.log ((B + 1).multichoose (M + B)) +
      Real.log (M + B).factorial - Real.log M.factorial := by
  rw [partitionDL, Fin.sum_univ_castSucc]
  simp [modelSel_blockSizes_skewed_castSucc, modelSel_blockSizes_skewed_last]

/-- The partition description length of `skewed M B` is `O(ln M)`: the vectors of sizes
contribute at most `B ln(M + B + 1)`, and `(M + B)! / M! ≤ (M + B)^B` at most `B ln(M + B)`. -/
theorem modelSel_partitionDL_skewed_le (M B : ℕ) (hB : 1 ≤ B) :
    partitionDL (skewed M B) ≤ 2 * B * Real.log ((M : ℝ) + B + 1) := by
  rw [modelSel_partitionDL_skewed]
  have h1 := Real.log_multichoose_le (B + 1) (M + B)
  simp only [Nat.add_sub_cancel] at h1
  push_cast at h1
  have hfac := Nat.factorial_mul_descFactorial (Nat.le_add_left B M)
  rw [Nat.add_sub_cancel] at hfac
  have hdesc := Nat.descFactorial_le_pow (M + B) B
  have hMB : (0 : ℝ) < (M : ℝ) + B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    positivity
  have hd0 : (0 : ℝ) < (M + B).descFactorial B := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have h2 : Real.log (M + B).factorial =
      Real.log M.factorial + Real.log ((M + B).descFactorial B) := by
    rw [← hfac, Nat.cast_mul, Real.log_mul (by positivity) hd0.ne']
  have h3 : Real.log ((M + B).descFactorial B) ≤ B * Real.log ((M : ℝ) + B) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hd0 (by exact_mod_cast hdesc)
  have h4 : Real.log ((M : ℝ) + B) ≤ Real.log ((M : ℝ) + B + 1) :=
    Real.log_le_log hMB (by linarith)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left h4 hB0]

/-- **Section II.B** (`peixoto2014-hierarchical:c:much-smaller`): "the value of Eq. (7) can be
much smaller for nonuniform partitions": for `B + 1 ≥ 2` blocks of which `B` are singletons, the
partition description length is a vanishing fraction of the uniform code length
`(M + B) ln (B + 1)` as `M → ∞`. -/
theorem partitionDL_skewed_div_tendsto (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun M : ℕ => partitionDL (skewed M B) / ((M + B : ℕ) * Real.log (B + 1)))
      atTop (𝓝 0) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 < Real.log (B + 1) := Real.log_pos (by linarith)
  have hg : Tendsto (fun M : ℕ => Real.log ((M : ℝ) + B + 1) / ((M : ℝ) + B)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hx : Tendsto (fun M : ℕ => (M : ℝ) + B + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine (h.comp hx).congr fun M => ?_
    simp only [Function.comp, pow_one, one_mul]
    ring_nf
  have hC := hg.const_mul (2 * B / Real.log (B + 1))
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun M => ?_)
    (fun M => ?_)
  · exact div_nonneg (modelSel_partitionDL_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL.le)
  · have hMB : (0 : ℝ) < (M : ℝ) + B := by positivity
    simp only
    rw [div_le_iff₀ (mul_pos (by push_cast; exact hMB) hL)]
    refine (modelSel_partitionDL_skewed_le M B hB).trans_eq ?_
    push_cast
    field_simp

/-! ### The degree-corrected model, Eq. (9) -/

/-- The entropy `H({p_k}) = -∑_k p_k ln p_k` of a law on the degrees `k ∈ ℕ`. -/
noncomputable def entropyNat (p : ℕ → ℝ) : ℝ := ∑' k, Real.negMulLog (p k)

/-- The degree term `∑_r n_r H({p^r_k})` of Eq. (9), for degree laws `p r` in the blocks. -/
noncomputable def degreeDL {B : ℕ} (n : Fin B → ℕ) (p : Fin B → ℕ → ℝ) : ℝ :=
  ∑ r, n r * entropyNat (p r)

/-- The degree distribution of block `r`: the fraction `p^r_k` of its nodes that have degree
`k`. -/
noncomputable def empiricalDegreeLaw {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (r : Fin B) (k : ℕ) : ℝ :=
  (#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) / blockSizes b r

/-- The degree-corrected model description length, **Eq. (9)**
(`peixoto2014-hierarchical:eq:l_c`): `L_c = L_t + ∑_r n_r H({p^r_k})`, for a hierarchy over a
simple graph `G` whose lowest level is `b`, with `p^r_k` the degree distribution of block `r`. -/
noncomputable def modelDLc {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (H : Hierarchy B) : ℝ :=
  modelDL (G.adjMatrix ℕ) (level B b H) + degreeDL (blockSizes b) (empiricalDegreeLaw G b)

/-- The Poisson law `p_k = e^{-λ} λ^k / k!`. -/
noncomputable def poissonLaw (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / k.factorial

/-- The number of half-edges `e_r = ∑_s e_rs` incident on block `r`. -/
def halfEdges {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (r : Fin B) : ℝ := ∑ s, e r s

/-- **Section II.B** (`peixoto2014-hierarchical:c:poisson`): "if `p^r_k` is a Poisson with
average `e_r / n_r`, Eq. (9) becomes `L_c = L_t + 2E - ∑_r e_r ln(e_r / n_r) + ∑_k N_k ln k!`",
with `2E = ∑_r e_r` and `N_k = ∑_r n_r p^r_k`. -/
theorem degreeDL_poisson {B : ℕ} (n : Fin B → ℕ) (e : Fin B → ℝ) (he : ∀ r, 0 ≤ e r)
    (hn : ∀ r, n r = 0 → e r = 0) :
    degreeDL n (fun r => poissonLaw (e r / n r)) =
      ∑ r, e r - ∑ r, e r * Real.log (e r / n r) +
        ∑' k, (∑ r, n r * poissonLaw (e r / n r) k) * Real.log k.factorial := by
  have hlam : ∀ r, 0 ≤ e r / n r := fun r => div_nonneg (he r) (Nat.cast_nonneg _)
  have hne : ∀ r, (n r : ℝ) * (e r / n r) = e r := by
    intro r
    rcases Nat.eq_zero_or_pos (n r) with h | h
    · rw [hn r h, h]; simp
    · have : (n r : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  have hent : ∀ r, entropyNat (poissonLaw (e r / n r)) = e r / n r - e r / n r *
      Real.log (e r / n r) + ∑' k, poissonLaw (e r / n r) k * Real.log k.factorial :=
    fun r => (Real.hasSum_negMulLog_poisson _ (hlam r)).tsum_eq
  have hswap : ∑' k, (∑ r, n r * poissonLaw (e r / n r) k) * Real.log k.factorial =
      ∑ r, n r * ∑' k, poissonLaw (e r / n r) k * Real.log k.factorial := by
    simp_rw [Finset.sum_mul]
    rw [Summable.tsum_finsetSum]
    · refine sum_congr rfl fun r _ => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    · intro r _
      exact ((Real.summable_poisson_mul_log_factorial _ (hlam r)).mul_left (n r : ℝ)).congr
        (fun k => by rw [poissonLaw]; ring)
  rw [hswap, degreeDL]
  simp_rw [hent]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_add, mul_sub, ← mul_assoc, hne]

/-- The sparse form of the entropy of the traditional model, **Eq. (C3)**:
`E - (1/2) ∑_rs e_rs ln(e_rs / (n_r n_s))`, with `E = ∑_rs e_rs / 2`. The edge counts are real, so
that the idealized block matrices of Section II.B.1 are covered. -/
noncomputable def sparseEntropyT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (n : Fin B → ℝ) : ℝ :=
  (∑ r, ∑ s, e r s) / 2 - (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (n r * n s))

/-- The sparse entropy of the degree-corrected model with hard degree constraints, **Eq. (2)**:
`-E - ∑_k N_k ln k! - (1/2) ∑_rs e_rs ln(e_rs / (e_r e_s))`, for degree counts `N_k`. -/
noncomputable def sparseEntropyC {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (Nk : ℕ → ℝ) : ℝ :=
  -((∑ r, ∑ s, e r s) / 2) - ∑' k, Nk k * Real.log k.factorial -
    (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (halfEdges e r * halfEdges e s))

/-- The algebra shared by the comparisons of Section II.B: for a symmetric nonnegative block
matrix whose nonzero entries are between nonempty blocks,
`-E - (1/2) ∑_rs e_rs ln(e_rs / (e_r e_s)) + 2E - ∑_r e_r ln(e_r / n_r)` is the sparse
entropy `S_t` of Eq. (C3). Term by term, `ln(e_rs / (n_r n_s))` exceeds
`ln(e_rs / (e_r e_s))` by `ln(e_r / n_r) + ln(e_s / n_s)` where `e_rs > 0`, and by symmetry
`(1/2) ∑_rs e_rs (ln(e_r / n_r) + ln(e_s / n_s)) = ∑_r e_r ln(e_r / n_r)`. -/
theorem modelSel_sparse_identity {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (he : e.IsSymm)
    (he0 : ∀ r s, 0 ≤ e r s) (n : Fin B → ℕ) (hn : ∀ r s, 0 < e r s → 0 < n r) :
    -((∑ r, ∑ s, e r s) / 2) -
        (1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (halfEdges e r * halfEdges e s)) +
        (∑ r, halfEdges e r - ∑ r, halfEdges e r * Real.log (halfEdges e r / n r)) =
      sparseEntropyT e (fun r => n r) := by
  have hsym : ∀ r s, e s r = e r s := fun r s => he.apply r s
  set f : Fin B → ℝ := fun r => Real.log (halfEdges e r / n r) with hf
  have key : ∀ r s, e r s * Real.log (e r s / (n r * n s)) =
      e r s * Real.log (e r s / (halfEdges e r * halfEdges e s)) + e r s * (f r + f s) := by
    intro r s
    rcases (he0 r s).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have her : 0 < halfEdges e r :=
      lt_of_lt_of_le hpos (single_le_sum (fun t _ => he0 r t) (mem_univ s))
    have hes : 0 < halfEdges e s :=
      lt_of_lt_of_le ((hsym r s).symm ▸ hpos) (single_le_sum (fun t _ => he0 s t) (mem_univ r))
    have hnr : (0 : ℝ) < n r := by exact_mod_cast hn r s hpos
    have hns : (0 : ℝ) < n s := by exact_mod_cast hn s r (by rw [hsym]; exact hpos)
    simp only [hf]
    rw [Real.log_div hpos.ne' (mul_pos hnr hns).ne', Real.log_mul hnr.ne' hns.ne',
      Real.log_div hpos.ne' (mul_pos her hes).ne', Real.log_mul her.ne' hes.ne',
      Real.log_div her.ne' hnr.ne', Real.log_div hes.ne' hns.ne']
    ring
  have hcross : ∑ r, ∑ s, e r s * (f r + f s) = 2 * ∑ r, halfEdges e r * f r := by
    simp_rw [mul_add, sum_add_distrib]
    have h1 : ∑ r, ∑ s, e r s * f r = ∑ r, halfEdges e r * f r := by
      refine sum_congr rfl fun r _ => ?_
      rw [halfEdges, sum_mul]
    have h2 : ∑ r, ∑ s, e r s * f s = ∑ r, halfEdges e r * f r := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [halfEdges, sum_mul]
      exact sum_congr rfl fun r _ => by rw [hsym]
    rw [h1, h2]; ring
  have hsum : ∑ r, ∑ s, e r s * Real.log (e r s / (n r * n s)) =
      ∑ r, ∑ s, e r s * Real.log (e r s / (halfEdges e r * halfEdges e s)) +
        2 * ∑ r, halfEdges e r * f r := by
    simp_rw [key, sum_add_distrib]
    rw [hcross]
  have hhalf : ∑ r, halfEdges e r = ∑ r, ∑ s, e r s := rfl
  simp only [sparseEntropyT]
  rw [hsum, hhalf]
  ring

/-- **Section II.B** (`peixoto2014-hierarchical:c:poisson-equal`): with Poisson degrees, "`S_c +
L_c = S_t + L_t`, i.e., the total description length is identical for both the traditional and
the degree-corrected models". The entropies are the sparse closed forms (2) and (C3), and
`N_k = ∑_r n_r p^r_k`. -/
theorem sparse_dc_poisson {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (he : e.IsSymm)
    (he0 : ∀ r s, 0 ≤ e r s) (n : Fin B → ℕ) (hn : ∀ r s, 0 < e r s → 0 < n r) (Lt : ℝ) :
    sparseEntropyC e (fun k => ∑ r, n r * poissonLaw (halfEdges e r / n r) k) +
        (Lt + degreeDL n (fun r => poissonLaw (halfEdges e r / n r))) =
      sparseEntropyT e (fun r => n r) + Lt := by
  have hhe : ∀ r, 0 ≤ halfEdges e r := fun r => sum_nonneg fun s _ => he0 r s
  have hhn : ∀ r, n r = 0 → halfEdges e r = 0 := fun r h => sum_eq_zero fun s _ => by
    by_contra hne
    have := hn r s (lt_of_le_of_ne (he0 r s) (Ne.symm hne))
    omega
  rw [degreeDL_poisson n (halfEdges e) hhe hhn, ← modelSel_sparse_identity e he he0 n hn]
  simp only [sparseEntropyC]
  ring

/-- A law with mean `0` on `0, …, K - 1` charges only `0`. -/
private theorem modelSel_eq_zero_of_mean {K : ℕ} {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hmean : ∑ k ∈ range K, (k : ℝ) * p k = 0) {k : ℕ} (hk : k ∈ range K) (hpk : p k ≠ 0) :
    k = 0 := by
  have := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg j) (hp0 j))).mp
    hmean k hk
  rcases mul_eq_zero.mp this with h1 | h1
  · exact_mod_cast h1
  · exact absurd h1 hpk

/-- `-p ln p = p (λ - k ln λ + ln k!) - p ln(p / q_k)` for the Poisson weight
`q_k = e^{-λ} λ^k / k!`, when `λ > 0`, `k = 0` or `p = 0`. -/
private theorem modelSel_negMulLog_eq (lam p : ℝ) (k : ℕ) (hlam : 0 ≤ lam)
    (h0 : lam = 0 → p ≠ 0 → k = 0) :
    Real.negMulLog p = p * lam - k * p * Real.log lam + p * Real.log k.factorial -
      p * Real.log (p / poissonLaw lam k) := by
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  rcases hlam.eq_or_lt with hl | hl
  · obtain rfl := h0 hl.symm hp
    subst hl
    simp [poissonLaw, Real.negMulLog]
  · have hq : 0 < poissonLaw lam k := by unfold poissonLaw; positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Real.log_div hp hq.ne', poissonLaw, Real.log_div (by positivity) hf,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
      Real.negMulLog]
    ring

/-- The degree term of one block: for a law `p` on `0, …, K - 1` with mean `e_r / n_r`,
`n_r H(p) = e_r - e_r ln(e_r / n_r) + n_r ∑_k p_k ln k! - n_r KL(p ‖ Poisson(e_r / n_r))`. -/
private theorem modelSel_block {K : ℕ} (nr : ℕ) (er : ℝ) (p : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hsupp : ∀ k, K ≤ k → p k = 0) (her : 0 ≤ er) (hnr : nr = 0 → er = 0)
    (hsum : 0 < nr → ∑ k ∈ range K, p k = 1)
    (hmean : 0 < nr → ∑ k ∈ range K, (k : ℝ) * p k = er / nr) :
    nr * entropyNat p = er - er * Real.log (er / nr) +
      nr * ∑ k ∈ range K, p k * Real.log k.factorial -
      nr * ∑ k ∈ range K, p k * Real.log (p k / poissonLaw (er / nr) k) := by
  rcases Nat.eq_zero_or_pos nr with h | h
  · rw [hnr h, h]; simp
  have hnR : (0 : ℝ) < nr := by exact_mod_cast h
  have hlam : 0 ≤ er / nr := div_nonneg her hnR.le
  have hne : (nr : ℝ) * (er / nr) = er := by field_simp
  have hent : entropyNat p = ∑ k ∈ range K, Real.negMulLog (p k) := by
    unfold entropyNat
    exact tsum_eq_sum (fun k hk => by rw [hsupp k (by simpa using hk)]; simp)
  have hterm : ∀ k ∈ range K, Real.negMulLog (p k) = p k * (er / nr) -
      k * p k * Real.log (er / nr) + p k * Real.log k.factorial -
      p k * Real.log (p k / poissonLaw (er / nr) k) := by
    intro k hk
    refine modelSel_negMulLog_eq _ (p k) k hlam fun hl hpk => ?_
    have hm := hmean h
    rw [hl] at hm
    exact modelSel_eq_zero_of_mean hp0 hm hk hpk
  rw [hent, sum_congr rfl hterm]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul, ← sum_mul, hsum h, hmean h]
  linear_combination (1 - Real.log (er / nr)) * hne

/-- **Section II.B** (`peixoto2014-hierarchical:c:dc-shorter`): "if the distributions `{p^r_k}`
deviate from Poissons, the degree-corrected variant will provide, in general, a shorter
description length". For degree laws `p^r` supported on `0, …, K - 1` with the means `e_r / n_r`
of the traditional model (and `N_k = ∑_r n_r p^r_k`), the difference is
`-∑_r n_r KL(p^r ‖ Poisson(e_r / n_r))`. -/
theorem sparse_dc_eq_sub_kl {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (he : e.IsSymm)
    (he0 : ∀ r s, 0 ≤ e r s) (n : Fin B → ℕ) (hn : ∀ r s, 0 < e r s → 0 < n r) (K : ℕ)
    (p : Fin B → ℕ → ℝ) (hp0 : ∀ r k, 0 ≤ p r k) (hsupp : ∀ r k, K ≤ k → p r k = 0)
    (hsum : ∀ r, 0 < n r → ∑ k ∈ Finset.range K, p r k = 1)
    (hmean : ∀ r, 0 < n r → ∑ k ∈ Finset.range K, (k : ℝ) * p r k = halfEdges e r / n r)
    (Lt : ℝ) :
    sparseEntropyC e (fun k => ∑ r, n r * p r k) + (Lt + degreeDL n p) =
      sparseEntropyT e (fun r => n r) + Lt -
        ∑ r, n r * ∑ k ∈ Finset.range K,
          p r k * Real.log (p r k / poissonLaw (halfEdges e r / n r) k) := by
  have hhe : ∀ r, 0 ≤ halfEdges e r := fun r => sum_nonneg fun s _ => he0 r s
  have hhn : ∀ r, n r = 0 → halfEdges e r = 0 := fun r h => sum_eq_zero fun s _ => by
    by_contra hne
    have := hn r s (lt_of_le_of_ne (he0 r s) (Ne.symm hne))
    omega
  have hT : ∑' k, (∑ r, n r * p r k) * Real.log k.factorial =
      ∑ r, n r * ∑ k ∈ range K, p r k * Real.log k.factorial := by
    rw [tsum_eq_sum (s := range K) (fun k hk => by
      have : ∀ r, p r k = 0 := fun r => hsupp r k (by simpa using hk)
      simp [this])]
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun k _ => by ring
  have hD : degreeDL n p = ∑ r, halfEdges e r - ∑ r, halfEdges e r *
      Real.log (halfEdges e r / n r) + ∑ r, n r * ∑ k ∈ range K, p r k * Real.log k.factorial -
      ∑ r, n r * ∑ k ∈ range K,
        p r k * Real.log (p r k / poissonLaw (halfEdges e r / n r) k) := by
    unfold degreeDL
    rw [sum_congr rfl fun r _ => modelSel_block (n r) (halfEdges e r) (p r) (hp0 r) (hsupp r)
      (hhe r) (hhn r) (hsum r) (hmean r)]
    simp only [sum_add_distrib, sum_sub_distrib]
  rw [hD, ← modelSel_sparse_identity e he he0 n hn]
  simp only [sparseEntropyC]
  rw [hT]
  ring

/-- Gibbs' inequality against a sub-probability: if `p` is a law on `0, …, K - 1` and `q ≥ 0`
is positive wherever `p` is, then `∑_k p_k ln(p_k / q_k) ≥ 1 - ∑_{k < K} q_k`, termwise from
`ln x ≤ x - 1`. -/
private theorem modelSel_gibbs {K : ℕ} (p q : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k)
    (hpq : ∀ k ∈ range K, 0 < p k → 0 < q k) (hsum : ∑ k ∈ range K, p k = 1) :
    1 - ∑ k ∈ range K, q k ≤ ∑ k ∈ range K, p k * Real.log (p k / q k) := by
  rw [← hsum, ← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  rcases (hp0 k).eq_or_lt with h0 | hpos
  · rw [← h0]; simp [hq0 k]
  have hq := hpq k hk hpos
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hpos)
  have h1 : Real.log (p k / q k) = - Real.log (q k / p k) := by
    rw [Real.log_div hpos.ne' hq.ne', Real.log_div hq.ne' hpos.ne']; ring
  have h2 : p k * (q k / p k - 1) = q k - p k := by field_simp
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]

/-- **Section II.B** (`peixoto2014-hierarchical:c:dc-shorter`): a degree law of finite support is
never Poisson, so as soon as some block has nodes and edges, the degree-corrected description
length is strictly shorter. -/
theorem sparse_dc_lt {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) (he : e.IsSymm)
    (he0 : ∀ r s, 0 ≤ e r s) (n : Fin B → ℕ) (hn : ∀ r s, 0 < e r s → 0 < n r) (K : ℕ)
    (p : Fin B → ℕ → ℝ) (hp0 : ∀ r k, 0 ≤ p r k) (hsupp : ∀ r k, K ≤ k → p r k = 0)
    (hsum : ∀ r, 0 < n r → ∑ k ∈ Finset.range K, p r k = 1)
    (hmean : ∀ r, 0 < n r → ∑ k ∈ Finset.range K, (k : ℝ) * p r k = halfEdges e r / n r)
    (Lt : ℝ) (hpos : ∃ r, 0 < n r ∧ 0 < halfEdges e r) :
    sparseEntropyC e (fun k => ∑ r, n r * p r k) + (Lt + degreeDL n p) <
      sparseEntropyT e (fun r => n r) + Lt := by
  rw [sparse_dc_eq_sub_kl e he he0 n hn K p hp0 hsupp hsum hmean Lt]
  apply sub_lt_self
  have hlam : ∀ r, 0 ≤ halfEdges e r / n r := fun r =>
    div_nonneg (sum_nonneg fun s _ => he0 r s) (Nat.cast_nonneg _)
  have hq0 : ∀ r k, 0 ≤ poissonLaw (halfEdges e r / n r) k := fun r k => by
    have := hlam r
    unfold poissonLaw
    positivity
  have hP : ∀ r, HasSum (poissonLaw (halfEdges e r / n r)) 1 := fun r => Real.hasSum_poisson _
  have hQ : ∀ r, ∑ k ∈ range K, poissonLaw (halfEdges e r / n r) k ≤
      1 - poissonLaw (halfEdges e r / n r) K := fun r => by
    have := sum_le_hasSum (range (K + 1)) (fun _ _ => hq0 r _) (hP r)
    rw [sum_range_succ] at this
    linarith
  have hpq : ∀ r, 0 < n r → ∀ k ∈ range K, 0 < p r k →
      0 < poissonLaw (halfEdges e r / n r) k := by
    intro r hr k hk hpk
    rcases (hlam r).eq_or_lt with hl | hl
    · have hm := hmean r hr
      rw [← hl] at hm
      obtain rfl := modelSel_eq_zero_of_mean (hp0 r) hm hk hpk.ne'
      rw [← hl]
      simp [poissonLaw]
    · unfold poissonLaw; positivity
  have hKL : ∀ r, 0 < n r → 1 - ∑ k ∈ range K, poissonLaw (halfEdges e r / n r) k ≤
      ∑ k ∈ range K, p r k * Real.log (p r k / poissonLaw (halfEdges e r / n r) k) :=
    fun r hr => modelSel_gibbs (p r) _ (hp0 r) (hq0 r) (hpq r hr) (hsum r hr)
  obtain ⟨r0, hn0, he0'⟩ := hpos
  refine Finset.sum_pos' (fun r _ => ?_) ⟨r0, mem_univ _, ?_⟩
  · rcases Nat.eq_zero_or_pos (n r) with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hKL r h, hQ r, hq0 r K])
  · have hnR : (0 : ℝ) < n r0 := by exact_mod_cast hn0
    have hqK : 0 < poissonLaw (halfEdges e r0 / n r0) K := by
      have := div_pos he0' hnR
      unfold poissonLaw; positivity
    exact mul_pos hnR (by linarith [hKL r0 hn0, hQ r0])

/-- **Footnote to Section II.B** (`peixoto2014-hierarchical:c:lt-lt-lc`): "we still have that
`L_t < L_c`, since the degree-corrected version still needs to include the information on the
degree sequence": the Poisson degree term is positive as soon as some block has nodes and
half-edges. -/
theorem degreeDL_poisson_pos {B : ℕ} (n : Fin B → ℕ) (e : Fin B → ℝ) (he : ∀ r, 0 ≤ e r)
    (h : ∃ r, 0 < n r ∧ 0 < e r) :
    0 < degreeDL n (fun r => poissonLaw (e r / n r)) := by
  obtain ⟨r0, hn0, he0⟩ := h
  have hlam : ∀ r, 0 ≤ e r / n r := fun r => div_nonneg (he r) (Nat.cast_nonneg _)
  have hq : ∀ r k, 0 ≤ poissonLaw (e r / n r) k := fun r k => by
    have := hlam r
    unfold poissonLaw
    positivity
  have hq1 : ∀ r k, poissonLaw (e r / n r) k ≤ 1 := fun r k =>
    le_hasSum (Real.hasSum_poisson _) k (fun j _ => hq r j)
  have hnn : ∀ r, 0 ≤ (n r : ℝ) * entropyNat (poissonLaw (e r / n r)) := fun r =>
    mul_nonneg (Nat.cast_nonneg _)
      (tsum_nonneg fun k => Real.negMulLog_nonneg (hq r k) (hq1 r k))
  unfold degreeDL
  refine Finset.sum_pos' (fun r _ => hnn r) ⟨r0, mem_univ _, ?_⟩
  have hn0' : (0 : ℝ) < n r0 := by exact_mod_cast hn0
  exact mul_pos hn0' (Real.poisson_entropy_pos _ (div_pos he0 hn0'))

/-- **Footnote to Eq. (9)** (`peixoto2014-hierarchical:c:upper-bound-2013`): Peixoto 2013's
degree term `N H({p_k})`, with `p_k = ∑_r n_r p^r_k / N` the degree distribution of the whole
network, is an upper bound on `∑_r n_r H({p^r_k})`. -/
theorem degreeDL_le_peixoto2013 {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    degreeDL (blockSizes b) (empiricalDegreeLaw G b) ≤
      External.Peixoto2013.degreeDL N N (empiricalDegreeLaw G (oneBlock N) 0) := by
  have hc_zero : ∀ r k, N ≤ k → #(univ.filter fun i => b i = r ∧ G.degree i = k) = 0 := by
    intro r k hk
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨-, hi⟩
    have := G.degree_lt_card_verts i
    rw [Fintype.card_fin] at this
    omega
  have hc_le : ∀ r k, #(univ.filter fun i => b i = r ∧ G.degree i = k) ≤ blockSizes b r :=
    fun r k => card_le_card fun i hi => by
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
  have hc_sum : ∀ k, ∑ r, #(univ.filter fun i => b i = r ∧ G.degree i = k) =
      #(univ.filter fun i => G.degree i = k) := by
    intro k
    rw [card_eq_sum_card_fiberwise (f := b) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    rw [filter_filter]
    congr 1
    ext i
    simp [and_comm]
  have hent : ∀ r, entropyNat (empiricalDegreeLaw G b r) = ∑ k ∈ range N,
      Real.negMulLog ((#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) /
        blockSizes b r) := by
    intro r
    unfold entropyNat empiricalDegreeLaw
    exact tsum_eq_sum fun k hk => by
      rw [hc_zero r k (by simpa using hk)]
      simp
  have hone : ∀ k, empiricalDegreeLaw G (oneBlock N) 0 k =
      (#(univ.filter fun i => G.degree i = k) : ℝ) / N := by
    intro k
    simp [empiricalDegreeLaw, blockSizes, oneBlock]
  unfold degreeDL External.Peixoto2013.degreeDL
  simp_rw [hent, hone, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h] at hk
    · exact h
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∑ r, (blockSizes b r : ℝ) / N = 1 := by
    rw [← sum_div, div_eq_one_iff_eq hNR.ne']
    exact_mod_cast sum_blockSizes b
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := univ)
    (w := fun r => (blockSizes b r : ℝ) / N)
    (p := fun r => (#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) / blockSizes b r)
    (fun r _ => by positivity) hw (fun r _ => Set.mem_Ici.mpr (by positivity))
  have hmean : ∑ r, (blockSizes b r : ℝ) / N *
      ((#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) / blockSizes b r) =
      (#(univ.filter fun i => G.degree i = k) : ℝ) / N := by
    rw [← hc_sum k, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rcases Nat.eq_zero_or_pos (blockSizes b r) with h0 | h0
    · have := hc_le r k
      rw [h0] at this ⊢
      rw [Nat.le_zero.mp this]
      simp
    · have : (blockSizes b r : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  simp only [smul_eq_mul] at hJ
  rw [hmean] at hJ
  calc ∑ r, (blockSizes b r : ℝ) * Real.negMulLog
        ((#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) / blockSizes b r)
      = N * ∑ r, (blockSizes b r : ℝ) / N * Real.negMulLog
          ((#(univ.filter fun i => b i = r ∧ G.degree i = k) : ℝ) / blockSizes b r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        field_simp
    _ ≤ N * Real.negMulLog ((#(univ.filter fun i => G.degree i = k) : ℝ) / N) :=
        mul_le_mul_of_nonneg_left hJ hNR.le

/-- The block matrix of a graph, as a real matrix. -/
noncomputable def blockMatrixReal {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) : Matrix (Fin B) (Fin B) ℝ :=
  fun r s => (blockMatrix (G.adjMatrix ℕ) b r s : ℝ)

/-- The last term of Eq. (2), `-(1/2) ∑_rs e_rs ln(e_rs / (e_r e_s))`. -/
noncomputable def sparseEntropyCLast {B : ℕ} (e : Matrix (Fin B) (Fin B) ℝ) : ℝ :=
  -(1 / 2) * ∑ r, ∑ s, e r s * Real.log (e r s / (halfEdges e r * halfEdges e s))

/-- **Section II.B** (`peixoto2014-hierarchical:c:sc-constant`): "only the last term of Eq. (2)
is, in fact, useful when finding the best block partition, since the other terms remain
constant": for a fixed graph, two partitions differ only in the last term of Eq. (2). -/
theorem sparseEntropyC_sub {N B B' : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (b' : Fin N → Fin B') (Nk : ℕ → ℝ) :
    sparseEntropyC (blockMatrixReal G b) Nk - sparseEntropyC (blockMatrixReal G b') Nk =
      sparseEntropyCLast (blockMatrixReal G b) - sparseEntropyCLast (blockMatrixReal G b') := by
  have h : ∀ {C : ℕ} (c : Fin N → Fin C),
      ∑ r, ∑ s, blockMatrixReal G c r s = ((∑ i, ∑ j, G.adjMatrix ℕ i j : ℕ) : ℝ) := by
    intro C c
    rw [← sum_blockMatrix (G.adjMatrix ℕ) c]
    simp [blockMatrixReal]
  simp only [sparseEntropyC, sparseEntropyCLast, h]
  ring

/-! ### The flat model, Eq. (10) -/

/-- **Eq. (10)** (`peixoto2014-hierarchical:eq:dl_flat`): "if one has a flat `L = 1` hierarchy,
with `{B_l} = {B, 1}`, the description length of the nonhierarchical model is recovered", with
`Σ_{L=1} = L_{L=1} + S_t`. -/
theorem descriptionLength_flat {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    descriptionLength G (flat b) =
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) + flatModelDL b #G.edgeFinset := by
  have hn : blockSizes (oneBlock B) 0 = B := by
    simp [blockSizes, oneBlock]
  have he : blockMatrix (blockMatrix (G.adjMatrix ℕ) b) (oneBlock B) 0 0 = 2 * #G.edgeFinset := by
    have : ∀ i : Fin B, oneBlock B i = 0 := fun _ => rfl
    simp only [blockMatrix, this, filter_true]
    rw [← sum_adjMatrix G, ← sum_blockMatrix (G.adjMatrix ℕ) b]
    rfl
  have hM : omegaM (blockMatrix (blockMatrix (G.adjMatrix ℕ) b) (oneBlock B))
      (blockSizes (oneBlock B)) = (B.multichoose 2).multichoose #G.edgeFinset := by
    simp only [omegaM, Fin.prod_univ_one, he, hn]
    simp
  simp only [descriptionLength, flat, modelDL, upperEntropy, partitionTerms, entropyM, hM,
    flatModelDL, partitionDL]
  ring

theorem flat_complete {N B : ℕ} (b : Fin N → Fin B) : (flat b).Complete := by
  simp [flat, Complete]

/-- **Section II.B** (`peixoto2014-hierarchical:c:only-difference`): "the only difference in
comparison to [Peixoto 2013] is that here we are using the improved partition description length
of Eq. (7)". -/
theorem flatModelDL_sub_peixoto2013 {N B : ℕ} (b : Fin N → Fin B) (E : ℕ) :
    flatModelDL b E - External.Peixoto2013.modelDLt B N E = partitionDL b - N * Real.log B := by
  simp only [flatModelDL, External.Peixoto2013.modelDLt, partitionDL]
  ring

theorem flat_nonincreasing {N B : ℕ} (b : Fin N → Fin B) (h₁ : 1 ≤ B) (hN : B ≤ N) :
    (flat b).Nonincreasing := by
  simp [flat, Nonincreasing, hN, h₁]

/-- The partition terms of a hierarchy are nonnegative. -/
theorem modelSel_partitionTerms_nonneg : ∀ {n : ℕ} (H : Hierarchy n), 0 ≤ partitionTerms H
  | _, nil _ => by simp [partitionTerms]
  | _, level _ _ (nil _) => by simp [partitionTerms]
  | _, level _ b (level B' b' H) => by
      simp only [partitionTerms]
      exact add_nonneg (modelSel_partitionDL_nonneg b) (modelSel_partitionTerms_nonneg _)

/-- The description length of a hierarchy is nonnegative. -/
theorem modelSel_descriptionLength_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : Hierarchy N) : 0 ≤ descriptionLength G H := by
  cases H with
  | nil _ => simp [descriptionLength]
  | level B b H =>
    simp only [descriptionLength, modelDL]
    exact add_nonneg (entropyT_nonneg _ _)
      (add_nonneg (upperEntropy_nonneg _ _) (modelSel_partitionTerms_nonneg _))

/-- Over `0` nodes no hierarchy with `B_l ≤ B_{l-1}` reaches a top level with a single block:
every level has `0` blocks. -/
theorem modelSel_not_complete_zero : ∀ {n : ℕ} (H : Hierarchy n), n = 0 → H.Nonincreasing →
    ¬ H.Complete
  | _, nil _, _, _, h => h
  | _, level B b (nil _), hn, hni, hc => by
      simp only [Complete, Nonincreasing] at hc hni
      omega
  | _, level B b (level B' b' H), hn, hni, hc =>
      modelSel_not_complete_zero (level B' b' H) (by have := hni.1; omega) hni.2 hc

/-- **Section II.B** (`peixoto2014-hierarchical:c:min-nested-le-flat`): "the nested
generalization fully encapsulates the flat version, such that `min Σ ≤ min Σ_{L=1}`", over the
hierarchies of the paper (`B_L = 1`, `B_l ≤ B_{l-1}`) and the flat models with `1 ≤ B ≤ N`. -/
theorem iInf_descriptionLength_le_iInf_flat {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    ⨅ H : {H : Hierarchy N // H.Complete ∧ H.Nonincreasing}, descriptionLength G H.1 ≤
      ⨅ p : {p : (B : ℕ) × (Fin N → Fin B) // 1 ≤ p.1 ∧ p.1 ≤ N},
        (entropyT (blockMatrix (G.adjMatrix ℕ) p.1.2) (blockSizes p.1.2) +
          flatModelDL p.1.2 #G.edgeFinset) := by
  rcases isEmpty_or_nonempty {p : (B : ℕ) × (Fin N → Fin B) // 1 ≤ p.1 ∧ p.1 ≤ N} with hE | hE
  · have hN : N = 0 := by
      by_contra h
      exact hE.false ⟨⟨1, fun _ => 0⟩, le_refl 1, show 1 ≤ N by omega⟩
    have : IsEmpty {H : Hierarchy N // H.Complete ∧ H.Nonincreasing} :=
      ⟨fun H => modelSel_not_complete_zero H.1 hN H.2.2 H.2.1⟩
    rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
  · refine le_ciInf fun p => ?_
    have hbdd : BddBelow (Set.range fun H : {H : Hierarchy N // H.Complete ∧ H.Nonincreasing} =>
        descriptionLength G H.1) :=
      ⟨0, by rintro _ ⟨H, rfl⟩; exact modelSel_descriptionLength_nonneg G H.1⟩
    refine (ciInf_le hbdd ⟨flat p.1.2, flat_complete p.1.2,
      flat_nonincreasing p.1.2 p.2.1 p.2.2⟩).trans_eq ?_
    exact descriptionLength_flat G p.1.2

end Peixoto2014Hierarchical

end
