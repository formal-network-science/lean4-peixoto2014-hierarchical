module

public import Peixoto2014Hierarchical.Entropies
public import Peixoto2014Hierarchical.ModelSelection
public import Peixoto2014Hierarchical.Counts
public import NetworkScience.Count.Directed

/-! # Appendix C: directed and undirected networks

The entropies of the directed ensembles, from Peixoto 2012. For directed graphs `e_rs` is the
number of edges from block `r` to block `s` (and `e_rr` the number of edges inside `r`, not twice
it), and the counts are products over ordered pairs of blocks: `Ω^d_t = ∏_rs C(n_r n_s, e_rs)`
(`card_directedGraphs`) and, for multigraphs, Eq. (C9), `Ω^d_m = ∏_rs ((n_r n_s, e_rs))`
(`card_directedMultigraphs`). The closed form (C2), `∑_rs n_r n_s H_b(e_rs / (n_r n_s))`, exceeds
`ln Ω^d_t` by at most `∑_rs ln(n_r n_s + 1)` (`directedDenseEntropy_bounds`), and its sparse form
(C4) exceeds (C2) by at most `∑_rs e_rs^2 / (n_r n_s)` (`directedSparseEntropy_bounds`). Each is
a result of Peixoto 2012: the counts are formalized in the collection's library `NetworkScience`,
and the closed forms in the formalization of Peixoto 2012, which this repository requires. The
degree-corrected
description length of the directed case, Eq. (C10), adds the entropy of the joint
(in, out)-degree distribution of each block (`modelDLcDirected`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset NetworkScience

/-- The block matrix of a directed multigraph `A` (`A i j` edges from `i` to `j`):
`e_rs = ∑_{i ∈ r} ∑_{j ∈ s} A_ij`. It is `blockMatrix`; for a directed graph the diagonal counts
each internal edge once. -/
abbrev directedBlockMatrix {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b : Fin n → Fin B) :
    Matrix (Fin B) (Fin B) ℕ :=
  blockMatrix A b

/-- The number `∏_rs C(n_r n_s, e_rs)` of directed graphs with block counts `e`, Peixoto 2012:
at most one edge from each node to each node, a self-loop included (the `n_r^2` ordered pairs of a
block). -/
def omegaTDirected {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℕ :=
  ∏ r, ∏ s, (n r * n s).choose (e r s)

open Classical in
/-- The number of directed graphs on `Fin m` (at most one edge from each node to each node, a
self-loop included) with block matrix `e` under `b` is `Ω^d_t`, Peixoto 2012
(`peixoto2012:eq:omega_dir`, formalized as
`NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq`). -/
theorem card_directedGraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ) :
    Nat.card {G : Digraph (Fin m) //
        directedBlockMatrix (fun i j => if G.Adj i j then 1 else 0) b = e} =
      omegaTDirected e (blockSizes b) := by
  have h := Multigraph.Directed.card_digraph_blockEdges_eq b e
  rw [← blockSizes_eq_blockSize] at h
  rw [omegaTDirected, ← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun G => ?_)
  rw [← Matrix.ext_iff]
  rfl

/-- The number `∏_rs ((n_r n_s, e_rs))` of directed multigraphs with block counts `e`,
Eq. (C9). -/
def omegaMDirected {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℕ :=
  ∏ r, ∏ s, (n r * n s).multichoose (e r s)

/-- **Eq. (C9)** (`peixoto2014-hierarchical:eq:smd_a`), cited from Peixoto 2012
(`peixoto2012:eq:omega_multi_dir`, formalized as
`NetworkScience.Multigraph.Directed.card_blockEdges_eq`): the number of directed multigraphs
(matrices of multiplicities, self-loops allowed) on `Fin m` with block matrix `e` under `b` is
`Ω^d_m`. A directed multigraph of `NetworkScience` is its matrix of edge counts. -/
theorem card_directedMultigraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ) :
    Nat.card {A : Matrix (Fin m) (Fin m) ℕ // directedBlockMatrix A b = e} =
      omegaMDirected e (blockSizes b) := by
  have h := Multigraph.Directed.card_blockEdges_eq b e
  rw [← blockSizes_eq_blockSize] at h
  rw [omegaMDirected, ← h]
  exact Nat.card_congr
    { toFun := fun A => ⟨⟨A.1⟩, fun r s => congrFun₂ A.2 r s⟩
      invFun := fun G => ⟨G.1.adj, by ext r s; exact G.2 r s⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The closed form **(C2)** (`peixoto2014-hierarchical:eq:std_a`),
`∑_rs n_r n_s H_b(e_rs / (n_r n_s))`. -/
noncomputable def directedDenseEntropy {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) :
    ℝ :=
  ∑ r, ∑ s, ((n r * n s : ℕ) : ℝ) * Real.binEntropy ((e r s : ℝ) / (n r * n s : ℕ))

/-- **Eq. (C2)** (`peixoto2014-hierarchical:eq:std_a`), cited from Peixoto 2012
(`peixoto2012:eq:dss`, its theorems `Peixoto2012.equation9` and `Peixoto2012.equation8`): the
closed form lies between `ln Ω^d_t` and `ln Ω^d_t + ∑_rs ln(n_r n_s + 1)`. Peixoto 2012 states it
for the block sizes of a labelling; any sizes `n` are those of a labelling of `∑_r n_r` nodes. -/
theorem directedDenseEntropy_bounds {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ)
    (hle : ∀ r s, e r s ≤ n r * n s) :
    Real.log (omegaTDirected e n) ≤ directedDenseEntropy e n ∧
      directedDenseEntropy e n ≤
        Real.log (omegaTDirected e n) + ∑ r, ∑ s, Real.log ((n r * n s : ℕ) + 1) := by
  obtain ⟨b, hb⟩ := Finset.card_pos.1 <| by
    rw [ProbabilityTheory.card_countVec_eq (∑ r, n r) n, ite_eq_left rfl]
    exact Nat.multinomial_pos _ _
  have hbfun : Peixoto2012.blockSize b = n := by
    funext r
    rw [Peixoto2012.blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrFun (mem_filter.1 hb).2 r
  have h9 := Peixoto2012.equation9 b (e := e) (by rw [hbfun]; exact hle)
  have h8 := Peixoto2012.equation8 b e
  rw [hbfun] at h9 h8
  have hcount : Peixoto2012.digraphCount b e = omegaTDirected e n := by
    rw [h8, omegaTDirected]
  have hcomp : Peixoto2012.compactDirected n e = directedDenseEntropy e n := by
    simp only [Peixoto2012.compactDirected, directedDenseEntropy, Nat.cast_mul]
  have hlog : ∀ r s, Real.log (1 + (n r : ℝ) * n s) = Real.log ((n r * n s : ℕ) + 1) :=
    fun r s => by push_cast; ring_nf
  simp only [hcount, hcomp, hlog] at h9
  exact ⟨h9.2, by linarith [h9.1]⟩

/-- The sparse form **(C4)** (`peixoto2014-hierarchical:eq:std_s_a`),
`E - ∑_rs e_rs ln(e_rs / (n_r n_s))`, `E = ∑_rs e_rs`. -/
noncomputable def directedSparseEntropy {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ)
    (n : Fin B → ℕ) : ℝ :=
  ∑ r, ∑ s, (e r s : ℝ) - ∑ r, ∑ s, (e r s : ℝ) * Real.log ((e r s : ℝ) / (n r * n s))

/-- **Eq. (C4)** (`peixoto2014-hierarchical:eq:std_s_a`), cited from Peixoto 2012
(`peixoto2012:claim:dir_variants`, its theorem `Peixoto2012.equation7_directed`), "in the sparse
limit": the sparse form exceeds (C2) by at most `∑_rs e_rs^2 / (n_r n_s)`. -/
theorem directedSparseEntropy_bounds {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ)
    (hle : ∀ r s, e r s ≤ n r * n s) :
    0 ≤ directedSparseEntropy e n - directedDenseEntropy e n ∧
      directedSparseEntropy e n - directedDenseEntropy e n ≤
        ∑ r, ∑ s, (e r s : ℝ) ^ 2 / (n r * n s) := by
  have h := Peixoto2012.equation7_directed n (e := e) hle
  have hc : Peixoto2012.compactDirected n e = directedDenseEntropy e n := by
    simp only [Peixoto2012.compactDirected, directedDenseEntropy, Nat.cast_mul]
  have hs : Peixoto2012.sparseDirected n e = directedSparseEntropy e n := by
    simp only [Peixoto2012.sparseDirected, Peixoto2012.directedEdges, Peixoto2012.edgeLogSum,
      directedSparseEntropy]
  rw [hc, hs] at h
  constructor <;> linarith [h.1, h.2]

/-- The entropy of a law on pairs of degrees `(k⁻, k⁺)`. -/
noncomputable def entropyNat2 (p : ℕ × ℕ → ℝ) : ℝ := ∑' k, Real.negMulLog (p k)

/-- **Eq. (C10)** (`peixoto2014-hierarchical:eq:l_c_d`): the degree-corrected model description
length of the directed case, `L_c = L_t + ∑_r n_r H({p^r_{k⁻, k⁺}})`, for joint (in, out)-degree
laws `p r` of the blocks and a model description length `Lt`. -/
noncomputable def modelDLcDirected {B : ℕ} (Lt : ℝ) (n : Fin B → ℕ) (p : Fin B → ℕ × ℕ → ℝ) :
    ℝ :=
  Lt + ∑ r, n r * entropyNat2 (p r)

end Peixoto2014Hierarchical

end
