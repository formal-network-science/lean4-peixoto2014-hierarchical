module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Peixoto 2014: the statements of record

Tiago P. Peixoto, *Hierarchical Block Structures and High-Resolution Model Selection in Large
Networks*, Phys. Rev. X 4, 011047 (2014), <https://doi.org/10.1103/PhysRevX.4.011047>.

The paper's main results, with `sorry` proofs, in the namespace
`Peixoto2014HierarchicalChallenge`. This module imports only Mathlib. The definitions are those of
the block between the markers, copied from the library.

Conventions. A network is a matrix of edge multiplicities on `Fin n` whose diagonal counts each
self-loop twice; the observed network is a simple graph `G` on `Fin N`, with matrix
`G.adjMatrix ℕ` and `E = #G.edgeFinset` edges. A partition into `B` blocks is a labelling
`Fin n → Fin B` (blocks may be empty). `blockMatrix A b` is the paper's `e_rs` (twice the edges when
`r = s`), `blockSizes b` its `n_r`. A `Hierarchy n` is a chain of labellings from `n` nodes up; it
is `Complete` when its top level is a single block (`B_L = 1`), and `Nonincreasing` when every
level has at most as many blocks as nodes (`B_l ≤ B_{l-1}`). `descriptionLength G H` is the
nested description length `Σ = S_t + L_t` of Eqs. (5)-(7), with the exact ensemble entropies
`S_t = ln Ω_t` and `S_m = ln Ω_m` (`entropyT`, `entropyM`), the partition description length
`ln ((B_l, B_{l-1})) + ln B_{l-1}! - ∑_r ln n^l_r!` (`partitionDL`) and `((n, m)) =
Nat.multichoose n m`. All logarithms are natural.

The theorems:

* `card_multigraphs`, `card_simpleGraphs`: `Ω_m` and `Ω_t` count the multigraphs and the simple
  graphs with the given block matrix (the counts the paper takes from Peixoto 2012).
* `descriptionLength_flat`: the flat hierarchy `{B, 1}` gives Eq. (10); and
  `iInf_descriptionLength_le_iInf_flat`: the nested model's minimum description length, over
  complete hierarchies with `B_l ≤ B_{l-1}`, is at most the flat model's, over `1 ≤ B ≤ N`.
* `integratedLikelihood_eq_exp`: Bayesian model selection with flat Dirichlet priors on the edge
  placement probabilities `q_rs` and on the block probabilities `p_r` (Eqs. (A5), (A6), (A10),
  (A11)) gives `P(G, {b_i} | B) = exp(-Σ_{L=1})`: BMS and MDL agree exactly.
* `descriptionLength_merge`: merging two isolated blocks of `n_c` nodes and `e_c / 2` edges each
  (Section II.B.1, Fig. 3(d)) changes `Σ` by `mergeDelta`, which does not involve the number of
  edges; `mergeDelta_lt_printed`: the expression printed in the paper exceeds it (the printed
  expression lacks the change `-ln C(2n_c, n_c)` of the lowest partition term and the `ln 2` of the
  next level, has `ln n_c` in their place, and has the node term `-ln(B + N - 1)` for
  `-ln(N + 2n_c + B + 1)`).
* `printedDL_minimizer_tendsto`: for the paper's Eq. (11) with `E = <k> N / 2`, `<k> > 2`, every
  minimizer satisfies `B* ln N / N → (<k>/2 - 1)(σ - 1)/σ^2` (Eq. (12), `B* ∝ N / ln N`).
* `modelDL_regularHierarchy`, `regularHierarchy_complete`, `regularModelDL_expansion`: the exact
  model description length of the regular hierarchy `B_l = σ^{L-l}` over isolated blocks is
  `N ln B + ((σ + 2)/2) B ln E + (1/2) B ln N + ((3 - σ^2)/(2(σ - 1))) B ln B` up to
  `O(B + (L + 1) ln(N + E + 1))` (Eq. (11) corrected); `printedDL_sub_regularModelDL_tendsto`:
  the model terms of Eq. (11) as printed exceed it by `σ B ln B + o(B ln B)`;
  `regular_minimizer_theta`: over the regular hierarchies of `N = n₀ σ^J` nodes and `E = e₀ σ^J`
  edges, `e₀ > n₀`, the number of blocks minimizing it minus `E ln B` is between two positive
  multiples of `N / ln N` (Eq. (12) for the exact description length).
* `Move.reachable_nonincreasing`: the resize, insert and delete moves of Section III connect any
  two complete hierarchies with `B_l ≤ B_{l-1}`, through such hierarchies. -/

-- BEGIN SHARED DEFINITIONS
@[expose] public section

namespace Peixoto2014Hierarchical

open Finset

/-- The block matrix `e_rs = ∑_{i : b i = r} ∑_{j : b j = s} A_ij` of a matrix of edge
multiplicities `A` under the labelling `b` (Section II). When `A i i` counts each self-loop
twice, `e_rr` is twice the number of edges inside block `r`, as in the paper. -/
def blockMatrix {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b : Fin n → Fin B) :
    Matrix (Fin B) (Fin B) ℕ :=
  fun r s => ∑ i ∈ univ.filter (fun i => b i = r), ∑ j ∈ univ.filter (fun j => b j = s), A i j

/-- The block sizes `n_r`: the number of nodes with label `r`. -/
def blockSizes {n B : ℕ} (b : Fin n → Fin B) (r : Fin B) : ℕ :=
  #(univ.filter fun i => b i = r)

/-- The number of simple graphs with `e_rs` edges between blocks `r ≠ s` and `e_rr / 2` edges
inside block `r`, for blocks of sizes `n_r`:
`∏_{r > s} C(n_r n_s, e_rs) ∏_r C(C(n_r, 2), e_rr / 2)` (Peixoto 2012, the count behind
Eq. (1)). -/
def omegaT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℕ :=
  (∏ r, ∏ s ∈ univ.filter (· < r), (n r * n s).choose (e r s)) *
    ∏ r, ((n r).choose 2).choose (e r r / 2)

/-- The ensemble entropy `S_t = ln Ω_t` of the traditional block model on simple graphs. -/
noncomputable def entropyT {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℝ :=
  Real.log (omegaT e n)

/-- The number of multigraphs (parallel edges and self-loops allowed) with the block counts:
`∏_{r > s} ((n_r n_s, e_rs)) ∏_r ((((n_r, 2)), e_rr / 2))`, Eq. (3), where `((n, m))` is
`Nat.multichoose n m`. -/
def omegaM {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℕ :=
  (∏ r, ∏ s ∈ univ.filter (· < r), (n r * n s).multichoose (e r s)) *
    ∏ r, ((n r).multichoose 2).multichoose (e r r / 2)

/-- The ensemble entropy `S_m = ln Ω_m` of the multigraph block model, Eq. (3). -/
noncomputable def entropyM {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) : ℝ :=
  Real.log (omegaM e n)

/-- The description length of a partition of `n` nodes into `B` blocks, Eq. (7):
`ln ((B, n)) + ln n! - ∑_r ln n_r!`. -/
noncomputable def partitionDL {n B : ℕ} (b : Fin n → Fin B) : ℝ :=
  Real.log (B.multichoose n) + Real.log n.factorial -
    ∑ r, Real.log (blockSizes b r).factorial

/-- A hierarchy above a level with `n` nodes: either nothing more (`nil`), or a partition `b` of
the `n` nodes into `B` blocks, which are the nodes of the next level, and a hierarchy above
them. A hierarchy `level B₀ b₀ (level B₁ b₁ (… (level B_L b_L (nil B_L))))` over the `N` nodes of
the network is the paper's `{b_l}`, `l = 0, …, L`. -/
inductive Hierarchy : ℕ → Type
  | nil (n : ℕ) : Hierarchy n
  | level {n : ℕ} (B : ℕ) (b : Fin n → Fin B) (above : Hierarchy B) : Hierarchy n

namespace Hierarchy

/-- The hierarchy has at least one level, and its top level has a single block, `B_L = 1`
(imposed in Section III). -/
def Complete : {n : ℕ} → Hierarchy n → Prop
  | _, nil _ => False
  | _, level B _ (nil _) => B = 1
  | _, level _ _ (level B' b' H) => (level B' b' H).Complete

/-- Every level has at most as many blocks as it has nodes, `B_l ≤ B_{l-1}` (Section II.A). -/
def Nonincreasing : {n : ℕ} → Hierarchy n → Prop
  | _, nil _ => True
  | n, level B _ H => B ≤ n ∧ H.Nonincreasing

/-- `∑_{l ≥ 1} S_m(e^l, n^l)` for the levels of a hierarchy above a level whose multigraph is
`A`: each level's entropy is that of the multigraph ensemble generating the level below. -/
noncomputable def upperEntropy : {n : ℕ} → Hierarchy n → Matrix (Fin n) (Fin n) ℕ → ℝ
  | _, nil _, _ => 0
  | _, level _ b H, A =>
      entropyM (blockMatrix A b) (blockSizes b) + upperEntropy H (blockMatrix A b)

/-- `∑_{l=0}^{L-1} L^l_t`: the partition description lengths of every level but the top. -/
noncomputable def partitionTerms : {n : ℕ} → Hierarchy n → ℝ
  | _, nil _ => 0
  | _, level _ _ (nil _) => 0
  | _, level _ b (level B' b' H) => partitionDL b + partitionTerms (level B' b' H)

end Hierarchy

open Hierarchy

/-- The model description length `L_t`, Eq. (6), of a hierarchy over the nodes of a network
with multiplicity matrix `A`: `∑_{l=1}^{L} [S_m(e^l, n^l) + L^{l-1}_t]`. -/
noncomputable def modelDL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Hierarchy n → ℝ
  | nil _ => 0
  | level B b H => upperEntropy H (blockMatrix A b) + partitionTerms (level B b H)

/-- The combined entropy of all levels, Eq. (4), for a simple graph `G`:
`S_n = S_t(e^0, n^0) + ∑_{l=1}^{L} S_m(e^l, n^l)`. -/
noncomputable def nestedEntropy {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Hierarchy N → ℝ
  | nil _ => 0
  | level _ b H =>
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        upperEntropy H (blockMatrix (G.adjMatrix ℕ) b)

/-- The description length of the nested model, Eq. (5), traditional variant:
`Σ = L_t + S_t`, with `S_t` the entropy of the lowest level. -/
noncomputable def descriptionLength {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Hierarchy N → ℝ
  | nil _ => 0
  | level B b H =>
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        modelDL (G.adjMatrix ℕ) (level B b H)

/-- The labelling of `n` nodes into a single block. -/
def oneBlock (n : ℕ) : Fin n → Fin 1 := fun _ => 0

/-- The flat hierarchy `{B_l} = {B, 1}` with partition `b` at the lowest level. -/
def flat {N B : ℕ} (b : Fin N → Fin B) : Hierarchy N :=
  level B b (level 1 (oneBlock B) (nil 1))

/-- The model description length of the nonhierarchical model, Eq. (10):
`ln ((((B, 2)), E)) + ln ((B, N)) + ln N! - ∑_r ln n_r!`. -/
noncomputable def flatModelDL {N B : ℕ} (b : Fin N → Fin B) (E : ℕ) : ℝ :=
  Real.log ((B.multichoose 2).multichoose E) + Real.log (B.multichoose N) +
    Real.log N.factorial - ∑ r, Real.log (blockSizes b r).factorial

/-! ### Bayesian model selection (Appendix A) -/

/-- The point of the standard simplex `{p : ι → ℝ | 0 ≤ p, ∑ p = 1}` whose coordinates other
than `i₀` are `x`. -/
def simplexPoint {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    ι → ℝ :=
  fun i => if h : i = i₀ then 1 - ∑ j, x j else x ⟨i, h⟩

/-- The integral of `f` over the standard simplex of `ι → ℝ`, with respect to Lebesgue measure on
the coordinates other than `i₀`. The flat Dirichlet law `Dirichlet(1, …, 1)` is
`(card ι - 1)!` times this measure. -/
noncomputable def simplexIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (f : (ι → ℝ) → ℝ) : ℝ :=
  ∫ x in {x : {i // i ≠ i₀} → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, f (simplexPoint i₀ x)

/-- The unordered pairs of blocks `r ≥ s`, indexing the parameters `q_rs` of Eq. (A9). -/
abbrev BlockPair (B : ℕ) := {p : Fin B × Fin B // p.2 ≤ p.1}

/-- The edge count `m_rs` of a pair of blocks `r ≥ s`: `e_rs` if `r ≠ s`, `e_rr / 2` if
`r = s` (Appendix A, after Eq. (A9)). -/
def pairCount {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (p : BlockPair B) : ℕ :=
  if p.1.1 = p.1.2 then e p.1.1 p.1.1 / 2 else e p.1.1 p.1.2

/-- The likelihood of Eq. (A9): `E! / Ω ⋅ ∏_{r ≥ s} q_rs^{m_rs} / ∏_{r ≥ s} m_rs!`, where
`Ω = omegaT e n`. -/
noncomputable def sparseLikelihood {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ)
    (E : ℕ) (q : BlockPair B → ℝ) : ℝ :=
  (E.factorial : ℝ) / omegaT e n *
    ((∏ p, q p ^ pairCount e p) / ∏ p, ((pairCount e p).factorial : ℝ))

/-- The likelihood of the partition, Eq. (A2): `∏_r p_r^{n_r}`. -/
noncomputable def partitionLikelihood {B : ℕ} (n : Fin B → ℕ) (p : Fin B → ℝ) : ℝ :=
  ∏ r, p r ^ n r

/-- The integrated likelihood `P(G, {b_i} | B)` of Eqs. (A3)-(A5) and (A10), with the flat
Dirichlet priors on `{q_rs}` and on `{p_r}`: `P(G | {b_i}, B) ⋅ P({b_i} | B)`, each factor the
integral of its likelihood against `Dirichlet(1, …, 1)`, for a partition into `B + 1` blocks
(labels `Fin (B + 1)`). The base points of the two simplices are the pair `(0, 0)` and the
block `0`. -/
noncomputable def integratedLikelihood {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) : ℝ :=
  ((Fintype.card (BlockPair (B + 1)) - 1).factorial *
      simplexIntegral (⟨(0, 0), le_rfl⟩ : BlockPair (B + 1))
        (sparseLikelihood (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) (#G.edgeFinset))) *
    (B.factorial * simplexIntegral (0 : Fin (B + 1)) (partitionLikelihood (blockSizes b)))


/-! ### Section II.B.1: merging two small blocks -/

/-- The labelling of `Fin (B + 2)` onto `Fin (B + 1)` that merges the two last labels. -/
def mergeLast (B : ℕ) : Fin (B + 2) → Fin (B + 1) :=
  fun i => if h : i.val < B + 1 then ⟨i.val, h⟩ else Fin.last B

/-- The entropy difference `ΔS_t` of the merge: one block of `2 n_c` nodes and `e_c` edges
against two blocks of `n_c` nodes and `e_c / 2` edges each. -/
noncomputable def mergeEntropy (nc ec : ℕ) : ℝ :=
  Real.log (((2 * nc).choose 2).choose ec) - 2 * Real.log ((nc.choose 2).choose (ec / 2))

/-- The exact change of the nested description length under the merge. -/
noncomputable def mergeDelta (B B₁ M nc ec : ℕ) : ℝ :=
  mergeEntropy nc ec - Real.log (Nat.multichoose 3 ec) + Real.log (B + 1) -
    Real.log (M + B + 1) - Real.log (B + B₁ + 2) + Real.log 2 - Real.log ((2 * nc).choose nc)

/-- The expression printed in the paper for the change, with `N` the nodes of the remaining
network: `ΔS_t + ln n_c - ln ((3, e_c)) + ln(B + 1) - ln(B + N - 1) - ln(B₁ + B + 2)`. -/
noncomputable def printedMergeDelta (B B₁ N nc ec : ℕ) : ℝ :=
  mergeEntropy nc ec + Real.log nc - Real.log (Nat.multichoose 3 ec) + Real.log (B + 1) -
    Real.log ((B : ℝ) + N - 1) - Real.log (B₁ + B + 2)

/-! ### Section II.B.1: Eq. (11) as printed, and the regular hierarchy -/

/-- The right side of **Eq. (11)** (`peixoto2014-hierarchical:eq:dl_opt`) with `B_true = B`, as a
function of a real `B > 0`, for branching ratio `σ`, `N` nodes and `E` edges:
`((σ, 2)) B/(σ - 1) ln E + (σ/2) B ln B + N ln B - E ln B`, with `((σ, 2)) = σ(σ + 1)/2`. -/
noncomputable def printedDL (σ N E B : ℝ) : ℝ :=
  σ * (σ + 1) / 2 * B / (σ - 1) * Real.log E + σ / 2 * B * Real.log B + N * Real.log B -
    E * Real.log B

/-- The regular hierarchy above `σ^L` nodes: each level groups `σ` consecutive nodes, until a
single block remains (`B_l = σ^{L-l}`). -/
def regularAbove (σ : ℕ) : (L : ℕ) → Hierarchy (σ ^ L)
  | 0 => nil (σ ^ 0)
  | L + 1 => level (σ ^ L) (fun i => ⟨i.val / σ, by
      rcases Nat.eq_zero_or_pos σ with h | h
      · subst h; simp at i; exact i.elim0
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact i.isLt)⟩)
      (regularAbove σ L)

/-- The lowest level of the regular hierarchy: `σ^L` blocks of `n` consecutive nodes. -/
def regularLowest (σ L n : ℕ) : Fin (σ ^ L * n) → Fin (σ ^ L) :=
  fun i => ⟨i.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩

/-- The regular hierarchy over `σ^L n` nodes: `σ^L` blocks of `n` consecutive nodes at the lowest
level, and the regular hierarchy above them. -/
def regularHierarchy (σ L n : ℕ) : Hierarchy (σ ^ L * n) :=
  level (σ ^ L) (regularLowest σ L n) (regularAbove σ L)

/-- The block matrix of the maximally modular network: `B` isolated blocks, each with `q` edges,
so `e_rr = 2q`. -/
def isolatedBlocks (B q : ℕ) : Matrix (Fin B) (Fin B) ℕ := fun r s => if r = s then 2 * q else 0

/-- The model description length `L_t` (Eq. (6)) of the regular hierarchy over `σ^L` isolated
blocks of `n` nodes and `q` edges each. -/
noncomputable def regularModelDL (σ L n q : ℕ) : ℝ :=
  upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) q) +
    partitionTerms (regularHierarchy σ L n)

/-- The leading terms of the exact model description length of the regular hierarchy, with
`B = σ^L`, `N = B n` and `E = B q`. -/
noncomputable def regularMain (σ L n q : ℕ) : ℝ :=
  let B : ℝ := σ ^ L
  let N : ℝ := σ ^ L * n
  let E : ℝ := σ ^ L * q
  N * Real.log B + (σ + 2) / 2 * B * Real.log E + 1 / 2 * B * Real.log N +
    (3 - σ ^ 2) / (2 * (σ - 1)) * B * Real.log B

/-- The description length to minimize over the regular hierarchies of `N = n₀ σ^J` nodes and
`E = e₀ σ^J` edges (average degree `<k> = 2 e₀ / n₀`), with `B = σ^L` blocks, `L ≤ J`, of
`n₀ σ^{J-L}` nodes and `e₀ σ^{J-L}` edges each: the model description length plus the entropy
`S_t ≃ -E ln B` of Section II.B.1 (additive constants dropped). -/
noncomputable def regularObjective (σ n₀ e₀ J L : ℕ) : ℝ :=
  regularModelDL σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) - (e₀ * σ ^ J : ℕ) * Real.log (σ ^ L)

/-! ### Section III: the moves of the algorithm -/

/-- The moves of Section III on hierarchies above a level of `n` nodes. `resize`, `insert` and
`delete` act on the lowest level of the hierarchy; `above` applies a move to the levels above. -/
inductive Move : {n : ℕ} → Hierarchy n → Hierarchy n → Prop
  /-- Resize: the partition `b` of the nodes into `B` blocks and the next partition `b₂` become
  `x` into `B'` blocks and `y`, with the composite partition into the blocks of the next level
  unchanged (no nodes of different upper blocks are merged). -/
  | resize {n B B' B₂ : ℕ} (b : Fin n → Fin B) (b₂ : Fin B → Fin B₂) (x : Fin n → Fin B')
      (y : Fin B' → Fin B₂) (H : Hierarchy B₂) (h : y ∘ x = b₂ ∘ b) :
      Move (level B b (level B₂ b₂ H)) (level B' x (level B₂ y H))
  /-- Insert: a new level `x` below the partition `b`, which becomes `y`, with `y ∘ x = b`. -/
  | insert {n B B' : ℕ} (b : Fin n → Fin B) (x : Fin n → Fin B') (y : Fin B' → Fin B)
      (H : Hierarchy B) (h : y ∘ x = b) :
      Move (level B b H) (level B' x (level B y H))
  /-- Delete: the level `b` is removed, and its nodes are grouped directly by the next level. -/
  | delete {n B B₂ : ℕ} (b : Fin n → Fin B) (b₂ : Fin B → Fin B₂) (H : Hierarchy B₂) :
      Move (level B b (level B₂ b₂ H)) (level B₂ (b₂ ∘ b) H)
  /-- A move at a higher level. -/
  | above {n B : ℕ} (b : Fin n → Fin B) {H H' : Hierarchy B} :
      Move H H' → Move (level B b H) (level B b H')

end Peixoto2014Hierarchical

end
-- END SHARED DEFINITIONS

@[expose] public section

namespace Peixoto2014HierarchicalChallenge

open Finset Filter Topology Peixoto2014Hierarchical Hierarchy

/-- **Eq. (3)** (`peixoto2014-hierarchical:eq:sm`): `Ω_m` counts the multigraphs (symmetric
multiplicity matrices with even diagonal) with block matrix `e`. -/
theorem card_multigraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ)
    (he : e.IsSymm) (hd : ∀ r, Even (e r r)) :
    Nat.card {A : Matrix (Fin m) (Fin m) ℕ // A.IsSymm ∧ (∀ i, Even (A i i)) ∧
      blockMatrix A b = e} = omegaM e (blockSizes b) := by
  sorry

open Classical in
/-- **Eq. (1)**, the exact count (`peixoto2014-hierarchical:c:omega-t`): `Ω_t` counts the simple
graphs with block matrix `e`. -/
theorem card_simpleGraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ)
    (he : e.IsSymm) (hd : ∀ r, Even (e r r)) :
    Nat.card {G : SimpleGraph (Fin m) // blockMatrix (G.adjMatrix ℕ) b = e} =
      omegaT e (blockSizes b) := by
  sorry

/-- **Eq. (10)** (`peixoto2014-hierarchical:eq:dl_flat`): the flat hierarchy `{B, 1}` recovers
the nonhierarchical description length. -/
theorem descriptionLength_flat {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    descriptionLength G (flat b) =
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) + flatModelDL b #G.edgeFinset := by
  sorry

/-- **Section II.B** (`peixoto2014-hierarchical:c:min-nested-le-flat`): `min Σ ≤ min Σ_{L=1}`. -/
theorem iInf_descriptionLength_le_iInf_flat {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    ⨅ H : {H : Hierarchy N // H.Complete ∧ H.Nonincreasing}, descriptionLength G H.1 ≤
      ⨅ p : {p : (B : ℕ) × (Fin N → Fin B) // 1 ≤ p.1 ∧ p.1 ≤ N},
        (entropyT (blockMatrix (G.adjMatrix ℕ) p.1.2) (blockSizes p.1.2) +
          flatModelDL p.1.2 #G.edgeFinset) := by
  sorry

/-- **Appendix A** (`peixoto2014-hierarchical:c:bms-equals-mdl`): `P(G, {b_i} | B) =
exp(-Σ_{L=1})`, that is `ln P(G, {b_i} | B) = -Σ_{L=1}` with `P(G, {b_i} | B) > 0`, for a
partition into `B + 1` blocks. -/
theorem integratedLikelihood_eq_exp {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    integratedLikelihood G b =
      Real.exp (-(entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        flatModelDL b #G.edgeFinset)) := by
  sorry

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge`): the exact change of `Σ` when the two
small isolated blocks `B` and `B + 1` (alone in the level-1 block `B₁`) are merged. -/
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
  sorry

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-printed`): the printed expression always
exceeds the exact change (`M = N + 2 n_c` nodes). -/
theorem mergeDelta_lt_printed (B B₁ N nc ec : ℕ) (hnc : 1 ≤ nc) :
    mergeDelta B B₁ (N + 2 * nc) nc ec < printedMergeDelta B B₁ N nc ec := by
  sorry

/-- **Eq. (12)** (`peixoto2014-hierarchical:eq:bstar`) for Eq. (11) as printed. -/
theorem printedDL_minimizer_tendsto (σ k : ℝ) (hσ : 2 ≤ σ) (hk : 2 < k) (Bstar : ℕ → ℝ)
    (hpos : ∀ N, 0 < Bstar N)
    (hmin : ∀ N : ℕ, 0 < N → IsMinOn (printedDL σ N (k * N / 2)) (Set.Ioi 0) (Bstar N)) :
    Tendsto (fun N : ℕ => Bstar N * Real.log N / N) atTop
      (𝓝 ((k / 2 - 1) * (σ - 1) / σ ^ 2)) := by
  sorry

/-- `regularModelDL` is the model description length `L_t` of the regular hierarchy over any
simple graph whose lowest level is made of isolated blocks of `q` edges. -/
theorem modelDL_regularHierarchy {σ L n q : ℕ} (G : SimpleGraph (Fin (σ ^ L * n)))
    [DecidableRel G.Adj]
    (hG : blockMatrix (G.adjMatrix ℕ) (regularLowest σ L n) = isolatedBlocks (σ ^ L) q) :
    modelDL (G.adjMatrix ℕ) (regularHierarchy σ L n) = regularModelDL σ L n q := by
  sorry

theorem regularHierarchy_complete (σ L n : ℕ) : (regularHierarchy σ L n).Complete := by
  sorry

/-- **Eq. (11)**, corrected (`peixoto2014-hierarchical:c:dl-opt-exact`): the expansion of the
exact model description length of the regular hierarchy. -/
theorem regularModelDL_expansion (σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ C : ℝ, ∀ L n q : ℕ, 1 ≤ n → 1 ≤ q →
      |regularModelDL σ L n q - regularMain σ L n q| ≤
        C * (σ ^ L + (L + 1) * Real.log (σ ^ L * n + σ ^ L * q + 1)) := by
  sorry

/-- **Eq. (11)** as printed (`peixoto2014-hierarchical:c:dl-opt-printed`): its model terms (its right
side plus `E ln B`) exceed the exact model description length of the regular hierarchy by
`σ B ln B + o(B ln B)`, as `B = σ^L → ∞` with `n` nodes and `q` edges per block fixed. -/
theorem printedDL_sub_regularModelDL_tendsto (σ n q : ℕ) (hσ : 2 ≤ σ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) :
    Tendsto (fun L : ℕ => (printedDL σ (σ ^ L * n) (σ ^ L * q) (σ ^ L) +
        σ ^ L * q * Real.log (σ ^ L) - regularModelDL σ L n q) /
        (σ ^ L * Real.log (σ ^ L))) atTop (𝓝 (σ : ℝ)) := by
  sorry

/-- **Eq. (12)** for the exact description length of the regular hierarchy
(`peixoto2014-hierarchical:c:bstar-exact`), for `N = n₀ σ^J` nodes and average degree
`2 e₀ / n₀ > 2`. -/
theorem regular_minimizer_theta (σ n₀ e₀ : ℕ) (hσ : 2 ≤ σ) (hn₀ : 0 < n₀) (hne : n₀ < e₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ J in atTop, ∀ L ≤ J,
      (∀ L' ≤ J, regularObjective σ n₀ e₀ J L ≤ regularObjective σ n₀ e₀ J L') →
        c₁ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) ≤ σ ^ L ∧
          (σ ^ L : ℝ) ≤ c₂ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) := by
  sorry

/-- **Section III** (`peixoto2014-hierarchical:c:moves-construct`): the moves connect any two
complete hierarchies with `B_l ≤ B_{l-1}`, through such hierarchies. -/
theorem Move.reachable_nonincreasing {n : ℕ} {H H' : Hierarchy n} (hH : H.Complete)
    (hH' : H'.Complete) (hn : H.Nonincreasing) (hn' : H'.Nonincreasing) :
    Relation.ReflTransGen (fun K K' => Move K K' ∧ K.Nonincreasing ∧ K'.Nonincreasing) H H' := by
  sorry

end Peixoto2014HierarchicalChallenge

end
