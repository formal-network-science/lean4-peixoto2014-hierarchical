module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Peixoto2014Hierarchical/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.

The objects are those of Peixoto, *Hierarchical block structures and high-resolution model
selection in large networks*, Phys. Rev. X 4, 011047 (2014), Section II:

* a network at a level of the hierarchy is a matrix `A` of edge multiplicities on `Fin n`, with
  `A i i` twice the number of self-loops at `i` (the observed simple graph at the bottom has
  `A = G.adjMatrix ℕ`);
* a partition of the `n` nodes of a level into `B` blocks is a labelling `b : Fin n → Fin B`;
  blocks may be empty;
* `blockMatrix A b` is the paper's `e_rs`, the number of edges between blocks `r` and `s`, twice
  that number when `r = s`, and `blockSizes b` is `n_r`;
* `omegaT` and `omegaM` are the numbers of simple graphs and of multigraphs with given `e_rs`
  and `n_r` (the counts behind Eqs. (1) and (3), from Peixoto 2012), and their logarithms are the
  ensemble entropies `S_t` and `S_m`;
* a hierarchy is a chain of labellings, from the nodes of the network up; its description length
  is Eqs. (4)-(7). -/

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
