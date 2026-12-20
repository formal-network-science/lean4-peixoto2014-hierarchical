module

public import Peixoto2014Hierarchical.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Section II.A: the nested model and its entropy

The block matrices of the levels of a hierarchy are aggregates of one another, so the totals that
the paper says "we must have" hold at every level (`sum_blockSizes`, `sum_blockMatrix`,
`levelTotals`). Minimizing the combined entropy `S_n` (Eq. (4)) over all hierarchies gives the
hierarchy of singletons, `B_l = N` for all `l` (`nestedEntropy_singletons_le`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Hierarchy

variable {n B C : ℕ}

/-- Summing over the blocks `r` of label `t` under `c`, then over the nodes of block `r`, is
summing over the nodes of label `t` under `c ∘ b`. -/
theorem sum_fiber_fiber {M : Type*} [AddCommMonoid M] (b : Fin n → Fin B) (c : Fin B → Fin C)
    (t : Fin C) (f : Fin n → M) :
    ∑ r ∈ univ.filter (fun r => c r = t), ∑ i ∈ univ.filter (fun i => b i = r), f i =
      ∑ i ∈ univ.filter (fun i => (c ∘ b) i = t), f i := by
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext i; simp

/-- Aggregating twice is aggregating once by the composite labelling: the edge counts of level
`l + 1` are the block matrix of those of level `l`. -/
theorem blockMatrix_comp (A : Matrix (Fin n) (Fin n) ℕ) (b : Fin n → Fin B) (c : Fin B → Fin C) :
    blockMatrix (blockMatrix A b) c = blockMatrix A (c ∘ b) := by
  ext t u
  simp only [blockMatrix]
  rw [← sum_fiber_fiber b c t]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_fiber_fiber b c u (fun j => A i j)

/-- The block sizes of the composite labelling are the sums of the block sizes. -/
theorem blockSizes_comp (b : Fin n → Fin B) (c : Fin B → Fin C) (t : Fin C) :
    blockSizes (c ∘ b) t = ∑ r ∈ univ.filter (fun r => c r = t), blockSizes b r := by
  simp only [blockSizes, card_eq_sum_ones]
  rw [sum_fiber_fiber b c t (fun _ => 1)]

/-- **Section II.A** (`peixoto2014-hierarchical:c:consistency`), nodes: `∑_r n^l_r = B_{l-1}`. -/
theorem sum_blockSizes (b : Fin n → Fin B) : ∑ r, blockSizes b r = n := by
  simp only [blockSizes, card_eq_sum_ones]
  rw [sum_fiberwise (univ : Finset (Fin n)) b (fun _ => 1)]
  simp

/-- **Section II.A** (`peixoto2014-hierarchical:c:consistency`), edges: aggregation keeps the
total, so `∑_rs e^l_rs = ∑_rs e^{l-1}_rs`. -/
theorem sum_blockMatrix (A : Matrix (Fin n) (Fin n) ℕ) (b : Fin n → Fin B) :
    ∑ r, ∑ s, blockMatrix A b r s = ∑ i, ∑ j, A i j := by
  simp only [blockMatrix]
  have h : ∀ r, ∑ s, ∑ i ∈ univ.filter (fun i => b i = r), ∑ j ∈ univ.filter (fun j => b j = s),
      A i j = ∑ i ∈ univ.filter (fun i => b i = r), ∑ j, A i j := fun r => by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_fiberwise univ b (fun j => A i j)
  simp_rw [h]
  exact sum_fiberwise univ b (fun i => ∑ j, A i j)

/-- The row sums of the adjacency matrix are the degrees. -/
theorem sum_adjMatrix_row {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    ∑ j, G.adjMatrix ℕ i j = G.degree i := by
  have := G.adjMatrix_mulVec_const_apply (α := ℕ) (a := 1) (v := i)
  simpa [Matrix.mulVec, dotProduct] using this

/-- The entries of the adjacency matrix sum to twice the number of edges. -/
theorem sum_adjMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ i, ∑ j, G.adjMatrix ℕ i j = 2 * #G.edgeFinset := by
  simp_rw [sum_adjMatrix_row]
  exact G.sum_degrees_eq_twice_card_edges

/-- A property of the block matrix of every level of a hierarchy, given the multiplicity matrix
of the level below it. -/
def Hierarchy.EveryLevel (P : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℕ → Prop) :
    {m : ℕ} → Hierarchy m → Matrix (Fin m) (Fin m) ℕ → Prop
  | _, nil _, _ => True
  | _, level _ b H, A => P (blockMatrix A b) ∧ EveryLevel P H (blockMatrix A b)

/-- **Section II.A** (`peixoto2014-hierarchical:c:consistency`): at every level `l` of every
hierarchy over a simple graph with `E` edges, `∑_rs e^l_rs / 2 = E`. -/
theorem levelTotals {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (H : Hierarchy N) :
    H.EveryLevel (fun e => ∑ r, ∑ s, e r s = 2 * #G.edgeFinset) (G.adjMatrix ℕ) := by
  suffices h : ∀ {m : ℕ} (H : Hierarchy m) (A : Matrix (Fin m) (Fin m) ℕ),
      ∑ i, ∑ j, A i j = 2 * #G.edgeFinset →
        H.EveryLevel (fun e => ∑ r, ∑ s, e r s = 2 * #G.edgeFinset) A from
    h H _ (sum_adjMatrix G)
  intro m H
  induction H with
  | nil _ => intro _ _; trivial
  | level B b H ih =>
    intro A hA
    have hb : ∑ r, ∑ s, blockMatrix A b r s = 2 * #G.edgeFinset := by
      rw [sum_blockMatrix, hA]
    exact ⟨hb, ih _ hb⟩

/-- The hierarchy of singletons: `L + 1` levels, each the identity labelling, `B_l = N`. -/
def singletons (n : ℕ) : ℕ → Hierarchy n
  | 0 => level n id (nil n)
  | L + 1 => level n id (singletons n L)

/-- The ensemble entropies are logarithms of natural numbers, hence nonnegative. -/
theorem entropyT_nonneg {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) :
    0 ≤ entropyT e n :=
  Real.log_natCast_nonneg _

theorem entropyM_nonneg {B : ℕ} (e : Matrix (Fin B) (Fin B) ℕ) (n : Fin B → ℕ) :
    0 ≤ entropyM e n :=
  Real.log_natCast_nonneg _

theorem upperEntropy_nonneg {m : ℕ} (H : Hierarchy m) (A : Matrix (Fin m) (Fin m) ℕ) :
    0 ≤ upperEntropy H A := by
  induction H with
  | nil _ => simp [upperEntropy]
  | level B b H ih =>
    simp only [upperEntropy]
    exact add_nonneg (entropyM_nonneg _ _) (ih _)

theorem nestedEntropy_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : Hierarchy N) : 0 ≤ nestedEntropy G H := by
  cases H with
  | nil _ => simp [nestedEntropy]
  | level B b H =>
    simp only [nestedEntropy]
    exact add_nonneg (entropyT_nonneg _ _) (upperEntropy_nonneg _ _)

theorem blockSizes_id {m : ℕ} (r : Fin m) : blockSizes (id : Fin m → Fin m) r = 1 := by
  simp [blockSizes, filter_eq']

theorem blockMatrix_id {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) :
    blockMatrix A (id : Fin m → Fin m) = A := by
  ext r s
  simp [blockMatrix, filter_eq']

/-- The multigraph entropy of singleton blocks is zero, whatever the multiplicities. -/
theorem entropyM_singletons {m : ℕ} (e : Matrix (Fin m) (Fin m) ℕ) :
    entropyM e (fun _ => 1) = 0 := by
  simp [entropyM, omegaM, Nat.multichoose_one]

theorem upperEntropy_singletons {m : ℕ} (L : ℕ) (A : Matrix (Fin m) (Fin m) ℕ) :
    upperEntropy (singletons m L) A = 0 := by
  induction L generalizing A with
  | zero =>
    simp only [singletons, upperEntropy, blockMatrix_id]
    rw [show blockSizes (id : Fin m → Fin m) = fun _ => 1 from funext blockSizes_id]
    simp [entropyM_singletons]
  | succ L ih =>
    simp only [singletons, upperEntropy, blockMatrix_id]
    rw [show blockSizes (id : Fin m → Fin m) = fun _ => 1 from funext blockSizes_id, ih]
    simp [entropyM_singletons]

/-- The combined entropy of the hierarchy of singletons is zero. -/
theorem nestedEntropy_singletons {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (L : ℕ) : nestedEntropy G (singletons N L) = 0 := by
  have hT : entropyT (G.adjMatrix ℕ) (fun _ => 1) = 0 := by
    have h1 : omegaT (G.adjMatrix ℕ) (fun _ => 1) = 1 := by
      unfold omegaT
      rw [Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
      · intro r _; simp [SimpleGraph.adjMatrix_apply]
      · intro r _
        refine Finset.prod_eq_one fun s _ => ?_
        by_cases h : G.Adj r s <;> simp [SimpleGraph.adjMatrix_apply, h]
    simp [entropyT, h1]
  cases L with
  | zero =>
    simp only [singletons, nestedEntropy, blockMatrix_id, upperEntropy]
    rw [show blockSizes (id : Fin N → Fin N) = fun _ => 1 from funext blockSizes_id, hT]
    simp
  | succ L =>
    simp only [singletons, nestedEntropy, blockMatrix_id]
    rw [show blockSizes (id : Fin N → Fin N) = fun _ => 1 from funext blockSizes_id, hT,
      upperEntropy_singletons]
    simp

/-- **Section II.A** (`peixoto2014-hierarchical:c:trivial-min`): "minimizing [Eq. (4)] across all
possible hierarchies leads to a trivial and meaningless result where `B_l = N` for all `l`": the
hierarchy of singletons, of any depth, minimizes `S_n`. -/
theorem nestedEntropy_singletons_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (L : ℕ) (H : Hierarchy N) : nestedEntropy G (singletons N L) ≤ nestedEntropy G H := by
  rw [nestedEntropy_singletons]
  exact nestedEntropy_nonneg G H

end Peixoto2014Hierarchical

end
