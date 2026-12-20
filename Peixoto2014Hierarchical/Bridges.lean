module

public import Peixoto2014Hierarchical.Model
public import NetworkScience.Multigraph.Blocks
public import NetworkScience.Partition.Basic

/-! # The definitions of the Challenge and the network core of the collection

The Challenge restates in Mathlib's vocabulary the objects that the collection's library
`NetworkScience` holds: `blockSizes` is `NetworkScience.blockSize`, the block matrix of a
multigraph's adjacency is `NetworkScience.Multigraph.blockEdges`, which is the adjacency of the
quotient multigraph, and the adjacency matrix of a simple graph is that of
`NetworkScience.Multigraph.ofSimpleGraph`. So the levels of a hierarchy are the successive quotients
of the network, and `blockMatrix_comp` is the core's `quotient_quotient`. -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset NetworkScience

variable {n B : ℕ}

theorem blockSizes_eq_blockSize (b : Fin n → Fin B) : blockSizes b = blockSize b := rfl

/-- The block matrix of a multigraph's adjacency is the core's `blockEdges`. -/
theorem blockMatrix_adj_eq_blockEdges (G : Multigraph (Fin n)) (b : Fin n → Fin B) :
    blockMatrix (fun i j => G.adj i j) b = fun r s => G.blockEdges b r s := rfl

/-- The block matrix of a multigraph's adjacency is the adjacency of its quotient. -/
theorem blockMatrix_adj_eq_adj_quotient (G : Multigraph (Fin n)) (b : Fin n → Fin B) :
    blockMatrix (fun i j => G.adj i j) b = fun r s => (G.quotient b).adj r s := by
  ext r s
  rw [Multigraph.adj_quotient]
  rfl

/-- The block matrix of the block matrix of a multigraph's adjacency is the adjacency of the
quotient of its quotient: `blockMatrix_comp` is the core's `quotient_quotient`. -/
theorem blockMatrix_blockMatrix_adj_eq_adj_quotient_quotient {C : ℕ} (G : Multigraph (Fin n))
    (b : Fin n → Fin B) (c : Fin B → Fin C) :
    blockMatrix (blockMatrix (fun i j => G.adj i j) b) c =
      fun t u => ((G.quotient b).quotient c).adj t u := by
  rw [Multigraph.quotient_quotient]
  exact (blockMatrix_comp (fun i j => G.adj i j) b c).trans
    (blockMatrix_adj_eq_adj_quotient G (c ∘ b))

/-- The adjacency matrix of a simple graph is that of the multigraph it defines. -/
theorem adjMatrix_eq_adj_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.adjMatrix ℕ = fun i j => (Multigraph.ofSimpleGraph G).adj i j := by
  ext i j
  rw [Multigraph.adj_ofSimpleGraph, SimpleGraph.adjMatrix_apply]

/-- The block matrix of a simple graph is the core's `blockEdges` of the multigraph it defines. -/
theorem blockMatrix_adjMatrix_eq_blockEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Fin B) :
    blockMatrix (G.adjMatrix ℕ) b = fun r s => (Multigraph.ofSimpleGraph G).blockEdges b r s := by
  rw [adjMatrix_eq_adj_ofSimpleGraph]
  rfl

end Peixoto2014Hierarchical

end
