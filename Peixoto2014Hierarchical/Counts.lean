module

public import Peixoto2014Hierarchical.Defs
public import Peixoto2014Hierarchical.Bridges
public import NetworkScience.Count.Multigraphs
public import NetworkScience.Count.SimpleGraphs

/-! # The ensemble entropies are logarithms of numbers of graphs

The paper defines the ensemble entropy as `S = ln Ω`, with `Ω` the number of network realizations
with the given block counts (Section II.A), and takes its values from Peixoto 2012: Eq. (3) for
multigraphs, and the count behind Eq. (1) for simple graphs. `omegaT` and `omegaM` are these
closed forms; the two theorems here say that they count the graphs. They are results of
Peixoto 2012 (its Eqs. (1)-(2) and (22)-(23)), formalized in the collection's library
`NetworkScience` (`NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq`,
`NetworkScience.Multigraph.card_blockEdges_eq`), whose block sizes and block counts are
`blockSizes` and `blockMatrix` (`Bridges.lean`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset NetworkScience

variable {m B : ℕ}

/-- **Eq. (3)** (`peixoto2014-hierarchical:eq:sm`), cited from Peixoto 2012
(`peixoto2012:eq:omega_multi`, formalized as `NetworkScience.Multigraph.card_blockEdges_eq`): the
number of multigraphs on `Fin m` (symmetric matrices of multiplicities, the diagonal counting each
self-loop twice) with block matrix `e` under the labelling `b` is `Ω_m(e, n)`. A multigraph of
`NetworkScience` is its matrix of edge counts (`Multigraph.adj_ofAdj`, `Multigraph.ofAdj_adj`). -/
theorem card_multigraphs (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) :
    Nat.card {A : Matrix (Fin m) (Fin m) ℕ // A.IsSymm ∧ (∀ i, Even (A i i)) ∧
      blockMatrix A b = e} = omegaM e (blockSizes b) := by
  have h := Multigraph.card_blockEdges_eq b (e := e) (fun r s => he.apply s r) hd
  rw [← blockSizes_eq_blockSize] at h
  rw [omegaM, ← h]
  have hsymm : ∀ A : Matrix (Fin m) (Fin m) ℕ, A.IsSymm → ∀ i j, A i j = A j i :=
    fun A hA i j => hA.apply j i
  exact Nat.card_congr
    { toFun := fun A => ⟨Multigraph.ofAdj A.1, fun r s => by
        rw [← congrFun₂ (blockMatrix_adj_eq_blockEdges (Multigraph.ofAdj A.1) b) r s,
          Multigraph.adj_ofAdj (hsymm A.1 A.2.1) A.2.2.1]
        exact congrFun₂ A.2.2.2 r s⟩
      invFun := fun G => ⟨G.1.adj, Matrix.IsSymm.ext fun i j => G.1.adj_comm j i,
        G.1.even_adj_self, by
          ext r s
          exact (congrFun₂ (blockMatrix_adj_eq_blockEdges G.1 b) r s).trans (G.2 r s)⟩
      left_inv := fun A => Subtype.ext (Multigraph.adj_ofAdj (hsymm A.1 A.2.1) A.2.2.1)
      right_inv := fun G => Subtype.ext (Multigraph.ofAdj_adj G.1) }

open Classical in
/-- **Eq. (1)**, the exact count (`peixoto2014-hierarchical:c:omega-t`), cited from
Peixoto 2012 (`peixoto2012:eq:omega_prod`, formalized as
`NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq`): the number of simple graphs on `Fin m`
with block matrix `e` under the labelling `b` is `Ω_t(e, n)`. -/
theorem card_simpleGraphs (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ) (he : e.IsSymm)
    (hd : ∀ r, Even (e r r)) :
    Nat.card {G : SimpleGraph (Fin m) // blockMatrix (G.adjMatrix ℕ) b = e} =
      omegaT e (blockSizes b) := by
  have h := Multigraph.card_simpleGraph_blockEdges_eq b (e := e) (fun r s => he.apply s r) hd
  rw [← blockSizes_eq_blockSize] at h
  rw [omegaT, ← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun G => ?_)
  rw [blockMatrix_adjMatrix_eq_blockEdges]
  exact ⟨fun h r s => congrFun₂ h r s, fun h => funext₂ h⟩

end Peixoto2014Hierarchical

end
