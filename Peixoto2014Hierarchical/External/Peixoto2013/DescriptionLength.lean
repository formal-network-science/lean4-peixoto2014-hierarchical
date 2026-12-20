module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Basic

/-! # Peixoto 2013: the description length of the flat block model

Peixoto, *Parsimonious module inference in large networks*, Phys. Rev. Lett. 110, 148701 (2013),
counts the block matrices `e_rs` of a multigraph with `B` nodes, self-loops allowed, and `E`
edges as `((((B, 2)), E))`, and the partitions of `N` nodes into `B` blocks as `B^N`, and takes
the logarithm of their product as the information needed to describe the traditional model
(the text before its Eq. (lt), whose right side is an approximation of this logarithm for
`E ≫ 1`). For the degree-corrected model it adds the entropy of the degree sequence,
`-N ∑_k p_k ln p_k` (its Eq. (lc)). These are the definitions that Peixoto 2014 compares with. -/

@[expose] public section

namespace External.Peixoto2013

/-- `L_t = ln(((((B, 2)), E)) ⋅ B^N)`: the description length of the flat traditional model in
Peixoto 2013 (before its Eq. (lt)). -/
noncomputable def modelDLt (B N E : ℕ) : ℝ :=
  Real.log ((B.multichoose 2).multichoose E) + N * Real.log B

/-- The degree term of Peixoto 2013's Eq. (lc), `-N ∑_k p_k ln p_k`, for a degree distribution
`p` supported on the degrees `0, …, K - 1`. -/
noncomputable def degreeDL (N K : ℕ) (p : ℕ → ℝ) : ℝ :=
  N * ∑ k ∈ Finset.range K, Real.negMulLog (p k)

end External.Peixoto2013

end
