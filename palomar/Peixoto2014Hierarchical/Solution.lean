module

public import Peixoto2014Hierarchical.Defs
public import Peixoto2014Hierarchical.Counts
public import Peixoto2014Hierarchical.ModelSelection
public import Peixoto2014Hierarchical.Entropies
public import Peixoto2014Hierarchical.AppendixA
public import Peixoto2014Hierarchical.AppendixB
public import Peixoto2014Hierarchical.AppendixC
public import Peixoto2014Hierarchical.Algorithm
public import Peixoto2014Hierarchical.Benchmarks
public import Peixoto2014Hierarchical.Bridges
public import Peixoto2014Hierarchical.ResolutionLimit.PlantedPartition
public import Peixoto2014Hierarchical.ResolutionLimit.Merge
public import Peixoto2014Hierarchical.ResolutionLimit.Scaling

/-! # Peixoto 2014: the proofs of the statements of record

Restates each theorem of `Peixoto2014Hierarchical.Challenge` word for word, in the namespace
`Peixoto2014HierarchicalChallenge`, and proves it from the library (formalize-math-paper,
Phase 6). It is the entry point of the library. -/

@[expose] public section

namespace Peixoto2014HierarchicalChallenge

open Finset Filter Topology Peixoto2014Hierarchical Hierarchy

/-- **Eq. (3)** (`peixoto2014-hierarchical:eq:sm`): `Ω_m` counts the multigraphs (symmetric
multiplicity matrices with even diagonal) with block matrix `e`. -/
theorem card_multigraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ)
    (he : e.IsSymm) (hd : ∀ r, Even (e r r)) :
    Nat.card {A : Matrix (Fin m) (Fin m) ℕ // A.IsSymm ∧ (∀ i, Even (A i i)) ∧
      blockMatrix A b = e} = omegaM e (blockSizes b) :=
  Peixoto2014Hierarchical.card_multigraphs b e he hd

open Classical in
/-- **Eq. (1)**, the exact count (`peixoto2014-hierarchical:c:omega-t`): `Ω_t` counts the simple
graphs with block matrix `e`. -/
theorem card_simpleGraphs {m B : ℕ} (b : Fin m → Fin B) (e : Matrix (Fin B) (Fin B) ℕ)
    (he : e.IsSymm) (hd : ∀ r, Even (e r r)) :
    Nat.card {G : SimpleGraph (Fin m) // blockMatrix (G.adjMatrix ℕ) b = e} =
      omegaT e (blockSizes b) :=
  Peixoto2014Hierarchical.card_simpleGraphs b e he hd

/-- **Eq. (10)** (`peixoto2014-hierarchical:eq:dl_flat`): the flat hierarchy `{B, 1}` recovers
the nonhierarchical description length. -/
theorem descriptionLength_flat {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) :
    descriptionLength G (flat b) =
      entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) + flatModelDL b #G.edgeFinset :=
  Peixoto2014Hierarchical.descriptionLength_flat G b

/-- **Section II.B** (`peixoto2014-hierarchical:c:min-nested-le-flat`): `min Σ ≤ min Σ_{L=1}`. -/
theorem iInf_descriptionLength_le_iInf_flat {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    ⨅ H : {H : Hierarchy N // H.Complete ∧ H.Nonincreasing}, descriptionLength G H.1 ≤
      ⨅ p : {p : (B : ℕ) × (Fin N → Fin B) // 1 ≤ p.1 ∧ p.1 ≤ N},
        (entropyT (blockMatrix (G.adjMatrix ℕ) p.1.2) (blockSizes p.1.2) +
          flatModelDL p.1.2 #G.edgeFinset) :=
  Peixoto2014Hierarchical.iInf_descriptionLength_le_iInf_flat G

/-- **Appendix A** (`peixoto2014-hierarchical:c:bms-equals-mdl`): `P(G, {b_i} | B) =
exp(-Σ_{L=1})`, that is `ln P(G, {b_i} | B) = -Σ_{L=1}` with `P(G, {b_i} | B) > 0`, for a
partition into `B + 1` blocks. -/
theorem integratedLikelihood_eq_exp {N B : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin (B + 1)) :
    integratedLikelihood G b =
      Real.exp (-(entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) +
        flatModelDL b #G.edgeFinset)) :=
  Peixoto2014Hierarchical.integratedLikelihood_eq_exp G b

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
      mergeDelta B B₁ M nc ec :=
  Peixoto2014Hierarchical.descriptionLength_merge G b c c₂ H hc nc ec hsize₁ hsize₂ hint₁ hint₂ hiso

/-- **Section II.B.1** (`peixoto2014-hierarchical:c:merge-printed`): the printed expression always
exceeds the exact change (`M = N + 2 n_c` nodes). -/
theorem mergeDelta_lt_printed (B B₁ N nc ec : ℕ) (hnc : 1 ≤ nc) :
    mergeDelta B B₁ (N + 2 * nc) nc ec < printedMergeDelta B B₁ N nc ec :=
  Peixoto2014Hierarchical.mergeDelta_lt_printed B B₁ N nc ec hnc

/-- **Eq. (12)** (`peixoto2014-hierarchical:eq:bstar`) for Eq. (11) as printed. -/
theorem printedDL_minimizer_tendsto (σ k : ℝ) (hσ : 2 ≤ σ) (hk : 2 < k) (Bstar : ℕ → ℝ)
    (hpos : ∀ N, 0 < Bstar N)
    (hmin : ∀ N : ℕ, 0 < N → IsMinOn (printedDL σ N (k * N / 2)) (Set.Ioi 0) (Bstar N)) :
    Tendsto (fun N : ℕ => Bstar N * Real.log N / N) atTop
      (𝓝 ((k / 2 - 1) * (σ - 1) / σ ^ 2)) :=
  Peixoto2014Hierarchical.printedDL_minimizer_tendsto σ k hσ hk Bstar hpos hmin

/-- `regularModelDL` is the model description length `L_t` of the regular hierarchy over any
simple graph whose lowest level is made of isolated blocks of `q` edges. -/
theorem modelDL_regularHierarchy {σ L n q : ℕ} (G : SimpleGraph (Fin (σ ^ L * n)))
    [DecidableRel G.Adj]
    (hG : blockMatrix (G.adjMatrix ℕ) (regularLowest σ L n) = isolatedBlocks (σ ^ L) q) :
    modelDL (G.adjMatrix ℕ) (regularHierarchy σ L n) = regularModelDL σ L n q :=
  Peixoto2014Hierarchical.modelDL_regularHierarchy G hG

theorem regularHierarchy_complete (σ L n : ℕ) : (regularHierarchy σ L n).Complete :=
  Peixoto2014Hierarchical.regularHierarchy_complete σ L n

/-- **Eq. (11)**, corrected (`peixoto2014-hierarchical:c:dl-opt-exact`): the expansion of the
exact model description length of the regular hierarchy. -/
theorem regularModelDL_expansion (σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ C : ℝ, ∀ L n q : ℕ, 1 ≤ n → 1 ≤ q →
      |regularModelDL σ L n q - regularMain σ L n q| ≤
        C * (σ ^ L + (L + 1) * Real.log (σ ^ L * n + σ ^ L * q + 1)) :=
  Peixoto2014Hierarchical.regularModelDL_expansion σ hσ

/-- **Eq. (11)** as printed (`peixoto2014-hierarchical:c:dl-opt-printed`): its model terms (its right
side plus `E ln B`) exceed the exact model description length of the regular hierarchy by
`σ B ln B + o(B ln B)`, as `B = σ^L → ∞` with `n` nodes and `q` edges per block fixed. -/
theorem printedDL_sub_regularModelDL_tendsto (σ n q : ℕ) (hσ : 2 ≤ σ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) :
    Tendsto (fun L : ℕ => (printedDL σ (σ ^ L * n) (σ ^ L * q) (σ ^ L) +
        σ ^ L * q * Real.log (σ ^ L) - regularModelDL σ L n q) /
        (σ ^ L * Real.log (σ ^ L))) atTop (𝓝 (σ : ℝ)) :=
  Peixoto2014Hierarchical.printedDL_sub_regularModelDL_tendsto σ n q hσ hn hq

/-- **Eq. (12)** for the exact description length of the regular hierarchy
(`peixoto2014-hierarchical:c:bstar-exact`), for `N = n₀ σ^J` nodes and average degree
`2 e₀ / n₀ > 2`. -/
theorem regular_minimizer_theta (σ n₀ e₀ : ℕ) (hσ : 2 ≤ σ) (hn₀ : 0 < n₀) (hne : n₀ < e₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ J in atTop, ∀ L ≤ J,
      (∀ L' ≤ J, regularObjective σ n₀ e₀ J L ≤ regularObjective σ n₀ e₀ J L') →
        c₁ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) ≤ σ ^ L ∧
          (σ ^ L : ℝ) ≤ c₂ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) :=
  Peixoto2014Hierarchical.regular_minimizer_theta σ n₀ e₀ hσ hn₀ hne

/-- **Section III** (`peixoto2014-hierarchical:c:moves-construct`): the moves connect any two
complete hierarchies with `B_l ≤ B_{l-1}`, through such hierarchies. -/
theorem Move.reachable_nonincreasing {n : ℕ} {H H' : Hierarchy n} (hH : H.Complete)
    (hH' : H'.Complete) (hn : H.Nonincreasing) (hn' : H'.Nonincreasing) :
    Relation.ReflTransGen (fun K K' => Move K K' ∧ K.Nonincreasing ∧ K'.Nonincreasing) H H' :=
  Peixoto2014Hierarchical.Move.reachable_nonincreasing hH hH' hn hn'

end Peixoto2014HierarchicalChallenge

end
