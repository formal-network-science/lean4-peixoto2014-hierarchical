module

public import Peixoto2014Hierarchical.Model
public import Mathlib.Logic.Relation

/-! # Section III: the moves of the inference algorithm

The greedy algorithm changes a hierarchy by three local moves at a level `l`: **resize** (a new
partition of the nodes of level `l - 1` into a new number of blocks, which must not merge nodes
that belong to different blocks of level `l + 1`), **insert** (a new level at `l`, chosen in the
same way) and **delete** (the nodes of level `l - 1` grouped directly as in level `l + 1`).

* "Through repeated applications of these moves, it is possible to construct any hierarchy":
  any complete hierarchy (`B_L = 1`) reaches any other (`Move.reachable`), and the moves keep
  `B_L = 1` (`Move.complete_iff`).
* The change of the description length under a resize "depends only on the modifications made
  in the current and upper levels, `l` and `l + 1`" (`descriptionLength_resize`,
  `levelDL_resize`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Hierarchy

/-- The moves keep the top level a single block (`B_L = 1`, which Section III imposes). -/
theorem Move.complete_iff {n : ℕ} {H H' : Hierarchy n} (h : Move H H') :
    H.Complete ↔ H'.Complete := by
  induction h with
  | resize b b₂ x y H h => cases H <;> simp [Complete]
  | insert b x y H h => cases H <;> simp [Complete]
  | delete b b₂ H => cases H <;> simp [Complete]
  | above b h ih => cases h <;> simpa [Complete] using ih

/-- The hierarchy with the single level of one block. -/
def Hierarchy.oneLevel (n : ℕ) : Hierarchy n := level 1 (oneBlock n) (nil 1)

/-- Every complete hierarchy reaches the hierarchy of one level by deletes, and is reached from it
by inserts. -/
theorem Move.reachable_oneLevel {B : ℕ} (H : Hierarchy B) :
    ∀ {n : ℕ} (b : Fin n → Fin B), (level B b H).Complete →
      Relation.ReflTransGen Move (level B b H) (Hierarchy.oneLevel n) ∧
        Relation.ReflTransGen Move (Hierarchy.oneLevel n) (level B b H) := by
  induction H with
  | nil B =>
    intro n b hb
    simp only [Complete] at hb
    subst hb
    have : b = oneBlock n := funext fun i => Subsingleton.elim _ _
    subst this
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | level B₂ b₂ H₂ ih =>
    intro n b hb
    have hb' : (level B₂ (b₂ ∘ b) H₂).Complete := by
      cases H₂ <;> simpa [Complete] using hb
    obtain ⟨h₁, h₂⟩ := ih (b₂ ∘ b) hb'
    refine ⟨Relation.ReflTransGen.head (Move.delete b b₂ H₂) h₁,
      Relation.ReflTransGen.tail h₂ (Move.insert (b₂ ∘ b) b b₂ H₂ rfl)⟩

/-- **Section III** (`peixoto2014-hierarchical:c:moves-construct`): "Through repeated
applications of these moves, it is possible to construct any hierarchy": any complete hierarchy
reaches any other by moves. -/
theorem Move.reachable {n : ℕ} {H H' : Hierarchy n} (hH : H.Complete) (hH' : H'.Complete) :
    Relation.ReflTransGen Move H H' := by
  cases H with
  | nil _ => exact absurd hH (by simp [Complete])
  | level B b H =>
    cases H' with
    | nil _ => exact absurd hH' (by simp [Complete])
    | level B' b' H' =>
      exact (Move.reachable_oneLevel H b hH).1.trans (Move.reachable_oneLevel H' b' hH').2

/-- The deletes and inserts of `Move.reachable_oneLevel` stay within the hierarchies with
`B_l ≤ B_{l-1}`. -/
theorem Move.reachable_oneLevel_nonincreasing {B : ℕ} (H : Hierarchy B) :
    ∀ {n : ℕ} (b : Fin n → Fin B), (level B b H).Complete → (level B b H).Nonincreasing →
      Relation.ReflTransGen (fun K K' => Move K K' ∧ K.Nonincreasing ∧ K'.Nonincreasing)
          (level B b H) (Hierarchy.oneLevel n) ∧
        Relation.ReflTransGen (fun K K' => Move K K' ∧ K.Nonincreasing ∧ K'.Nonincreasing)
          (Hierarchy.oneLevel n) (level B b H) := by
  induction H with
  | nil B =>
    intro n b hb _
    simp only [Complete] at hb
    subst hb
    have : b = oneBlock n := funext fun i => Subsingleton.elim _ _
    subst this
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | level B₂ b₂ H₂ ih =>
    intro n b hb hn
    have hb' : (level B₂ (b₂ ∘ b) H₂).Complete := by
      cases H₂ <;> simpa [Complete] using hb
    have hn' : (level B₂ (b₂ ∘ b) H₂).Nonincreasing := by
      simp only [Nonincreasing] at hn ⊢
      exact ⟨hn.2.1.trans hn.1, hn.2.2⟩
    obtain ⟨h₁, h₂⟩ := ih (b₂ ∘ b) hb' hn'
    exact ⟨Relation.ReflTransGen.head ⟨Move.delete b b₂ H₂, hn, hn'⟩ h₁,
      Relation.ReflTransGen.tail h₂ ⟨Move.insert (b₂ ∘ b) b b₂ H₂ rfl, hn', hn⟩⟩

/-- **Section III** (`peixoto2014-hierarchical:c:moves-construct`), within the hierarchies of the
paper: between two complete hierarchies with `B_l ≤ B_{l-1}` at every level, there is a sequence
of moves whose every intermediate hierarchy also has `B_l ≤ B_{l-1}`. -/
theorem Move.reachable_nonincreasing {n : ℕ} {H H' : Hierarchy n} (hH : H.Complete)
    (hH' : H'.Complete) (hn : H.Nonincreasing) (hn' : H'.Nonincreasing) :
    Relation.ReflTransGen (fun K K' => Move K K' ∧ K.Nonincreasing ∧ K'.Nonincreasing) H H' := by
  cases H with
  | nil _ => exact absurd hH (by simp [Complete])
  | level B b H =>
    cases H' with
    | nil _ => exact absurd hH' (by simp [Complete])
    | level B' b' H' =>
      exact (Move.reachable_oneLevel_nonincreasing H b hH hn).1.trans
        (Move.reachable_oneLevel_nonincreasing H' b' hH' hn').2

/-- The description length contributed by a hierarchy above a level whose multigraph is `A`:
the entropies `S_m` of its levels and the partition terms of all its levels but the top. -/
noncomputable def levelDL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (H : Hierarchy n) : ℝ :=
  upperEntropy H A + partitionTerms H

/-- **Section III** (`peixoto2014-hierarchical:c:resize-local`), at the lowest level: the change
of the description length under a resize depends only on the levels `0` and `1`; the hierarchy
`H` above them does not enter. -/
theorem descriptionLength_resize {N B B' B₂ B₃ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → Fin B) (b₂ : Fin B → Fin B₂) (x : Fin N → Fin B')
    (y : Fin B' → Fin B₂) (h : y ∘ x = b₂ ∘ b) (b₃ : Fin B₂ → Fin B₃) (H : Hierarchy B₃) :
    descriptionLength G (level B' x (level B₂ y (level B₃ b₃ H))) -
        descriptionLength G (level B b (level B₂ b₂ (level B₃ b₃ H))) =
      (entropyT (blockMatrix (G.adjMatrix ℕ) x) (blockSizes x) + partitionDL x +
          entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) x) y) (blockSizes y) +
          partitionDL y) -
        (entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) + partitionDL b +
          entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) b) b₂) (blockSizes b₂) +
          partitionDL b₂) := by
  have hc : blockMatrix (blockMatrix (G.adjMatrix ℕ) x) y =
      blockMatrix (blockMatrix (G.adjMatrix ℕ) b) b₂ := by
    rw [blockMatrix_comp, blockMatrix_comp, h]
  simp only [descriptionLength, modelDL, upperEntropy, partitionTerms]
  rw [hc]
  ring

/-- **Section III** (`peixoto2014-hierarchical:c:resize-local`), at the lowest level, when the
level above it is the top (`B_L = 1`, whose partition term does not count). -/
theorem descriptionLength_resize_top {N B B' : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → Fin B) (b₂ : Fin B → Fin 1) (x : Fin N → Fin B') (y : Fin B' → Fin 1) :
    descriptionLength G (level B' x (level 1 y (nil 1))) -
        descriptionLength G (level B b (level 1 b₂ (nil 1))) =
      (entropyT (blockMatrix (G.adjMatrix ℕ) x) (blockSizes x) + partitionDL x +
          entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) x) y) (blockSizes y)) -
        (entropyT (blockMatrix (G.adjMatrix ℕ) b) (blockSizes b) + partitionDL b +
          entropyM (blockMatrix (blockMatrix (G.adjMatrix ℕ) b) b₂) (blockSizes b₂)) := by
  simp only [descriptionLength, modelDL, upperEntropy, partitionTerms]
  ring

/-- **Section III** (`peixoto2014-hierarchical:c:resize-local`), at an upper level: the same for
the part of the description length above a level whose multigraph is `A`. -/
theorem levelDL_resize {n B B' B₂ B₃ : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b : Fin n → Fin B)
    (b₂ : Fin B → Fin B₂) (x : Fin n → Fin B') (y : Fin B' → Fin B₂) (h : y ∘ x = b₂ ∘ b)
    (b₃ : Fin B₂ → Fin B₃) (H : Hierarchy B₃) :
    levelDL A (level B' x (level B₂ y (level B₃ b₃ H))) -
        levelDL A (level B b (level B₂ b₂ (level B₃ b₃ H))) =
      (entropyM (blockMatrix A x) (blockSizes x) + partitionDL x +
          entropyM (blockMatrix (blockMatrix A x) y) (blockSizes y) + partitionDL y) -
        (entropyM (blockMatrix A b) (blockSizes b) + partitionDL b +
          entropyM (blockMatrix (blockMatrix A b) b₂) (blockSizes b₂) + partitionDL b₂) := by
  have hc : blockMatrix (blockMatrix A x) y = blockMatrix (blockMatrix A b) b₂ := by
    rw [blockMatrix_comp, blockMatrix_comp, h]
  simp only [levelDL, upperEntropy, partitionTerms]
  rw [hc]
  ring

end Peixoto2014Hierarchical

end
