module

public import Peixoto2014Hierarchical.Defs

/-! # Section IV: synthetic benchmarks

On the nested planted-partition benchmark, the paper observes that the inferred hierarchy can be
shallower than the planted one while "both the inferred hierarchy, as well as the planted model
are fully equivalent, i.e. they generate the same networks": they have the same lowest-level
partition and block matrix, and the shallower one "require[s] less information to be described".
The observation is about the hierarchies inferred in the experiment. Its mathematical content is
Eq. (5) itself: the network enters the description length only through the entropy `S_t` of the
lowest level, so two hierarchies with the same lowest level differ in `Σ` exactly by their model
description lengths (`descriptionLength_sub_of_same_lowest`, immediate from the definition). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Hierarchy

/-- **Section IV** (`peixoto2014-hierarchical:c:same-networks`): two hierarchies with the same
lowest level `b` describe the network by the same entropy `S_t`, and their description lengths
differ by their model description lengths `L_t`, the information needed to describe them. -/
theorem descriptionLength_sub_of_same_lowest {N B : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → Fin B) (H H' : Hierarchy B) :
    descriptionLength G (level B b H) - descriptionLength G (level B b H') =
      modelDL (G.adjMatrix ℕ) (level B b H) - modelDL (G.adjMatrix ℕ) (level B b H') := by
  simp only [descriptionLength]
  ring

end Peixoto2014Hierarchical

end
