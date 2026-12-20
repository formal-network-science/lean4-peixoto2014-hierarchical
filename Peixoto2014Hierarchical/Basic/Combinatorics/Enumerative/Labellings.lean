module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.DomMulAct

/-! # Labellings with given block sizes

A labelling `b : α → β` of a finite set by a finite set of labels has the block sizes
`#{i | b i = r}`. The labellings with given sizes `k` (summing to `#α`) number
`#α! / ∏ k_r!`, the multinomial coefficient (`card_labellings_fibres_mul_prod_factorial`), and the
vectors of sizes summing to `M` number `((#β, M))`, the multisets of size `M` over `β`
(`card_vectors_sum_eq`; stars and bars).

The first count is the orbit-stabilizer theorem: the permutations of `α` act on the labellings by
precomposition, the labellings with block sizes `k` form one orbit, and the stabilizer of one of
them permutes each block within itself, `∏ k_r!` permutations (`DomMulAct.stabilizer_card`). -/

@[expose] public section

open Finset

namespace Fintype

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] in
/-- Block sizes `k` summing to `#α` are the block sizes of some labelling: label `α` through an
equivalence with `Σ r, Fin (k r)`. -/
theorem exists_labelling_card_fibres_eq (k : β → ℕ) (hk : ∑ r, k r = card α) :
    ∃ b : α → β, ∀ r, #(univ.filter fun i => b i = r) = k r := by
  have e : α ≃ Σ r, Fin (k r) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hk])
  refine ⟨fun a => (e a).1, fun r => ?_⟩
  rw [← Fintype.card_subtype]
  calc card {a // (e a).1 = r} = card {x : Σ r, Fin (k r) // x.1 = r} :=
        Fintype.card_congr (e.subtypeEquiv fun a => Iff.rfl)
    _ = k r := by rw [Fintype.card_congr (Equiv.sigmaSubtype r), Fintype.card_fin]

omit [DecidableEq α] [Fintype β] in
/-- Two labellings with the same block sizes differ by a permutation of `α`: match the blocks of
each label by a bijection. -/
theorem exists_perm_comp_eq_of_card_fibres_eq {b b' : α → β}
    (h : ∀ r, #(univ.filter fun i => b i = r) = #(univ.filter fun i => b' i = r)) :
    ∃ σ : Equiv.Perm α, b ∘ σ = b' := by
  have e : ∀ r, {a // b' a = r} ≃ {a // b a = r} := fun r =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h r])
  refine ⟨(Equiv.sigmaFiberEquiv b').symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv b)), ?_⟩
  funext a
  simp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  exact (e (b' a) ⟨a, rfl⟩).2

/-- The labellings of `α` by `β` with block sizes `k`, times `∏ k_r!`, number `#α!`. -/
theorem card_labellings_fibres_mul_prod_factorial (k : β → ℕ) (hk : ∑ r, k r = card α) :
    #(univ.filter fun b : α → β => ∀ r, #(univ.filter fun i => b i = r) = k r) *
        ∏ r, (k r).factorial = (card α).factorial := by
  obtain ⟨b₀, hb₀⟩ := exists_labelling_card_fibres_eq (α := α) k hk
  set L := univ.filter fun b : α → β => ∀ r, #(univ.filter fun i => b i = r) = k r with hL
  have hmaps : ∀ σ : Equiv.Perm α, b₀ ∘ σ ∈ L := by
    intro σ
    simp only [hL, mem_filter, mem_univ, true_and]
    intro r
    rw [← hb₀ r, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun a => Iff.rfl)
  have hstab : card {g : Equiv.Perm α // b₀ ∘ g = b₀} = ∏ r, (k r).factorial := by
    rw [DomMulAct.stabilizer_card]
    refine Fintype.prod_congr _ _ fun r => ?_
    rw [Fintype.card_subtype, hb₀]
  have hfib : ∀ b ∈ L, #(univ.filter fun σ : Equiv.Perm α => b₀ ∘ σ = b) =
      ∏ r, (k r).factorial := by
    intro b hb
    simp only [hL, mem_filter, mem_univ, true_and] at hb
    obtain ⟨σ₁, rfl⟩ := exists_perm_comp_eq_of_card_fibres_eq (b := b₀) (b' := b)
      fun r => by rw [hb₀, hb]
    rw [← hstab, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight σ₁⁻¹) fun σ => ?_)
    constructor
    · intro h
      funext a
      simpa [Equiv.Perm.mul_apply] using congrFun h (σ₁⁻¹ a)
    · intro h
      funext a
      simpa [Equiv.Perm.mul_apply] using congrFun h (σ₁ a)
  rw [← Fintype.card_perm, ← Finset.card_univ,
    card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => b₀ ∘ σ) (t := L)
      (fun σ _ => hmaps σ), Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- The vectors of `card β` natural numbers summing to `M` number `((card β, M))`. -/
theorem card_vectors_sum_eq (M : ℕ) :
    Nat.card {k : β → ℕ // ∑ r, k r = M} = (card β).multichoose M := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype β M), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose]

end Fintype

end
