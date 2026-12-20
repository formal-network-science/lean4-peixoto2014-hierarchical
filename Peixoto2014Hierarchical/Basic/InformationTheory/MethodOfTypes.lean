module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # The method of types: multinomial coefficients and entropy

For counts `k_i` with total `M = ∑ k_i` over a finite set `s`, the multinomial coefficient
`M! / ∏ k_i!` and the entropy `H = ∑ -p_i ln p_i` of the type `p_i = k_i / M` satisfy

`M H - ln ((#s, M)) ≤ ln (M! / ∏ k_i!) ≤ M H`

(Csiszár and Körner; Cover and Thomas, *Elements of Information Theory*, Theorem 11.1.3, with the
number of types `((#s, M))` in place of its bound `(M + 1)^{#s}`). The upper bound is the
multinomial theorem; the lower bound holds because the type of `k` is the most likely type under
`p`, and the `((#s, M))` types share probability one. For two parts this is
`ln C(M, m) ≤ M H_b(m / M) ≤ ln C(M, m) + ln(M + 1)`. -/

@[expose] public section

open Real

namespace Nat

/-- `k^m / m! ≤ k^k / k!` for all naturals `k, m`: the weights `k^j / j!` are largest at `j = k`,
because `a! / b! ≥ b^(a - b)` for all naturals `a, b`. -/
theorem pow_mul_factorial_le_pow_self_mul_factorial (k m : ℕ) :
    k ^ m * k.factorial ≤ k ^ k * m.factorial := by
  rcases le_total m k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_descFactorial (Nat.le_add_left d m)
    rw [Nat.add_sub_cancel] at h1
    calc (m + d) ^ m * (m + d).factorial
        = (m + d) ^ m * (m.factorial * (m + d).descFactorial d) := by rw [h1]
      _ ≤ (m + d) ^ m * (m.factorial * (m + d) ^ d) := by
          gcongr; exact Nat.descFactorial_le_pow _ _
      _ = (m + d) ^ (m + d) * m.factorial := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_pow_sub_le_factorial h
    rw [Nat.add_sub_cancel_left] at h1
    calc k ^ (k + d) * k.factorial = k ^ k * (k.factorial * k ^ d) := by ring
      _ ≤ k ^ k * (k + d).factorial := by gcongr

end Nat

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- The functions `ι → ℕ` supported in `s` with sum `n` number `((#s, n))`. -/
theorem card_piAntidiag_nat_eq_multichoose (s : Finset ι) (n : ℕ) :
    #(s.piAntidiag n) = (#s).multichoose n := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose, finsuppAntidiag, card_map, card_attach]

omit [DecidableEq ι] in
/-- For `∑_{i ∈ s} m_i = M ≠ 0`:
`multinomial(m) ∏ (k_i / M)^{m_i} = (M! / M^M) ∏ k_i^{m_i} / m_i!`. -/
theorem multinomial_mul_prod_div_pow_eq (s : Finset ι) (k m : ι → ℕ) {M : ℕ} (hM : M ≠ 0)
    (hm : ∑ i ∈ s, m i = M) :
    (Nat.multinomial s m : ℝ) * ∏ i ∈ s, ((k i : ℝ) / M) ^ m i =
      M.factorial / (M : ℝ) ^ M * ∏ i ∈ s, ((k i : ℝ) ^ m i / (m i).factorial) := by
  have hspec : (∏ i ∈ s, ((m i).factorial : ℝ)) * Nat.multinomial s m = M.factorial := by
    rw [← hm]; exact_mod_cast Nat.multinomial_spec s m
  have hprod : (∏ i ∈ s, ((m i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => by positivity
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  simp_rw [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hm]
  rw [← hspec]
  field_simp

omit [DecidableEq ι] in
/-- The type of `k` is the most likely type under `p = k / M`: for every `m` with the same total
`M`, `multinomial(m) ∏ p_i^{m_i} ≤ multinomial(k) ∏ p_i^{k_i}`. -/
theorem multinomial_mul_prod_pow_le (s : Finset ι) (k m : ι → ℕ)
    (hm : ∑ i ∈ s, m i = ∑ i ∈ s, k i) :
    (Nat.multinomial s m : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ m i ≤
      (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i := by
  rcases eq_or_ne (∑ j ∈ s, k j) 0 with h0 | h0
  · have hk : ∀ i ∈ s, k i = 0 := sum_eq_zero_iff.mp h0
    have hm0 : ∀ i ∈ s, m i = 0 := sum_eq_zero_iff.mp (hm.trans h0)
    have heq : ∀ i ∈ s, m i = k i := fun i hi => by rw [hk i hi, hm0 i hi]
    rw [Nat.multinomial_congr heq, prod_congr rfl fun i hi => by rw [heq i hi]]
  · rw [multinomial_mul_prod_div_pow_eq s k m h0 hm, multinomial_mul_prod_div_pow_eq s k k h0 rfl]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_)
      (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.pow_mul_factorial_le_pow_self_mul_factorial (k i) (m i)

/-- The multinomial theorem for `p = k / M`: the probabilities `multinomial(m) ∏ p_i^{m_i}` of
the types `m` with total `M` sum to `(∑ p_i)^M = 1`. -/
theorem sum_multinomial_mul_prod_pow_eq_one (s : Finset ι) (k : ι → ℕ) :
    ∑ m ∈ s.piAntidiag (∑ j ∈ s, k j),
      (Nat.multinomial s m : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ m i = 1 := by
  rw [← sum_pow_eq_sum_piAntidiag]
  rcases eq_or_ne (∑ j ∈ s, k j) 0 with h0 | h0
  · rw [h0, pow_zero]
  · simp_rw [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
    rw [mul_inv_cancel₀ (by exact_mod_cast h0), one_pow]

omit [DecidableEq ι] in
/-- Each factor `(k_i / M)^{k_i}` with `i ∈ s` is positive (it is `1` when `k_i = 0`). -/
theorem div_sum_pow_pos (s : Finset ι) (k : ι → ℕ) {i : ι} (hi : i ∈ s) :
    0 < ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i := by
  rcases Nat.eq_zero_or_pos (k i) with h | h
  · simp [h]
  · have : k i ≤ ∑ j ∈ s, k j := single_le_sum (fun _ _ => Nat.zero_le _) hi
    have : (0 : ℝ) < (∑ j ∈ s, k j : ℕ) := by exact_mod_cast h.trans_le this
    positivity

omit [DecidableEq ι] in
/-- `ln ∏ (k_i / M)^{k_i} = -M H(k / M)`: the probability of the type `k` under `p = k / M`, for
one sequence, is `exp(-M H)`. -/
theorem log_prod_div_pow_eq_neg_mul_entropy (s : Finset ι) (k : ι → ℕ) :
    Real.log (∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i) =
      -((∑ i ∈ s, k i : ℕ) * ∑ i ∈ s, negMulLog ((k i : ℝ) / (∑ j ∈ s, k j : ℕ))) := by
  have hkM : ∀ i ∈ s, ((∑ j ∈ s, k j : ℕ) : ℝ) * (k i / (∑ j ∈ s, k j : ℕ)) = k i := by
    intro i hi
    rcases eq_or_ne (∑ j ∈ s, k j) 0 with h0 | h0
    · have : k i = 0 := sum_eq_zero_iff.mp h0 i hi
      simp [this, h0]
    · have : ((∑ j ∈ s, k j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0
      field_simp
  rw [Real.log_prod fun i hi => (div_sum_pow_pos s k hi).ne', mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Real.log_pow, negMulLog]
  calc (k i : ℝ) * log (k i / (∑ j ∈ s, k j : ℕ))
      = ((∑ j ∈ s, k j : ℕ) * (k i / (∑ j ∈ s, k j : ℕ))) * log (k i / (∑ j ∈ s, k j : ℕ)) := by
        rw [hkM i hi]
    _ = _ := by ring

/-- The upper bound of the method of types: `ln (M! / ∏ k_i!) ≤ M H(k / M)`. -/
theorem log_multinomial_le_mul_entropy (s : Finset ι) (k : ι → ℕ) :
    Real.log (Nat.multinomial s k) ≤
      (∑ i ∈ s, k i : ℕ) * ∑ i ∈ s, negMulLog ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) := by
  have hP : 0 < ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i :=
    prod_pos fun i hi => div_sum_pow_pos s k hi
  have hmpos : (0 : ℝ) < Nat.multinomial s k := by exact_mod_cast Nat.multinomial_pos s k
  let k' : ι → ℕ := fun i => if i ∈ s then k i else 0
  have hk'eq : ∀ i ∈ s, k' i = k i := fun i hi => by simp [k', hi]
  have hk' : k' ∈ s.piAntidiag (∑ j ∈ s, k j) := by
    rw [mem_piAntidiag]
    refine ⟨sum_congr rfl hk'eq, fun i hi => ?_⟩
    by_contra h
    exact hi (by simp [k', h])
  have hle : (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i ≤ 1 := by
    rw [← sum_multinomial_mul_prod_pow_eq_one s k]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun m _ => by positivity) hk')
    congr 1
    · exact_mod_cast (Nat.multinomial_congr hk'eq).symm
    · exact prod_congr rfl fun i hi => by rw [hk'eq i hi]
  have := Real.log_le_log (mul_pos hmpos hP) hle
  rw [Real.log_mul hmpos.ne' hP.ne', Real.log_one, log_prod_div_pow_eq_neg_mul_entropy] at this
  linarith

/-- The lower bound of the method of types:
`M H(k / M) ≤ ln (M! / ∏ k_i!) + ln ((#s, M))`. -/
theorem mul_entropy_le_log_multinomial_add (s : Finset ι) (k : ι → ℕ) :
    (∑ i ∈ s, k i : ℕ) * ∑ i ∈ s, negMulLog ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ≤
      Real.log (Nat.multinomial s k) + Real.log ((#s).multichoose (∑ i ∈ s, k i)) := by
  have hP : 0 < ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i :=
    prod_pos fun i hi => div_sum_pow_pos s k hi
  have hmpos : (0 : ℝ) < Nat.multinomial s k := by exact_mod_cast Nat.multinomial_pos s k
  have hge : (1 : ℝ) ≤ ((#s).multichoose (∑ i ∈ s, k i) : ℕ) *
      ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i) := by
    calc (1 : ℝ) = ∑ m ∈ s.piAntidiag (∑ j ∈ s, k j),
          (Nat.multinomial s m : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ m i :=
          (sum_multinomial_mul_prod_pow_eq_one s k).symm
      _ ≤ #(s.piAntidiag (∑ j ∈ s, k j)) •
          ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((k i : ℝ) / (∑ j ∈ s, k j : ℕ)) ^ k i) :=
          sum_le_card_nsmul _ _ _ fun m hm =>
            multinomial_mul_prod_pow_le s k m (mem_piAntidiag.mp hm).1
      _ = _ := by rw [card_piAntidiag_nat_eq_multichoose, nsmul_eq_mul]
  have hC : (0 : ℝ) < ((#s).multichoose (∑ i ∈ s, k i) : ℕ) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h, zero_mul] at hge
    linarith
  have := Real.log_le_log one_pos hge
  rw [Real.log_one, Real.log_mul hC.ne' (mul_pos hmpos hP).ne', Real.log_mul hmpos.ne' hP.ne',
    log_prod_div_pow_eq_neg_mul_entropy] at this
  linarith

end Finset

namespace Nat

/-- The binomial coefficient and the binary entropy:
`ln C(M, m) ≤ M H_b(m / M) ≤ ln C(M, m) + ln(M + 1)` for `m ≤ M`. -/
theorem log_choose_le_mul_binEntropy {M m : ℕ} (h : m ≤ M) :
    Real.log (M.choose m) ≤ M * binEntropy (m / M) ∧
      (M : ℝ) * binEntropy (m / M) ≤ Real.log (M.choose m) + Real.log (M + 1) := by
  have hsum : ∑ i : Fin 2, ![m, M - m] i = M := by simp [Fin.sum_univ_two]; omega
  have hmult : Nat.multinomial Finset.univ ![m, M - m] = M.choose m := by
    rw [Nat.multinomial_univ_two, Nat.add_sub_cancel' h, Nat.choose_eq_factorial_div_factorial h]
  have hent : (∑ i : Fin 2, negMulLog ((![m, M - m] i : ℝ) / (∑ j : Fin 2, ![m, M - m] j : ℕ))) =
      binEntropy (m / M) := by
    rw [hsum, Fin.sum_univ_two, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases eq_or_ne M 0 with h0 | h0
    · obtain rfl : m = 0 := by omega
      subst h0
      simp
    · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [Nat.cast_sub h, sub_div, div_self this]
  have h1 := Finset.log_multinomial_le_mul_entropy (Finset.univ : Finset (Fin 2)) ![m, M - m]
  have h2 := Finset.mul_entropy_le_log_multinomial_add (Finset.univ : Finset (Fin 2)) ![m, M - m]
  rw [hent, hsum, hmult] at h1 h2
  rw [Finset.card_univ, Fintype.card_fin, Nat.multichoose_two] at h2
  push_cast at h2
  exact ⟨h1, h2⟩

end Nat

end
