module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Basic

/-! # Bounds on logarithms of factorials and of multiset coefficients

* `n ln n - n + (ln n)/2 + ln(2π)/2 ≤ ln n! ≤ n ln n - n + (ln n)/2 + 1` for `n ≥ 1`
  (`Real.log_factorial_bounds`), from Stirling's formula: the lower bound is Mathlib's, the upper
  bound holds because Stirling's sequence `n! / (√(2n) (n/e)^n)` decreases from its value `e/√2`
  at `n = 1`;
* `((K, m)) = ∏_{j=1}^{K-1} (m + j) / j`, so
  `(K - 1) ln(m + 1) - ln (K - 1)! ≤ ln ((K, m)) ≤ (K - 1) ln(m + K) - ln (K - 1)!` for `K ≥ 1`
  (`Real.log_multichoose_bounds`), and `ln ((B, M)) ≤ (B - 1) ln(M + 1)`
  (`Real.log_multichoose_le`). -/

@[expose] public section

namespace Nat

/-- `(K - 1)! ((K, m)) = (m + 1)(m + 2) ⋯ (m + K - 1)`, written with `K = L + 1`: the multiset
coefficient `((L + 1, m)) = C(m + L, L)` times `L!` is the rising factorial of `m + 1`. -/
theorem factorial_mul_multichoose_succ (L m : ℕ) :
    L.factorial * (L + 1).multichoose m = (m + 1).ascFactorial L := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.multichoose_eq,
    show L + 1 + m - 1 = m + L by omega, Nat.choose_symm_add]

/-- `((B, M)) ≤ (M + 1)^(B - 1)`: each factor `(M + j) / j` of `((B, M))` is at most `M + 1`. -/
theorem multichoose_le_pow (B M : ℕ) : B.multichoose M ≤ (M + 1) ^ (B - 1) := by
  rcases B with _ | L
  · rcases M with _ | M
    · simp
    · simp [Nat.multichoose_zero_succ]
  · have h := Nat.ascFactorial_le_factorial_mul_pow (M + 1) L
    rw [← factorial_mul_multichoose_succ] at h
    simpa using Nat.le_of_mul_le_mul_left h L.factorial_pos

end Nat

namespace Real

/-- Stirling's bounds: `n ln n - n + (ln n)/2 + ln(2π)/2 ≤ ln n! ≤ n ln n - n + (ln n)/2 + 1`
for `n ≥ 1`. -/
theorem log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n + log n / 2 + log (2 * π) / 2 ≤ log n.factorial ∧
      log n.factorial ≤ n * log n - n + log n / 2 + 1 := by
  refine ⟨Stirling.le_log_factorial_stirling (by omega), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have h2 := Real.log_le_log (Stirling.stirlingSeq'_pos m) h1
  have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num),
    log_mul (by norm_num) hn'.ne', log_div hn'.ne' (exp_pos 1).ne', log_exp] at h2
  linarith

/-- `(K - 1) ln(m + 1) - ln (K - 1)! ≤ ln ((K, m)) ≤ (K - 1) ln(m + K) - ln (K - 1)!`. -/
theorem log_multichoose_bounds (K m : ℕ) (hK : 1 ≤ K) :
    ((K - 1 : ℕ) : ℝ) * log (m + 1) - log (K - 1).factorial ≤ log (K.multichoose m) ∧
      log (K.multichoose m) ≤ ((K - 1 : ℕ) : ℝ) * log (m + K) - log (K - 1).factorial := by
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hfac : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  have hC : (0 : ℝ) < (L + 1).multichoose m := by
    have h2 : 0 < L.factorial * (L + 1).multichoose m :=
      Nat.factorial_mul_multichoose_succ L m ▸ Nat.ascFactorial_pos m L
    exact_mod_cast Nat.pos_of_mul_pos_left h2
  have heq : ((L.factorial : ℕ) : ℝ) * ((L + 1).multichoose m : ℕ) =
      ((m + 1).ascFactorial L : ℕ) := by
    exact_mod_cast Nat.factorial_mul_multichoose_succ L m
  have hlog : log L.factorial + log ((L + 1).multichoose m) =
      log ((m + 1).ascFactorial L) := by
    rw [← log_mul hfac.ne' hC.ne', heq]
  have hlo : ((m + 1) ^ L : ℝ) ≤ (m + 1).ascFactorial L := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (m + 1) L
  have hhi : ((m + 1).ascFactorial L : ℝ) ≤ ((m : ℝ) + (L + 1 : ℕ)) ^ L := by
    have h3 : (m + L) ^ L ≤ (m + (L + 1)) ^ L := Nat.pow_le_pow_left (by omega) L
    exact_mod_cast (Nat.ascFactorial_le_pow_add m L).trans h3
  have hpos : (0 : ℝ) < (m + 1) ^ L := by positivity
  constructor
  · have := log_le_log hpos hlo
    rw [log_pow] at this
    linarith
  · have := log_le_log (hpos.trans_le hlo) hhi
    rw [log_pow] at this
    linarith

/-- `ln ((B, M)) ≤ (B - 1) ln(M + 1)`. -/
theorem log_multichoose_le (B M : ℕ) :
    log (B.multichoose M) ≤ ((B - 1 : ℕ) : ℝ) * log (M + 1) := by
  rcases (B.multichoose M).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]))
  · rw [← log_pow]
    apply log_le_log (by exact_mod_cast h)
    exact_mod_cast Nat.multichoose_le_pow B M

end Real

end
