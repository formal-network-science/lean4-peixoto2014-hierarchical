module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # The entropy of the Poisson law

For `r ≥ 0`, with `p_k = e^{-r} r^k / k!`, the series `∑_k p_k ln k!` converges and the entropy
is `-∑_k p_k ln p_k = r - r ln r + ∑_k p_k ln k!` (`hasSum_negMulLog_poisson`); it is positive
for `r > 0` (`poisson_entropy_pos`). -/

@[expose] public section

namespace Real

/-- The Poisson weights `e^{-r} r^k / k!` sum to one: they are `e^{-r}` times the exponential
series of `r`. -/
theorem hasSum_poisson (r : ℝ) : HasSum (fun k : ℕ => exp (-r) * r ^ k / k.factorial) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r)) using 1
  · simp_rw [mul_div_assoc]
  · simp [← exp_eq_exp_ℝ, ← exp_add]

/-- The Poisson law has mean `r`: `∑_k k e^{-r} r^k / k! = r`, since
`(k + 1) p_{k + 1} = r p_k`. -/
theorem hasSum_mul_poisson (r : ℝ) :
    HasSum (fun k : ℕ => k * (exp (-r) * r ^ k / k.factorial)) r := by
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_poisson r).mul_left r using 1
  · funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

/-- The series `∑_k p_k ln k!` of the Poisson law converges. -/
theorem summable_poisson_mul_log_factorial (r : ℝ) (hr : 0 ≤ r) :
    Summable fun k : ℕ => exp (-r) * r ^ k / k.factorial * log k.factorial := by
  have hlog : ∀ k : ℕ, 0 ≤ log k.factorial := fun k =>
    log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hlog k)) (fun k => ?_)
    ((Real.summable_pow_div_factorial (4 * r)).mul_left (exp (-r)))
  have h1 : log k.factorial ≤ (k : ℝ) * k := by
    calc log k.factorial ≤ log ((k : ℝ) ^ k) :=
          log_le_log (by exact_mod_cast Nat.factorial_pos k)
            (by exact_mod_cast Nat.factorial_le_pow k)
      _ = k * log k := log_pow k k
      _ ≤ k * k := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
  have h2 : (k : ℝ) * k ≤ 4 ^ k := by
    have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (k : ℝ) * k ≤ 2 ^ k * 2 ^ k := mul_le_mul this this (Nat.cast_nonneg k) (by positivity)
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  calc exp (-r) * r ^ k / k.factorial * log k.factorial
      ≤ exp (-r) * r ^ k / k.factorial * 4 ^ k :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = exp (-r) * ((4 * r) ^ k / k.factorial) := by rw [mul_pow]; ring

/-- The entropy of the Poisson law with mean `r ≥ 0`. -/
theorem hasSum_negMulLog_poisson (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun k : ℕ => negMulLog (exp (-r) * r ^ k / k.factorial))
      (r - r * log r + ∑' k : ℕ, exp (-r) * r ^ k / k.factorial * log k.factorial) := by
  rcases hr.eq_or_lt with rfl | hr'
  · have h1 : (fun k : ℕ => negMulLog (exp (-0) * 0 ^ k / k.factorial)) = 0 := by
      funext k; rcases k with _ | k <;> simp
    have h2 : (fun k : ℕ => exp (-0) * 0 ^ k / k.factorial * log k.factorial) = 0 := by
      funext k; rcases k with _ | k <;> simp
    rw [h1, h2, Pi.zero_def, tsum_zero, zero_mul, sub_zero, add_zero]
    exact hasSum_zero
  · have hsum := (((hasSum_poisson r).mul_left r).sub
      ((hasSum_mul_poisson r).mul_left (log r))).add
        (summable_poisson_mul_log_factorial r hr).hasSum
    convert hsum using 1
    · funext k
      have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      rw [negMulLog, log_div (by positivity) hf, log_mul (exp_pos _).ne' (by positivity), log_exp,
        log_pow]
      ring
    · ring

/-- The entropy of the Poisson law with mean `r > 0` is positive: every term `-p_k ln p_k` is
nonnegative, and the term `k = 0`, with `p_0 = e^{-r} ∈ (0, 1)`, is positive. -/
theorem poisson_entropy_pos (r : ℝ) (hr : 0 < r) :
    0 < ∑' k : ℕ, negMulLog (exp (-r) * r ^ k / k.factorial) := by
  have hp : ∀ k : ℕ, 0 ≤ exp (-r) * r ^ k / k.factorial := fun k => by positivity
  have hp1 : ∀ k : ℕ, exp (-r) * r ^ k / k.factorial ≤ 1 := fun k =>
    le_hasSum (hasSum_poisson r) k fun j _ => hp j
  refine (hasSum_negMulLog_poisson r hr.le).summable.tsum_pos
    (fun k => negMulLog_nonneg (hp k) (hp1 k)) 0 ?_
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [negMulLog_eq_neg]
  exact neg_pos.mpr (mul_log_neg (exp_pos _) (exp_lt_one_iff.mpr (by linarith)))

end Real

end
