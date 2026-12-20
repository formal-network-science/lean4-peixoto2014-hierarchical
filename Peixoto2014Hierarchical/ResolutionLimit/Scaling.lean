module

public import Peixoto2014Hierarchical.ModelSelection
public import Peixoto2014Hierarchical.Basic.Analysis.SpecialFunctions.LogFactorial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section II.B.1: the number of detectable blocks, Eqs. (11) and (12)

For a regular hierarchy with branching ratio `σ`, `B_l = σ^{L-l}`, over the maximally modular
network (isolated blocks of equal size), the paper approximates the nested description length by
Eq. (11), `Σ ≃ ((σ, 2)) B/(σ - 1) ln E + (σ/2) B ln B + N ln B - E ln min(B, B_true)`, and
concludes, Eq. (12), that the `B` minimizing it with `B_true = B` scales as `N / ln N`.

* For Eq. (11) as printed, with `E = <k> N / 2` and `<k> > 2`, every minimizer satisfies
  `B* ln N / N → (<k>/2 - 1)(σ - 1)/σ^2` (`printedDL_minimizer_tendsto`).
* Eq. (11) is not the expansion of the exact model description length of the regular hierarchy:
  that is `N ln B + ((σ + 2)/2) B ln E + (1/2) B ln N + ((3 - σ^2)/(2(σ - 1))) B ln B`, up to
  `O(B + (L + 1) ln(N + E + 1))` (`regularModelDL_expansion`), whose coefficients differ from
  the paper's at the order `B ln N` that fixes `B*`.
  The printed model terms exceed the exact ones by `σ B ln B + o(B ln B)`
  (`printedDL_sub_regularModelDL_tendsto`).
* Eq. (12) holds for the exact model description length all the same: the number of blocks
  minimizing it minus `E ln B`, over the regular hierarchies of `N = n₀ σ^J` nodes and
  `E = e₀ σ^J` edges with `e₀ > n₀` (average degree above `2`), is between two positive multiples
  of `N / ln N` for large `J` (`regular_minimizer_theta`). -/

@[expose] public section

namespace Peixoto2014Hierarchical

open Finset Hierarchy Filter Topology

/-! ### Eq. (11) as printed -/

/-- Eq. (11) as printed, as a function of `B`: `a B + (σ/2) B ln B + (N - E) ln B` with
`a = ((σ, 2))/(σ - 1) ln E`. -/
theorem scaling_printedDL_eq (σ N E : ℝ) :
    printedDL σ N E = fun B => σ * (σ + 1) / 2 / (σ - 1) * Real.log E * B +
      σ / 2 * (B * Real.log B) + (N - E) * Real.log B := by
  funext B; unfold printedDL; ring

/-- Eq. (11) as printed tends to `+∞` as `B → 0+` when `E > N`. -/
theorem scaling_printedDL_tendsto_zero (σ N E : ℝ) (hNE : N < E) :
    Tendsto (printedDL σ N E) (𝓝[>] 0) atTop := by
  rw [scaling_printedDL_eq]
  have h1 : Tendsto (fun B : ℝ => σ * (σ + 1) / 2 / (σ - 1) * Real.log E * B +
      σ / 2 * (B * Real.log B)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun B : ℝ => σ * (σ + 1) / 2 / (σ - 1) * Real.log E * B +
        σ / 2 * (B * Real.log B)) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_mul_log)
    have := hc.tendsto 0
    simp only [mul_zero, Real.log_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun B : ℝ => (N - E) * Real.log B) (𝓝[>] 0) atTop :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by linarith)
  exact tendsto_atTop_add_left_of_le' _ (-1)
    ((h1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono (fun _ h => h.le)) h2

/-- Eq. (11) as printed tends to `+∞` as `B → ∞` when `σ > 0`. -/
theorem scaling_printedDL_tendsto_atTop (σ N E : ℝ) (hσ : 0 < σ) (hNE : N < E) :
    Tendsto (printedDL σ N E) atTop atTop := by
  rw [scaling_printedDL_eq]
  set A := σ * (σ + 1) / 2 / (σ - 1) * Real.log E
  have hlow : ∀ᶠ B : ℝ in atTop, B * (A + (N - E) + σ / 2 * Real.log B) - (N - E) ≤
      A * B + σ / 2 * (B * Real.log B) + (N - E) * Real.log B := by
    filter_upwards [eventually_ge_atTop 1] with B hB
    have : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have : (N - E) * (B - 1) ≤ (N - E) * Real.log B :=
      mul_le_mul_of_nonpos_left this (by linarith)
    nlinarith
  refine tendsto_atTop_mono' atTop hlow ?_
  have h3 : Tendsto (fun B : ℝ => A + (N - E) + σ / 2 * Real.log B) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.const_mul_atTop (by linarith))
  have h4 := tendsto_id.atTop_mul_atTop₀ h3
  refine (tendsto_atTop_add_const_right _ (-(N - E)) h4).congr (fun B => ?_)
  simp [sub_eq_add_neg]

/-- For `N > 0` and `<k> > 2`, Eq. (11) as a function of `B > 0` has a minimizer. -/
theorem printedDL_exists_isMinOn (σ k N : ℝ) (hσ : 2 ≤ σ) (hk : 2 < k) (hN : 0 < N) :
    ∃ B, 0 < B ∧ IsMinOn (printedDL σ N (k * N / 2)) (Set.Ioi 0) B := by
  set f := printedDL σ N (k * N / 2) with hf
  have hNE : N < k * N / 2 := by nlinarith
  have h0 := (scaling_printedDL_tendsto_zero σ N (k * N / 2) hNE).eventually
    (eventually_gt_atTop (f 1))
  have hinf := (scaling_printedDL_tendsto_atTop σ N (k * N / 2) (by linarith) hNE).eventually
    (eventually_gt_atTop (f 1))
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h0
  obtain ⟨R, hR⟩ := eventually_atTop.1 hinf
  have hε0 : (0 : ℝ) < ε := hε
  set lo := min (ε / 2) 1 with hlo
  set hi := max R 1 with hhi
  have hlo0 : 0 < lo := lt_min (by linarith) one_pos
  have hcont : ContinuousOn f (Set.Icc lo hi) := by
    rw [hf, scaling_printedDL_eq]
    have hlog : ContinuousOn Real.log (Set.Icc lo hi) :=
      Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hlo0 hx.1).ne')
    exact ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (continuousOn_id.mul hlog))).add (continuousOn_const.mul hlog)
  obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, min_le_right _ _, le_max_right _ _⟩ hcont
  refine ⟨x, lt_of_lt_of_le hlo0 hx.1, fun B hB => ?_⟩
  have h1 : f x ≤ f 1 := hxmin ⟨min_le_right _ _, le_max_right _ _⟩
  show f x ≤ f B
  by_cases hBlo : B < lo
  · have : B ∈ Set.Ioo 0 ε := ⟨hB, by
      have := min_le_left (ε / 2) 1; linarith⟩
    exact h1.trans (hεs this).le
  by_cases hBhi : hi < B
  · exact h1.trans (hR B (by have := le_max_left R 1; linarith)).le
  exact hxmin ⟨not_lt.1 hBlo, not_lt.1 hBhi⟩


/-- The derivative of Eq. (11) as printed in `B > 0`. -/
theorem scaling_printedDL_hasDerivAt (σ N E u : ℝ) (hu : 0 < u) :
    HasDerivAt (printedDL σ N E) (σ * (σ + 1) / 2 / (σ - 1) * Real.log E +
      σ / 2 * (Real.log u + 1) + (N - E) * u⁻¹) u := by
  rw [scaling_printedDL_eq]
  have h1 : HasDerivAt (fun B : ℝ => σ * (σ + 1) / 2 / (σ - 1) * Real.log E * B)
      (σ * (σ + 1) / 2 / (σ - 1) * Real.log E) u := by
    simpa using (hasDerivAt_id u).const_mul (σ * (σ + 1) / 2 / (σ - 1) * Real.log E)
  have h2 : HasDerivAt (fun B : ℝ => σ / 2 * (B * Real.log B)) (σ / 2 * (Real.log u + 1)) u :=
    (Real.hasDerivAt_mul_log hu.ne').const_mul (σ / 2)
  have h3 : HasDerivAt (fun B : ℝ => (N - E) * Real.log B) ((N - E) * u⁻¹) u :=
    (Real.hasDerivAt_log hu.ne').const_mul (N - E)
  exact (h1.add h2).add h3

/-- The critical point equation of a minimizer of Eq. (11) as printed over `B > 0`. -/
theorem scaling_printedDL_critical (σ N E u : ℝ) (hu : 0 < u)
    (hmin : IsMinOn (printedDL σ N E) (Set.Ioi 0) u) :
    σ * (σ + 1) / 2 / (σ - 1) * Real.log E + σ / 2 * (Real.log u + 1) + (N - E) * u⁻¹ = 0 :=
  (hmin.isLocalMin (Ioi_mem_nhds hu)).hasDerivAt_eq_zero (scaling_printedDL_hasDerivAt σ N E u hu)

/-- The asymptotics of the solutions `u_N` of `c ln(K N) + b ln u + b = κ N / u`: first
`u_N > √N` for large `N`, then `ln u_N ≤ ln N + O(1)`, then `u_N ≥ κ N / (C ln N)`, so
`ln u_N / ln N → 1` and `u_N ln N / N → κ / (c + b)`. -/
theorem scaling_tendsto_of_critical (c b κ K : ℝ) (hc : 0 < c) (hb : 0 < b) (hκ : 0 < κ)
    (hK : 1 < K) (u : ℕ → ℝ) (hu : ∀ N, 0 < u N)
    (hcrit : ∀ N : ℕ, 0 < N → c * Real.log (K * N) + b * Real.log (u N) + b = κ * N / u N) :
    Tendsto (fun N : ℕ => u N * Real.log N / N) atTop (𝓝 (κ / (c + b))) := by
  have hℓ : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hlogKN : ∀ N : ℕ, 0 < N → Real.log (K * N) = Real.log K + Real.log N := fun N hN =>
    Real.log_mul (by linarith) (by positivity)
  -- (i) `u_N > √N` for large `N`
  have hi : ∀ᶠ N : ℕ in atTop, Real.sqrt N < u N := by
    have hε : 0 < κ / (2 * (c + b / 2)) := by positivity
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hε
    have ho' := tendsto_natCast_atTop_atTop.eventually ho
    have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hbig := hsq.eventually_gt_atTop (2 * (c * Real.log K + b) / κ)
    filter_upwards [ho', hbig, eventually_ge_atTop 1] with N h1 h2 h3
    by_contra hle
    push Not at hle
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast h3
    have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
    have hlogu : Real.log (u N) ≤ Real.log N / 2 := by
      calc Real.log (u N) ≤ Real.log (Real.sqrt N) := Real.log_le_log (hu N) hle
        _ = Real.log N / 2 := Real.log_sqrt (by positivity)
    have hD : κ * Real.sqrt N ≤ κ * N / u N := by
      rw [le_div_iff₀ (hu N)]
      calc κ * Real.sqrt N * u N ≤ κ * Real.sqrt N * Real.sqrt N :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = κ * N := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [← hcrit N (by omega), hlogKN N (by omega)] at hD
    have hlogN : Real.log N ≤ κ / (2 * (c + b / 2)) * Real.sqrt N := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.sqrt_eq_rpow] at h1
      exact (le_abs_self _).trans h1
    have e1 : (c + b / 2) * Real.log N ≤ κ * Real.sqrt N / 2 := by
      calc (c + b / 2) * Real.log N ≤ (c + b / 2) * (κ / (2 * (c + b / 2)) * Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hlogN (by positivity)
        _ = κ * Real.sqrt N / 2 := by field_simp
    have e2 : c * Real.log K + b < κ * Real.sqrt N / 2 := by
      rw [div_lt_iff₀ hκ] at h2; linarith
    have e3 := mul_le_mul_of_nonneg_left hlogu hb.le
    linarith
  -- (ii) `ln u_N ≤ ln N + O(1)`
  set K₁ := Real.log κ - Real.log (c * Real.log K) with hK₁
  have hii : ∀ᶠ N : ℕ in atTop, Real.log (u N) ≤ Real.log N + K₁ := by
    filter_upwards [hi, eventually_ge_atTop 1] with N h1 h2
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast h2
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN
    have hlogu0 : 0 ≤ Real.log (u N) := by
      have := Real.log_le_log (Real.sqrt_pos.2 (by linarith)) h1.le
      rw [Real.log_sqrt (by positivity)] at this
      linarith
    have hc' : c * Real.log K ≤ κ * N / u N := by
      rw [← hcrit N (by omega), hlogKN N (by omega)]
      nlinarith [mul_nonneg hc.le hlogN0, mul_nonneg hb.le hlogu0]
    have hu' : u N ≤ κ * N / (c * Real.log K) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (hu N)] at hc'
      linarith
    have := Real.log_le_log (hu N) hu'
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  -- (iii) feeding back: `u_N ≥ κ N / (C ln N)`
  set K₀ := c * Real.log K + b * K₁ + b with hK₀
  set C' := c + b + |K₀| with hC'
  have hC'0 : 0 < C' := by positivity
  have hiii : ∀ᶠ N : ℕ in atTop, Real.log N + (Real.log κ - Real.log C') -
      Real.log (Real.log N) ≤ Real.log (u N) := by
    filter_upwards [hii, hℓ.eventually_ge_atTop 1, eventually_ge_atTop 1] with N h1 h2 h3
    have hD : κ * N / u N ≤ C' * Real.log N := by
      rw [← hcrit N (by omega), hlogKN N (by omega)]
      have e1 := mul_le_mul_of_nonneg_left h1 hb.le
      have e2 : K₀ ≤ |K₀| * Real.log N :=
        (le_abs_self K₀).trans (le_mul_of_one_le_right (abs_nonneg _) h2)
      rw [hC']
      linarith
    have hN : (0 : ℝ) < N := by exact_mod_cast h3
    have hl : κ * N / (C' * Real.log N) ≤ u N := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (hu N)] at hD
      linarith
    have := Real.log_le_log (by positivity) hl
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  -- (iv) `ln u_N / ln N → 1`
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) := hℓ.inv_tendsto_atTop
  have hratio : Tendsto (fun N : ℕ => Real.log (u N) / Real.log N) atTop (𝓝 1) := by
    have hll : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hℓ
      simpa [Function.comp_def] using this
    have hup : Tendsto (fun N : ℕ => 1 + K₁ * (Real.log N)⁻¹) atTop (𝓝 1) := by
      simpa using (hinv.const_mul K₁).const_add 1
    have hlo : Tendsto (fun N : ℕ => 1 + (Real.log κ - Real.log C') * (Real.log N)⁻¹ -
        Real.log (Real.log N) / Real.log N) atTop (𝓝 1) := by
      simpa using ((hinv.const_mul (Real.log κ - Real.log C')).const_add 1).sub hll
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [hiii, hℓ.eventually_gt_atTop 0] with N h1 h2
      rw [le_div_iff₀ h2]
      have : (1 + (Real.log κ - Real.log C') * (Real.log N)⁻¹ -
          Real.log (Real.log N) / Real.log N) * Real.log N =
          Real.log N + (Real.log κ - Real.log C') - Real.log (Real.log N) := by
        field_simp
      linarith
    · filter_upwards [hii, hℓ.eventually_gt_atTop 0] with N h1 h2
      rw [div_le_iff₀ h2]
      have : (1 + K₁ * (Real.log N)⁻¹) * Real.log N = Real.log N + K₁ := by
        field_simp
      linarith
  -- (v) the limit
  have hD : Tendsto (fun N : ℕ => (c * Real.log (K * N) + b * Real.log (u N) + b) / Real.log N)
      atTop (𝓝 (c + b)) := by
    have h := ((((hinv.const_mul (Real.log K)).add_const 1).const_mul c).add
      (hratio.const_mul b)).add (hinv.const_mul b)
    simp only [mul_zero, zero_add, mul_one, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hℓ.eventually_gt_atTop 0, eventually_ge_atTop 1] with N h1 h2
    rw [hlogKN N (by omega)]
    field_simp
  have hfin := (tendsto_const_nhds (x := κ)).div hD (by positivity : c + b ≠ 0)
  refine hfin.congr' ?_
  filter_upwards [hℓ.eventually_gt_atTop 0, eventually_ge_atTop 1] with N h1 h2
  have hN : (0 : ℝ) < N := by exact_mod_cast h2
  simp only [Pi.div_apply]
  rw [hcrit N (by omega)]
  have := hu N
  field_simp

/-- **Eq. (12)** (`peixoto2014-hierarchical:eq:bstar`) for Eq. (11) as printed: "if one finds
the value of `B*` which minimizes the nested description length, one obtains the scaling
`B* ∝ N / ln N`": with `E = <k> N / 2` and `<k> > 2`, every choice of minimizers satisfies
`B* ln N / N → (<k>/2 - 1)(σ - 1)/σ^2`. -/
theorem printedDL_minimizer_tendsto (σ k : ℝ) (hσ : 2 ≤ σ) (hk : 2 < k) (Bstar : ℕ → ℝ)
    (hpos : ∀ N, 0 < Bstar N)
    (hmin : ∀ N : ℕ, 0 < N → IsMinOn (printedDL σ N (k * N / 2)) (Set.Ioi 0) (Bstar N)) :
    Tendsto (fun N : ℕ => Bstar N * Real.log N / N) atTop
      (𝓝 ((k / 2 - 1) * (σ - 1) / σ ^ 2)) := by
  have hσ1 : (0 : ℝ) < σ - 1 := by linarith
  have h := scaling_tendsto_of_critical (σ * (σ + 1) / 2 / (σ - 1)) (σ / 2) (k / 2 - 1) (k / 2)
    (by positivity) (by positivity) (by linarith) (by linarith) Bstar hpos (fun N hN => by
      have hc := scaling_printedDL_critical σ N (k * N / 2) (Bstar N) (hpos N) (hmin N hN)
      have hb := hpos N
      rw [show k / 2 * (N : ℝ) = k * N / 2 by ring]
      field_simp
      field_simp at hc
      linarith)
  convert h using 2
  field_simp
  ring

/-! ### The exact model description length of the regular hierarchy -/

/-- `regularModelDL` is the model description length of the regular hierarchy over any simple
graph whose lowest-level block matrix is that of isolated blocks. -/
theorem modelDL_regularHierarchy {σ L n q : ℕ} (G : SimpleGraph (Fin (σ ^ L * n)))
    [DecidableRel G.Adj]
    (hG : blockMatrix (G.adjMatrix ℕ) (regularLowest σ L n) = isolatedBlocks (σ ^ L) q) :
    modelDL (G.adjMatrix ℕ) (regularHierarchy σ L n) = regularModelDL σ L n q := by
  show upperEntropy (regularAbove σ L) (blockMatrix (G.adjMatrix ℕ) (regularLowest σ L n)) +
    partitionTerms (regularHierarchy σ L n) = _
  rw [hG]
  rfl

/-- Every hierarchy `level (σ^L) f (regularAbove σ L)` is complete: its top level has
`σ^0 = 1` block. -/
theorem scaling_complete_level (σ L : ℕ) {m : ℕ} (f : Fin m → Fin (σ ^ L)) :
    (level (σ ^ L) f (regularAbove σ L)).Complete := by
  induction L generalizing m with
  | zero => show σ ^ 0 = 1; simp
  | succ L ih => exact ih _

/-- The regular hierarchy is complete (`B_L = 1`). -/
theorem regularHierarchy_complete (σ L n : ℕ) : (regularHierarchy σ L n).Complete :=
  scaling_complete_level σ L _

/-! ### The exact value as a sum over the levels -/

/-- Grouping `B n` consecutive nodes by `i ↦ i / n` gives `B` blocks of `n` nodes each. -/
theorem scaling_blockSizes_div {B n : ℕ} (g : Fin (B * n) → Fin B)
    (hg : ∀ i, (g i).val = i.val / n) (r : Fin B) : blockSizes g r = n := by
  have hg' : g = Fin.divNat := funext fun i => Fin.ext (by rw [hg]; rfl)
  subst hg'
  unfold blockSizes
  rw [Finset.card_equiv finProdFinEquiv.symm (t := univ.filter fun p : Fin B × Fin n => p.1 = r)]
  · rw [show (univ.filter fun p : Fin B × Fin n => p.1 = r) = {r} ×ˢ univ by
      ext ⟨a, b⟩; simp [eq_comm]]
    simp
  · intro i; simp [finProdFinEquiv_symm_apply]

/-- Grouping `B n` isolated blocks of `q` edges by `i ↦ i / n` gives `B` isolated blocks of
`n q` edges each. -/
theorem scaling_blockMatrix_isolated {B n q : ℕ} (g : Fin (B * n) → Fin B)
    (hg : ∀ i, (g i).val = i.val / n) :
    blockMatrix (isolatedBlocks (B * n) q) g = isolatedBlocks B (n * q) := by
  ext r s
  unfold blockMatrix isolatedBlocks
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_congr rfl (g := fun _ => 2 * q)
      (fun x hx => by rw [ite_eq_left (Finset.mem_filter.1 hx).2]), Finset.sum_const, smul_eq_mul,
      ite_eq_left rfl]
    have := scaling_blockSizes_div g hg r
    unfold blockSizes at this
    rw [this]; ring
  · rw [ite_eq_right hrs]
    apply Finset.sum_eq_zero
    intro x hx
    rw [ite_eq_right]; rw [(Finset.mem_filter.1 hx).2]; exact hrs

/-- The multigraph entropy of `B` isolated blocks of `m` edges, each grouping `σ` nodes:
`B ln ((((σ, 2)), m))`. -/
theorem scaling_entropyM_isolated (σ B m : ℕ) :
    entropyM (isolatedBlocks B m) (fun _ => σ) =
      B * Real.log ((σ.multichoose 2).multichoose m) := by
  unfold entropyM omegaM isolatedBlocks
  rw [Finset.prod_eq_one, one_mul]
  · simp [Finset.prod_const, Real.log_pow]
  · intro r _
    apply Finset.prod_eq_one
    intro s hs
    rw [ite_eq_right (ne_of_gt (Finset.mem_filter.1 hs).2), Nat.multichoose_zero_right]

/-- The regular hierarchy above `σ^{L+1}` nodes groups them by `i ↦ i / σ` into `σ^L` blocks,
with the regular hierarchy above those. -/
theorem scaling_regularAbove_succ (σ L : ℕ) :
    ∃ g : Fin (σ ^ (L + 1)) → Fin (σ ^ L), (∀ i, (g i).val = i.val / σ) ∧
      regularAbove σ (L + 1) = level (σ ^ L) g (regularAbove σ L) :=
  ⟨_, fun _ => rfl, rfl⟩

/-- The upper entropy of the regular hierarchy over isolated blocks, one level at a time:
the first level, `σ^L` blocks of `σ q` edges, contributes `σ^L ln ((((σ, 2)), σ q))`. -/
theorem scaling_upperEntropy_succ (σ L q : ℕ) :
    upperEntropy (regularAbove σ (L + 1)) (isolatedBlocks (σ ^ (L + 1)) q) =
      σ ^ L * Real.log ((σ.multichoose 2).multichoose (σ * q)) +
        upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) (σ * q)) := by
  obtain ⟨g, hg, h⟩ := scaling_regularAbove_succ σ L
  rw [h]
  have hbm : blockMatrix (isolatedBlocks (σ ^ (L + 1)) q) g = isolatedBlocks (σ ^ L) (σ * q) :=
    scaling_blockMatrix_isolated (B := σ ^ L) (n := σ) g hg
  have hbs : blockSizes g = fun _ => σ :=
    funext (scaling_blockSizes_div (B := σ ^ L) (n := σ) g hg)
  show entropyM (blockMatrix (isolatedBlocks (σ ^ (L + 1)) q) g) (blockSizes g) +
    upperEntropy (regularAbove σ L) (blockMatrix (isolatedBlocks (σ ^ (L + 1)) q) g) = _
  rw [hbm, hbs, scaling_entropyM_isolated]
  push_cast; ring

/-- The partition description length of a level of the regular hierarchy: `σ^{L+1}` nodes
in `σ^L` groups of `σ`. -/
theorem scaling_partitionDL_up (σ L : ℕ) (g : Fin (σ ^ (L + 1)) → Fin (σ ^ L))
    (hg : ∀ i, (g i).val = i.val / σ) :
    partitionDL g = Real.log ((σ ^ L).multichoose (σ ^ (L + 1))) +
      Real.log (σ ^ (L + 1)).factorial - σ ^ L * Real.log σ.factorial := by
  have hbs : blockSizes g = fun _ => σ :=
    funext (scaling_blockSizes_div (B := σ ^ L) (n := σ) g hg)
  unfold partitionDL
  rw [hbs]
  simp

/-- The partition description length of the lowest level: `σ^L n` nodes in `σ^L` groups
of `n`. -/
theorem scaling_partitionDL_lowest (σ L n : ℕ) :
    partitionDL (regularLowest σ L n) = Real.log ((σ ^ L).multichoose (σ ^ L * n)) +
      Real.log (σ ^ L * n).factorial - σ ^ L * Real.log n.factorial := by
  have hbs : blockSizes (regularLowest σ L n) = fun _ => n :=
    funext (scaling_blockSizes_div (B := σ ^ L) (n := n) _ (fun _ => rfl))
  unfold partitionDL
  rw [hbs]
  simp

/-- The partition terms of the regular hierarchy above `σ^{L+2}` nodes: the partition of its
first level, and the partition terms of the regular hierarchy above `σ^{L+1}` nodes. -/
theorem scaling_partitionTerms_succ_succ (σ L : ℕ) :
    ∃ g : Fin (σ ^ (L + 2)) → Fin (σ ^ (L + 1)), (∀ i, (g i).val = i.val / σ) ∧
      partitionTerms (regularAbove σ (L + 2)) =
        partitionDL g + partitionTerms (regularAbove σ (L + 1)) := by
  obtain ⟨g, hg, h⟩ := scaling_regularAbove_succ σ (L + 1)
  obtain ⟨g', hg', h'⟩ := scaling_regularAbove_succ σ L
  refine ⟨g, hg, ?_⟩
  rw [h, h']
  rfl

/-- The regular hierarchy above `σ` nodes has a single level, and no partition term. -/
theorem scaling_partitionTerms_one (σ : ℕ) : partitionTerms (regularAbove σ 1) = 0 := rfl

/-- The partition terms of the regular hierarchy: the lowest level, and the levels above. -/
theorem scaling_partitionTerms_regularHierarchy (σ L n : ℕ) :
    partitionTerms (regularHierarchy σ L n) =
      partitionDL (regularLowest σ L n) + partitionTerms (regularAbove σ L) := by
  rcases L with _ | L
  · rw [scaling_partitionDL_lowest]
    show (0 : ℝ) = _ + 0
    simp
  · obtain ⟨g, hg, h⟩ := scaling_regularAbove_succ σ L
    unfold regularHierarchy
    rw [h]
    rfl


/-- The upper entropy of the regular hierarchy as a sum over the levels: the level with `σ^j`
blocks of `σ` nodes each, whose blocks hold `q σ^{L-j}` edges, contributes
`σ^j ln ((((σ, 2)), q σ^{L-j}))`. -/
theorem scaling_upperEntropy_eq_sum (σ L q : ℕ) :
    upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) q) =
      ∑ j ∈ range L, (σ : ℝ) ^ j * Real.log ((σ.multichoose 2).multichoose (q * σ ^ (L - j))) := by
  induction L generalizing q with
  | zero => show (0 : ℝ) = _; simp
  | succ L ih =>
    rw [scaling_upperEntropy_succ, ih (σ * q), Finset.sum_range_succ, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' : L + 1 - j = (L - j) + 1 := by have := Finset.mem_range.1 hj; omega
      rw [show σ * q * σ ^ (L - j) = q * σ ^ (L + 1 - j) by rw [hj', pow_succ]; ring]
    · rw [Nat.add_sub_cancel_left, pow_one, mul_comm q σ]

/-- The partition terms of the regular hierarchy above its lowest level, as a sum: for
`1 ≤ j ≤ L - 1`, the level of `σ^{j+1}` nodes in `σ^j` groups of `σ` contributes
`ln ((σ^j, σ^{j+1})) + ln σ^{j+1}! - σ^j ln σ!` (the top level, of `σ` nodes in one group, has
no partition term). -/
theorem scaling_partitionTerms_eq_sum (σ L : ℕ) :
    partitionTerms (regularAbove σ L) = ∑ j ∈ Finset.Ico 1 L,
      (Real.log ((σ ^ j).multichoose (σ ^ (j + 1))) + Real.log (σ ^ (j + 1)).factorial -
        σ ^ j * Real.log σ.factorial) := by
  induction L with
  | zero => show (0 : ℝ) = _; simp
  | succ L ih =>
    rcases L with _ | L
    · rw [scaling_partitionTerms_one]; simp
    · obtain ⟨g, hg, h⟩ := scaling_partitionTerms_succ_succ σ L
      rw [h, scaling_partitionDL_up σ (L + 1) g hg,
        Finset.sum_Ico_succ_top (show 1 ≤ L + 1 by omega), ih, add_comm]

/-- The exact model description length of the regular hierarchy of depth `L` over `σ^L`
isolated blocks of `n` nodes and `q` edges, as a finite sum: the entropies of the upper levels,
the partition description length of the lowest level, and those of the levels above it. -/
theorem scaling_regularModelDL_eq_sum (σ L n q : ℕ) :
    regularModelDL σ L n q =
      ∑ j ∈ range L, (σ : ℝ) ^ j * Real.log ((σ.multichoose 2).multichoose (q * σ ^ (L - j))) +
      (Real.log ((σ ^ L).multichoose (σ ^ L * n)) + Real.log (σ ^ L * n).factorial -
        σ ^ L * Real.log n.factorial) +
      ∑ j ∈ Finset.Ico 1 L, (Real.log ((σ ^ j).multichoose (σ ^ (j + 1))) +
        Real.log (σ ^ (j + 1)).factorial - σ ^ j * Real.log σ.factorial) := by
  unfold regularModelDL
  rw [scaling_partitionTerms_regularHierarchy, scaling_upperEntropy_eq_sum,
    scaling_partitionDL_lowest, scaling_partitionTerms_eq_sum]
  ring

/-! ### Bounds on each level -/

/-- `m ln m - m ≤ ln m! ≤ m ln m`. -/
theorem scaling_log_factorial_near (m : ℕ) :
    m * Real.log m - m ≤ Real.log m.factorial ∧ Real.log m.factorial ≤ m * Real.log m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨h1, h2⟩ := Real.log_factorial_bounds m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlog0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    have h2pi : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.two_le_pi])
    constructor <;> linarith

/-- Stirling's formula with the half-logarithm term: the remainder lies in `[0, 1]`. -/
theorem scaling_stirling (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Real.log m.factorial - (m * Real.log m - m + Real.log m / 2) ∧
      Real.log m.factorial - (m * Real.log m - m + Real.log m / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := Real.log_factorial_bounds m hm
  have h2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.two_le_pi])
  constructor <;> linarith

/-- For a fixed `K ≥ 1` and `m ≥ 1`, `ln ((K, m)) = (K - 1) ln m + O(1)`. -/
theorem scaling_log_multichoose_fixed (K m : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m) :
    |Real.log (K.multichoose m) - ((K - 1 : ℕ) : ℝ) * Real.log m| ≤
      ((K - 1 : ℕ) : ℝ) * Real.log (K + 1) + Real.log (K - 1).factorial := by
  obtain ⟨h1, h2⟩ := Real.log_multichoose_bounds K m hK
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf0 : 0 ≤ Real.log (K - 1).factorial := Real.log_natCast_nonneg _
  have hl1 : Real.log m ≤ Real.log (m + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log (m + K) ≤ Real.log (K + 1) + Real.log m := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hK1 : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
  have e1 := mul_le_mul_of_nonneg_left hl1 hk0
  have e2 := mul_le_mul_of_nonneg_left hl2 hk0
  rw [abs_le]
  constructor <;> nlinarith

/-- `ln ((B, B n))` is `B ln n` up to `O(B + ln(B n + 1))`. -/
theorem scaling_log_multichoose_lowest (B n : ℕ) (hB : 1 ≤ B) (hn : 1 ≤ n) :
    B * Real.log n - Real.log (B * n + 1) ≤ Real.log (B.multichoose (B * n)) ∧
      Real.log (B.multichoose (B * n)) ≤ B * Real.log n + 2 * B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((B - 1 : ℕ) : ℝ) = B - 1 := by rw [Nat.cast_sub hB]; simp
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlogB : 0 ≤ Real.log B := Real.log_natCast_nonneg B
  have hlogBn : Real.log ((B : ℝ) * n) = Real.log B + Real.log n :=
    Real.log_mul (by linarith) (by linarith)
  constructor
  · obtain ⟨h1, -⟩ := Real.log_multichoose_bounds B (B * n) hB
    push_cast at h1
    rw [hb] at h1
    have hf : Real.log (B - 1).factorial ≤ (B - 1) * Real.log B := by
      have : ((B - 1).factorial : ℝ) ≤ (B : ℝ) ^ (B - 1) := by
        have h := (Nat.factorial_le_pow (B - 1)).trans
          (Nat.pow_le_pow_left (Nat.sub_le B 1) (B - 1))
        exact_mod_cast h
      have h := Real.log_le_log (by exact_mod_cast (B - 1).factorial_pos) this
      rw [Real.log_pow, hb] at h
      exact h
    have hl : Real.log ((B : ℝ) * n) ≤ Real.log (B * n + 1) :=
      Real.log_le_log (by nlinarith) (by linarith)
    have hl' : Real.log n ≤ Real.log (B * n + 1) := Real.log_le_log (by linarith) (by nlinarith)
    have e := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ B - 1)
    nlinarith
  · have hpos : 0 < B.multichoose (B * n) := by
      rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)
    have hle : B.multichoose (B * n) ≤ (B * n + B).choose B := by
      obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      rw [Nat.multichoose_eq, show B' + 1 + (B' + 1) * n - 1 = (B' + 1) * n + B' by ring_nf; omega,
        Nat.choose_symm_add, show (B' + 1) * n + (B' + 1) = ((B' + 1) * n + B') + 1 by ring,
        Nat.choose_succ_succ']
      omega
    have hc : (((B * n + B).choose B : ℕ) : ℝ) ≤ ((B * n + B : ℕ) : ℝ) ^ B / B.factorial :=
      Nat.choose_le_pow_div B (B * n + B)
    have h1 : Real.log (B.multichoose (B * n)) ≤
        B * Real.log ((B : ℝ) * n + B) - Real.log B.factorial := by
      have hc' : ((B.multichoose (B * n) : ℕ) : ℝ) ≤ ((B * n + B : ℕ) : ℝ) ^ B / B.factorial :=
        (Nat.cast_le.2 hle).trans hc
      have h := Real.log_le_log (by exact_mod_cast hpos) hc'
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
      push_cast at h
      exact h
    have h2 := (scaling_log_factorial_near B).1
    have h3 : Real.log ((B : ℝ) * n + B) = Real.log B + Real.log (n + 1) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; ring_nf
    have h4 : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 := by
      have : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    rw [h3] at h1
    nlinarith

/-- `0 ≤ ln ((a, b)) ≤ a + b`. -/
theorem scaling_log_multichoose_le_add (a b : ℕ) :
    0 ≤ Real.log (a.multichoose b) ∧ Real.log (a.multichoose b) ≤ a + b := by
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  rcases Nat.eq_zero_or_pos (a.multichoose b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]; positivity
  · have hle : a.multichoose b ≤ 2 ^ (a + b) := by
      rw [Nat.multichoose_eq]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h' := Real.log_le_log (by exact_mod_cast h)
      (Nat.cast_le.2 hle : ((a.multichoose b : ℕ) : ℝ) ≤ ((2 ^ (a + b) : ℕ) : ℝ))
    push_cast at h'
    rw [Real.log_pow] at h'
    have := Real.log_two_lt_d9
    norm_num at this
    have hab : (0 : ℝ) ≤ a + b := by positivity
    push_cast at h'
    nlinarith


/-- `((σ, 2)) - 1 = (σ + 2)(σ - 1)/2`. -/
theorem scaling_multichoose_two_sub_one (σ : ℕ) (hσ : 1 ≤ σ) :
    1 ≤ σ.multichoose 2 ∧ ((σ.multichoose 2 - 1 : ℕ) : ℝ) = (σ + 2) * (σ - 1) / 2 := by
  have hK : ((σ.multichoose 2 : ℕ) : ℝ) = (σ + 1) * σ / 2 := by
    rw [Nat.multichoose_eq, show σ + 2 - 1 = σ + 1 by omega, Nat.cast_choose_two]
    push_cast; ring
  have hσ' : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have h1 : 1 ≤ σ.multichoose 2 := by
    have : (1 : ℝ) ≤ ((σ.multichoose 2 : ℕ) : ℝ) := by rw [hK]; nlinarith
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  rw [Nat.cast_sub h1, hK]; push_cast; ring

/-- The upper levels: `∑_{j<L} σ^j ln ((((σ, 2)), q σ^{L-j}))` is
`((σ + 2)/2)(σ^L - 1) ln q + O(σ^L)`. -/
theorem scaling_upperEntropy_bound (σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L q : ℕ, 1 ≤ q →
      |upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) q) -
        (σ + 2) / 2 * ((σ : ℝ) ^ L - 1) * Real.log q| ≤ D * (σ : ℝ) ^ L := by
  obtain ⟨hK, hk1⟩ := scaling_multichoose_two_sub_one σ (by omega)
  set K := σ.multichoose 2 with hKdef
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hlσ : 0 ≤ Real.log σ := Real.log_natCast_nonneg σ
  set δ : ℝ := ((K - 1 : ℕ) : ℝ) * Real.log (K + 1) + Real.log (K - 1).factorial with hδ
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    have := Real.log_natCast_nonneg (K - 1).factorial
    positivity
  set c : ℝ := (((K - 1 : ℕ) : ℝ) + (σ + 2) / 2) * Real.log σ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨δ + c, by positivity, fun L => ?_⟩
  induction L with
  | zero =>
    intro q _
    simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero, mul_one]
    show |(0 : ℝ)| ≤ _
    simp; positivity
  | succ L ih =>
    intro q hq
    rw [scaling_upperEntropy_succ]
    have hσq : 1 ≤ σ * q := Nat.one_le_iff_ne_zero.2 (by positivity)
    have IH := ih (σ * q) hσq
    have hA := scaling_log_multichoose_fixed K (σ * q) hK hσq
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog : Real.log ((σ * q : ℕ) : ℝ) = Real.log σ + Real.log q := by
      push_cast; exact Real.log_mul (by linarith) (by linarith)
    rw [hlog] at IH hA
    set k1 : ℝ := ((K - 1 : ℕ) : ℝ) with hk1def
    have hk10 : 0 ≤ k1 := Nat.cast_nonneg _
    set x : ℝ := (σ : ℝ) ^ L with hx
    have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
    set u := upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) (σ * q))
    set M := Real.log ((K.multichoose (σ * q) : ℕ) : ℝ)
    have hid : (σ : ℝ) ^ L * M + u - (σ + 2) / 2 * ((σ : ℝ) ^ (L + 1) - 1) * Real.log q =
        x * (M - k1 * (Real.log σ + Real.log q)) +
        (u - (σ + 2) / 2 * (x - 1) * (Real.log σ + Real.log q)) +
        (k1 * x + (σ + 2) / 2 * (x - 1)) * Real.log σ := by
      rw [pow_succ, hk1]; ring
    rw [hid, pow_succ]
    have e1 : |x * (M - k1 * (Real.log σ + Real.log q))| ≤ x * δ := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left hA (by linarith)
    have e3 : |(k1 * x + (σ + 2) / 2 * (x - 1)) * Real.log σ| ≤ c * x := by
      have h0 : 0 ≤ k1 * x + (σ + 2) / 2 * (x - 1) := by
        have : 0 ≤ ((σ : ℝ) + 2) / 2 * (x - 1) := mul_nonneg (by linarith) (by linarith)
        have : 0 ≤ k1 * x := mul_nonneg hk10 (by linarith)
        linarith
      rw [abs_of_nonneg (mul_nonneg h0 hlσ), hc]
      have : k1 * x + (σ + 2) / 2 * (x - 1) ≤ (k1 + (σ + 2) / 2) * x := by nlinarith
      nlinarith
    calc _ ≤ |x * (M - k1 * (Real.log σ + Real.log q))| +
          |u - (σ + 2) / 2 * (x - 1) * (Real.log σ + Real.log q)| +
          |(k1 * x + (σ + 2) / 2 * (x - 1)) * Real.log σ| :=
          abs_add_three _ _ _
      _ ≤ x * δ + (δ + c) * x + c * x := by gcongr
      _ ≤ (δ + c) * (x * σ) := by
        nlinarith [mul_nonneg (mul_nonneg (add_nonneg hδ0 hc0) (by linarith : (0 : ℝ) ≤ x))
          (by linarith : (0 : ℝ) ≤ σ - 2)]

/-- One upper partition term: `ln ((σ^j, σ^{j+1})) + ln σ^{j+1}! - σ^j ln σ!` is
`(j + 1) σ^{j+1} ln σ + O(σ^j)`. -/
theorem scaling_partitionDL_up_bound (σ j : ℕ) (hσ : 1 ≤ σ)
    (g : Fin (σ ^ (j + 1)) → Fin (σ ^ j)) (hg : ∀ i, (g i).val = i.val / σ) :
    |partitionDL g - (j + 1) * (σ : ℝ) ^ (j + 1) * Real.log σ| ≤
      (2 * σ + 1 + Real.log σ.factorial) * (σ : ℝ) ^ j := by
  rw [scaling_partitionDL_up σ j g hg]
  obtain ⟨m0, m1⟩ := scaling_log_multichoose_le_add (σ ^ j) (σ ^ (j + 1))
  obtain ⟨f0, f1⟩ := scaling_log_factorial_near (σ ^ (j + 1))
  have hf : 0 ≤ Real.log σ.factorial := Real.log_natCast_nonneg _
  push_cast at m1 f0 f1
  rw [Real.log_pow] at f0 f1
  push_cast at f0 f1
  have hσ' : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  set x : ℝ := (σ : ℝ) ^ j
  have hx : 0 ≤ x := by positivity
  have hp : (σ : ℝ) ^ (j + 1) = x * σ := pow_succ _ _
  rw [hp] at m1 f0 f1 ⊢
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hx hf, mul_nonneg hx (by linarith : (0 : ℝ) ≤ σ)]

/-- The partition terms of the levels above the lowest sum to
`(σ/(σ - 1)) L σ^L ln σ + O(σ^L)`. -/
theorem scaling_partitionTerms_bound (σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℕ,
      |partitionTerms (regularAbove σ L) - σ / (σ - 1) * L * (σ : ℝ) ^ L * Real.log σ| ≤
        D * (σ : ℝ) ^ L := by
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hlσ : 0 ≤ Real.log σ := Real.log_natCast_nonneg σ
  set c₀ : ℝ := σ / (σ - 1) with hc₀
  have hc₀0 : 0 ≤ c₀ := div_nonneg (by linarith) (by linarith)
  have hc₀s : c₀ * (σ - 1) = σ := by
    rw [hc₀, div_mul_cancel₀ _ (by linarith : (σ : ℝ) - 1 ≠ 0)]
  set cP : ℝ := 2 * σ + 1 + Real.log σ.factorial with hcPdef
  have hcP : 0 ≤ cP := by have := Real.log_natCast_nonneg σ.factorial; positivity
  have hD : 0 ≤ cP + c₀ * Real.log σ := by positivity
  refine ⟨cP + c₀ * Real.log σ, hD, fun L => ?_⟩
  rcases L with _ | L
  · show |(0 : ℝ) - _| ≤ _
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, sub_zero, abs_zero, pow_zero, mul_one]
    exact hD
  induction L with
  | zero =>
    rw [scaling_partitionTerms_one]
    simp only [zero_add, Nat.cast_one, pow_one, mul_one, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hcP (by linarith : (0 : ℝ) ≤ σ)]
  | succ L ih =>
    obtain ⟨g, hg, h⟩ := scaling_partitionTerms_succ_succ σ L
    rw [h]
    have hP := scaling_partitionDL_up_bound σ (L + 1) (by omega) g hg
    push_cast at ih hP ⊢
    set x : ℝ := (σ : ℝ) ^ (L + 1) with hx
    have hx0 : 0 ≤ x := by positivity
    have hp : (σ : ℝ) ^ (L + 1 + 1) = x * σ := pow_succ _ _
    rw [hp] at hP ⊢
    have hid : partitionDL g + partitionTerms (regularAbove σ (L + 1)) -
        c₀ * (L + 1 + 1) * (x * σ) * Real.log σ =
        (partitionDL g - (L + 1 + 1) * (x * σ) * Real.log σ) +
        (partitionTerms (regularAbove σ (L + 1)) - c₀ * (L + 1) * x * Real.log σ) -
        c₀ * Real.log σ * x := by
      linear_combination (-(L + 2 : ℝ) * x * Real.log σ) * hc₀s
    rw [hid]
    have e3 : |c₀ * Real.log σ * x| = c₀ * Real.log σ * x := abs_of_nonneg (by positivity)
    calc _ ≤ |partitionDL g - (L + 1 + 1) * (x * σ) * Real.log σ| +
          |partitionTerms (regularAbove σ (L + 1)) - c₀ * (L + 1) * x * Real.log σ| +
          |c₀ * Real.log σ * x| := by
          have h1 := abs_sub (partitionDL g - (L + 1 + 1) * (x * σ) * Real.log σ +
            (partitionTerms (regularAbove σ (L + 1)) - c₀ * (L + 1) * x * Real.log σ))
            (c₀ * Real.log σ * x)
          have h2 := abs_add_le (partitionDL g - (L + 1 + 1) * (x * σ) * Real.log σ)
            (partitionTerms (regularAbove σ (L + 1)) - c₀ * (L + 1) * x * Real.log σ)
          linarith
      _ ≤ cP * x + (cP + c₀ * Real.log σ) * x + c₀ * Real.log σ * x := by
          rw [e3]; gcongr
      _ ≤ (cP + c₀ * Real.log σ) * (x * σ) := by
          nlinarith [mul_nonneg (mul_nonneg hD hx0) (by linarith : (0 : ℝ) ≤ σ - 2)]

/-- The lowest level: `ln ((B, N)) + ln N! - B ln n! = N ln B + (B/2) ln n + O(B + ln(N + 1))`. -/
theorem scaling_partitionDL_lowest_bound (σ L n : ℕ) (hσ : 1 ≤ σ) (hn : 1 ≤ n) :
    |partitionDL (regularLowest σ L n) - (σ : ℝ) ^ L * n * (L * Real.log σ) -
        (σ : ℝ) ^ L / 2 * Real.log n| ≤
      4 * (σ : ℝ) ^ L + 2 * Real.log ((σ : ℝ) ^ L * n + 1) := by
  rw [scaling_partitionDL_lowest]
  have hB : 1 ≤ σ ^ L := Nat.one_le_pow _ _ hσ
  have hN : 1 ≤ σ ^ L * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨m0, m1⟩ := scaling_log_multichoose_lowest (σ ^ L) n hB hn
  obtain ⟨sN0, sN1⟩ := scaling_stirling (σ ^ L * n) hN
  obtain ⟨sn0, sn1⟩ := scaling_stirling n hn
  push_cast at m0 m1 sN0 sN1 hB
  have hσ' : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set B : ℝ := (σ : ℝ) ^ L with hBdef
  have hB1 : 1 ≤ B := one_le_pow₀ hσ'
  have hlogB : Real.log B = L * Real.log σ := Real.log_pow _ _
  have hlogN : Real.log (B * n) = L * Real.log σ + Real.log n := by
    rw [Real.log_mul (by linarith) (by linarith), hlogB]
  rw [hlogN] at sN0 sN1
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlN : Real.log (B * n) ≤ Real.log (B * n + 1) :=
    Real.log_le_log (by nlinarith) (by linarith)
  have hlN0 : 0 ≤ Real.log (B * n) := Real.log_nonneg (by nlinarith)
  rw [hlogN] at hlN hlN0
  rw [abs_le]; constructor <;> nlinarith

/-- **Eq. (11)**, corrected (`peixoto2014-hierarchical:c:dl-opt-exact`): the exact model
description length of the regular hierarchy is `regularMain` up to
`O(B + (L + 1) ln(N + E + 1))`, uniformly in `L`, `n ≥ 1` and `q ≥ 1`. -/
theorem regularModelDL_expansion (σ : ℕ) (hσ : 2 ≤ σ) :
    ∃ C : ℝ, ∀ L n q : ℕ, 1 ≤ n → 1 ≤ q →
      |regularModelDL σ L n q - regularMain σ L n q| ≤
        C * (σ ^ L + (L + 1) * Real.log (σ ^ L * n + σ ^ L * q + 1)) := by
  obtain ⟨DU, hDU0, hU⟩ := scaling_upperEntropy_bound σ hσ
  obtain ⟨DP, hDP0, hP⟩ := scaling_partitionTerms_bound σ hσ
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  refine ⟨DU + DP + 4 + (σ + 6) / 2, fun L n q hn hq => ?_⟩
  have hU' := hU L q hq
  have hP' := hP L
  have hl := scaling_partitionDL_lowest_bound σ L n (by omega) hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set B : ℝ := (σ : ℝ) ^ L with hBdef
  have hB1 : 1 ≤ B := one_le_pow₀ (by linarith)
  have hlogB : Real.log B = L * Real.log σ := Real.log_pow _ _
  have hlogN : Real.log (B * n) = L * Real.log σ + Real.log n := by
    rw [Real.log_mul (by linarith) (by linarith), hlogB]
  have hlogE : Real.log (B * q) = L * Real.log σ + Real.log q := by
    rw [Real.log_mul (by linarith) (by linarith), hlogB]
  have hα : (σ : ℝ) / (σ - 1) - (σ + 2) / 2 - 1 / 2 - (3 - σ ^ 2) / (2 * (σ - 1)) = 0 := by
    have : (σ : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hsplit : regularModelDL σ L n q = upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) q)
      + partitionDL (regularLowest σ L n) + partitionTerms (regularAbove σ L) := by
    unfold regularModelDL; rw [scaling_partitionTerms_regularHierarchy]; ring
  have hmain : regularMain σ L n q = B * n * (L * Real.log σ) +
      (σ + 2) / 2 * B * (L * Real.log σ + Real.log q) +
      1 / 2 * B * (L * Real.log σ + Real.log n) +
      (3 - σ ^ 2) / (2 * (σ - 1)) * B * (L * Real.log σ) := by
    unfold regularMain
    simp only []
    rw [hlogB, hlogN, hlogE]
  set U := upperEntropy (regularAbove σ L) (isolatedBlocks (σ ^ L) q)
  set PT := partitionTerms (regularAbove σ L)
  set PL := partitionDL (regularLowest σ L n)
  have hid : regularModelDL σ L n q - regularMain σ L n q =
      (U - (σ + 2) / 2 * (B - 1) * Real.log q) +
      (PT - σ / (σ - 1) * L * B * Real.log σ) +
      (PL - B * n * (L * Real.log σ) - B / 2 * Real.log n) -
      (σ + 2) / 2 * Real.log q := by
    rw [hsplit, hmain]
    linear_combination (B * L * Real.log σ) * hα
  rw [hid]
  set ℓ := Real.log (B * n + B * q + 1)
  have hlq : Real.log q ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq'
  have hlN : Real.log (B * n + 1) ≤ ℓ := Real.log_le_log (by nlinarith) (by nlinarith)
  have hl0 : 0 ≤ ℓ := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have e4 : |(σ + 2) / 2 * Real.log q| = (σ + 2) / 2 * Real.log q :=
    abs_of_nonneg (by positivity)
  calc _ ≤ |U - (σ + 2) / 2 * (B - 1) * Real.log q| +
        |PT - σ / (σ - 1) * L * B * Real.log σ| +
        |PL - B * n * (L * Real.log σ) - B / 2 * Real.log n| +
        |(σ + 2) / 2 * Real.log q| := by
        have := abs_sub (U - (σ + 2) / 2 * (B - 1) * Real.log q +
          (PT - σ / (σ - 1) * L * B * Real.log σ) +
          (PL - B * n * (L * Real.log σ) - B / 2 * Real.log n)) ((σ + 2) / 2 * Real.log q)
        have := abs_add_three (U - (σ + 2) / 2 * (B - 1) * Real.log q)
          (PT - σ / (σ - 1) * L * B * Real.log σ)
          (PL - B * n * (L * Real.log σ) - B / 2 * Real.log n)
        linarith
    _ ≤ DU * B + DP * B + (4 * B + 2 * ℓ) + (σ + 2) / 2 * ℓ := by
        rw [e4]
        gcongr
        linarith
    _ ≤ (DU + DP + 4 + (σ + 6) / 2) * (B + (L + 1) * ℓ) := by
        nlinarith [mul_nonneg hL0 hl0, mul_nonneg (add_nonneg hDU0 hDP0) (mul_nonneg hL0 hl0),
          mul_nonneg (add_nonneg hDU0 hDP0) hl0]


/-! ### Eq. (11) as printed against the exact model description length -/

/-- **Eq. (11)** (`peixoto2014-hierarchical:c:dl-opt-printed`) is not the expansion of the exact
model description length: over the regular hierarchy of `B = σ^L` isolated blocks of `n` nodes
and `q` edges each (`N = B n`, `E = B q`), the model terms of Eq. (11) as printed (its right side
plus `E ln B`) exceed the exact model description length by `σ B ln B + o(B ln B)` as `L → ∞`
with `n` and `q` fixed. -/
theorem printedDL_sub_regularModelDL_tendsto (σ n q : ℕ) (hσ : 2 ≤ σ) (hn : 1 ≤ n)
    (hq : 1 ≤ q) :
    Tendsto (fun L : ℕ => (printedDL σ (σ ^ L * n) (σ ^ L * q) (σ ^ L) +
        σ ^ L * q * Real.log (σ ^ L) - regularModelDL σ L n q) /
        (σ ^ L * Real.log (σ ^ L))) atTop (𝓝 (σ : ℝ)) := by
  obtain ⟨C, hC⟩ := regularModelDL_expansion σ hσ
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hσ1 : (σ : ℝ) - 1 ≠ 0 := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set lam := Real.log (σ : ℝ) with hlamdef
  have hlam : 0 < lam := Real.log_pos (by linarith)
  set K : ℝ := ((σ : ℝ) * (σ + 1) / 2 / (σ - 1) - (σ + 2) / 2) * Real.log q -
    1 / 2 * Real.log n with hKdef
  set κ : ℝ := Real.log ((n : ℝ) + q + 1) with hκdef
  have hκ : 0 ≤ κ := Real.log_nonneg (by linarith)
  have hdecomp : ∀ L : ℕ, 1 ≤ L → (printedDL σ (σ ^ L * n) (σ ^ L * q) (σ ^ L) +
        σ ^ L * q * Real.log (σ ^ L) - regularModelDL σ L n q) /
        (σ ^ L * Real.log (σ ^ L)) =
      σ + K * ((L : ℝ) * lam)⁻¹ +
        (regularMain σ L n q - regularModelDL σ L n q) / ((σ : ℝ) ^ L * (L * lam)) := by
    intro L hL
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hB : (0 : ℝ) < (σ : ℝ) ^ L := by positivity
    have hℓ : (0 : ℝ) < L * lam := mul_pos (by linarith) hlam
    have hℓ' : (L : ℝ) * lam ≠ 0 := hℓ.ne'
    have hB' : (σ : ℝ) ^ L ≠ 0 := hB.ne'
    have hlogB : Real.log ((σ : ℝ) ^ L) = L * lam := Real.log_pow _ _
    unfold printedDL regularMain
    simp only []
    rw [Real.log_mul hB' (by linarith), Real.log_mul hB' (by linarith), hlogB, hKdef]
    field_simp
    ring
  have hlin : Tendsto (fun L : ℕ => (L : ℝ) * lam) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlam
  have hinv : Tendsto (fun L : ℕ => ((L : ℝ) * lam)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlin
  have hRlim : Tendsto (fun L : ℕ => ((L : ℝ) + 1) * (κ + L * lam) / (σ : ℝ) ^ L) atTop
      (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by linarith : (1 : ℝ) < σ)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by linarith : (1 : ℝ) < σ)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by linarith : (1 : ℝ) < σ)
    have := ((h2.const_mul lam).add (h1.const_mul (κ + lam))).add (h0.const_mul κ)
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun L => ?_)
    field_simp
    ring
  have hrem : Tendsto (fun L : ℕ =>
      (regularMain σ L n q - regularModelDL σ L n q) / ((σ : ℝ) ^ L * (L * lam))) atTop
      (𝓝 0) := by
    have hbound : Tendsto (fun L : ℕ => |C| * (((L : ℝ) * lam)⁻¹ +
        lam⁻¹ * (((L : ℝ) + 1) * (κ + L * lam) / (σ : ℝ) ^ L))) atTop (𝓝 0) := by
      have := (hinv.add (hRlim.const_mul lam⁻¹)).const_mul |C|
      simpa using this
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hB : (1 : ℝ) ≤ (σ : ℝ) ^ L := one_le_pow₀ (by linarith)
    have hℓ : (0 : ℝ) < L * lam := mul_pos (by linarith) hlam
    have h := hC L n q hn hq
    have hlogL : Real.log ((σ : ℝ) ^ L) = L * lam := Real.log_pow _ _
    have hlog : Real.log ((σ : ℝ) ^ L * n + (σ : ℝ) ^ L * q + 1) ≤ κ + L * lam := by
      rw [← hlogL, hκdef, ← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hlog0 : 0 ≤ Real.log ((σ : ℝ) ^ L * n + (σ : ℝ) ^ L * q + 1) :=
      Real.log_nonneg (by nlinarith)
    set Y : ℝ := ((L : ℝ) + 1) * (κ + L * lam) with hY
    have hY0 : 0 ≤ Y := by positivity
    have hX : C * ((σ : ℝ) ^ L + (L + 1) * Real.log ((σ : ℝ) ^ L * n + (σ : ℝ) ^ L * q + 1)) ≤
        |C| * ((σ : ℝ) ^ L + L * Y) := by
      have e1 : ((L : ℝ) + 1) * Real.log ((σ : ℝ) ^ L * n + (σ : ℝ) ^ L * q + 1) ≤ Y :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e2 : Y ≤ L * Y := le_mul_of_one_le_left hY0 hL'
      calc _ ≤ |C| * ((σ : ℝ) ^ L +
            (L + 1) * Real.log ((σ : ℝ) ^ L * n + (σ : ℝ) ^ L * q + 1)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * ((σ : ℝ) ^ L + L * Y) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (σ : ℝ) ^ L * (L * lam)),
      div_le_iff₀ (by positivity), abs_sub_comm]
    have hid : |C| * (((L : ℝ) * lam)⁻¹ + lam⁻¹ * (Y / (σ : ℝ) ^ L)) *
        ((σ : ℝ) ^ L * (L * lam)) = |C| * ((σ : ℝ) ^ L + L * Y) := by
      field_simp
    rw [hid]
    exact h.trans hX
  have hsum := ((hinv.const_mul K).const_add (σ : ℝ)).add hrem
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact (hdecomp L hL).symm

/-! ### Eq. (12) for the exact description length -/

/-- The objective of the regular hierarchies of `N = n₀ σ^J` nodes, `E = e₀ σ^J` edges and
`B = σ^L` blocks: `-(e₀ - n₀) σ^J ln B + B g(L)`, with
`g(L) = ((σ + 2)/2)(ln e₀ + J ln σ) + (1/2)(ln n₀ + J ln σ) + ((3 - σ^2)/(2(σ - 1))) L ln σ`, up to
`O(σ^L + (J + 1)(ln(n₀ + e₀ + 1) + J ln σ))`. -/
theorem scaling_objective_approx (σ n₀ e₀ : ℕ) (hσ : 2 ≤ σ) (hn₀ : 1 ≤ n₀) (he₀ : 1 ≤ e₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J L : ℕ, L ≤ J →
      |regularObjective σ n₀ e₀ J L - (-((e₀ : ℝ) - n₀) * (σ : ℝ) ^ J * (L * Real.log σ) +
        (σ : ℝ) ^ L * ((σ + 2) / 2 * (Real.log e₀ + J * Real.log σ) +
          1 / 2 * (Real.log n₀ + J * Real.log σ) +
            (3 - σ ^ 2) / (2 * (σ - 1)) * (L * Real.log σ)))| ≤
        C * ((σ : ℝ) ^ L + (J + 1) * (Real.log (n₀ + e₀ + 1) + J * Real.log σ)) := by
  obtain ⟨C, hC⟩ := regularModelDL_expansion σ hσ
  refine ⟨max C 0, le_max_right _ _, fun J L hL => ?_⟩
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hn₀' : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have he₀' : (1 : ℝ) ≤ e₀ := by exact_mod_cast he₀
  have hn : 1 ≤ n₀ * σ ^ (J - L) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hq : 1 ≤ e₀ * σ ^ (J - L) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := hC L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) hn hq
  have hpow : (σ : ℝ) ^ L * (σ : ℝ) ^ (J - L) = (σ : ℝ) ^ J := by
    rw [← pow_add, Nat.add_sub_cancel' hL]
  have hlogσJ : Real.log ((σ : ℝ) ^ J) = J * Real.log σ := Real.log_pow _ _
  have hlogσL : Real.log ((σ : ℝ) ^ L) = L * Real.log σ := Real.log_pow _ _
  have hσJ : (1 : ℝ) ≤ (σ : ℝ) ^ J := one_le_pow₀ (by linarith)
  have hN : (σ : ℝ) ^ L * (n₀ * (σ : ℝ) ^ (J - L)) = n₀ * (σ : ℝ) ^ J := by
    rw [← hpow]; ring
  have hE : (σ : ℝ) ^ L * (e₀ * (σ : ℝ) ^ (J - L)) = e₀ * (σ : ℝ) ^ J := by
    rw [← hpow]; ring
  have hmain : regularMain σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) =
      n₀ * (σ : ℝ) ^ J * (L * Real.log σ) +
      (σ + 2) / 2 * (σ : ℝ) ^ L * (Real.log e₀ + J * Real.log σ) +
      1 / 2 * (σ : ℝ) ^ L * (Real.log n₀ + J * Real.log σ) +
      (3 - σ ^ 2) / (2 * (σ - 1)) * (σ : ℝ) ^ L * (L * Real.log σ) := by
    unfold regularMain
    simp only []
    push_cast
    rw [hN, hE, Real.log_mul (by linarith) (by linarith),
      Real.log_mul (by linarith) (by linarith), hlogσJ, hlogσL]
  have hobj : regularObjective σ n₀ e₀ J L =
      regularModelDL σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) -
        e₀ * (σ : ℝ) ^ J * (L * Real.log σ) := by
    unfold regularObjective
    push_cast
    rw [hlogσL]
  rw [hobj]
  have hid : regularModelDL σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) -
      e₀ * (σ : ℝ) ^ J * (L * Real.log σ) -
        (-((e₀ : ℝ) - n₀) * (σ : ℝ) ^ J * (L * Real.log σ) +
        (σ : ℝ) ^ L * ((σ + 2) / 2 * (Real.log e₀ + J * Real.log σ) +
          1 / 2 * (Real.log n₀ + J * Real.log σ) +
            (3 - σ ^ 2) / (2 * (σ - 1)) * (L * Real.log σ))) =
      regularModelDL σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) -
        regularMain σ L (n₀ * σ ^ (J - L)) (e₀ * σ ^ (J - L)) := by
    rw [hmain]; ring
  rw [hid]
  refine h.trans ?_
  push_cast
  rw [hN, hE]
  have hlog : Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1) ≤
      Real.log (n₀ + e₀ + 1) + J * Real.log σ := by
    rw [← hlogσJ, ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog0 : 0 ≤ Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1) :=
    Real.log_nonneg (by nlinarith)
  have hLJ : (L : ℝ) + 1 ≤ J + 1 := by exact_mod_cast Nat.add_le_add_right hL 1
  have hB : (0 : ℝ) ≤ (σ : ℝ) ^ L := by positivity
  have hX : 0 ≤ (σ : ℝ) ^ L +
      (L + 1) * Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1) := by
    positivity
  have hY : (σ : ℝ) ^ L + (L + 1) * Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1) ≤
      (σ : ℝ) ^ L + (J + 1) * (Real.log (n₀ + e₀ + 1) + J * Real.log σ) := by
    have := mul_le_mul hLJ hlog hlog0 (by positivity)
    linarith
  calc C * ((σ : ℝ) ^ L + (L + 1) * Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1))
      ≤ max C 0 *
          ((σ : ℝ) ^ L + (L + 1) * Real.log (n₀ * (σ : ℝ) ^ J + e₀ * (σ : ℝ) ^ J + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ max C 0 * ((σ : ℝ) ^ L + (J + 1) * (Real.log (n₀ + e₀ + 1) + J * Real.log σ)) :=
        mul_le_mul_of_nonneg_left hY (le_max_right _ _)


/-- The step of the upper bound of Eq. (12): when `σ^{M+1} J ln σ > c₂ σ^J`, the objective at
depth `M` is below the objective at depth `M + 1`, which is then not a minimizer. Stated for
real numbers: `D = e₀ - n₀`, `y = σ^M`, `P = σ^J`, `t = J ln σ`, `h₁, h₀` the objective at
`M + 1` and `M`, `g₁` the coefficient `g(M + 1)` and `a = ((3 - σ^2)/(2(σ - 1))) ln σ`. -/
theorem scaling_upper_step (s lam D C R P y t g₁ a h₁ h₀ M : ℝ) (hy : 0 ≤ y) (hmin : h₁ ≤ h₀)
    (h₁lo : -D * P * ((M + 1) * lam) + s * y * g₁ - C * (s * y + R) ≤ h₁)
    (h₀up : h₀ ≤ -D * P * (M * lam) + y * (g₁ - a) + C * (y + R))
    (hg : s * t ≤ (s - 1) * g₁) (hE2 : -a + C * (s + 1) ≤ s * t / 2)
    (hbig : (2 * D * lam + 2) * P < s * y * t) (hE3 : 2 * C * R < P) : False := by
  have e1 : y * (s * t) ≤ y * ((s - 1) * g₁) := mul_le_mul_of_nonneg_left hg hy
  have e2 : y * (-a + C * (s + 1)) ≤ y * (s * t / 2) := mul_le_mul_of_nonneg_left hE2 hy
  nlinarith

/-- The step of the lower bound of Eq. (12): when `σ^L J ln σ < c₁ σ^J`, the objective at
depth `L + 1` is below the objective at depth `L`, which is then not a minimizer. Stated for
real numbers: `D = e₀ - n₀`, `x = σ^L`, `P = σ^J`, `t = J ln σ`, `h₀, h₁` the objective at `L`
and `L + 1`, `g₀, g₁` the coefficients `g(L)` and `g(L + 1)`, `G` an upper bound of `g(L + 1)`
and `e` the constant `(σ + 2)/2`. -/
theorem scaling_lower_step (s lam D C R P x t g₀ g₁ G e c₁ h₀ h₁ L : ℝ) (hs : 2 ≤ s)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (he : 0 ≤ e) (hmin : h₀ ≤ h₁)
    (h₀lo : -D * P * (L * lam) + x * g₀ - C * (x + R) ≤ h₀)
    (h₁up : h₁ ≤ -D * P * ((L + 1) * lam) + s * x * g₁ + C * (s * x + R))
    (hg₀ : 0 ≤ g₀) (hg₁ : g₁ ≤ G) (hG : G + 2 * C ≤ (e + 1) * t)
    (hsmall : x * t < c₁ * P) (hc₁ : s * (e + 1) * c₁ = D * lam / 2)
    (hE3 : 2 * C * R < D * lam * P / 2) : False := by
  have e1 : 0 ≤ x * g₀ := mul_nonneg hx hg₀
  have e2 : s * x * g₁ ≤ s * x * G := mul_le_mul_of_nonneg_left hg₁ (by positivity)
  have e3 : C * x ≤ C * (s * x) := mul_le_mul_of_nonneg_left (by nlinarith) hC
  have e4 : s * x * (G + 2 * C) ≤ s * x * ((e + 1) * t) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have e5 : s * (e + 1) * (x * t) ≤ s * (e + 1) * (c₁ * P) :=
    mul_le_mul_of_nonneg_left hsmall.le (by positivity)
  have e6 : s * (e + 1) * (c₁ * P) = D * lam / 2 * P := by rw [← hc₁]; ring
  nlinarith

/-- Eq. (12) for the exact model description length, with `σ^J / ln σ^J` in place of
`N / ln N`. -/
theorem scaling_minimizer_theta_aux (σ n₀ e₀ : ℕ) (hσ : 2 ≤ σ) (hn₀ : 1 ≤ n₀)
    (hne : n₀ < e₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ J in atTop, ∀ L ≤ J,
      (∀ L' ≤ J, regularObjective σ n₀ e₀ J L ≤ regularObjective σ n₀ e₀ J L') →
        c₁ * (σ ^ J / Real.log (σ ^ J)) ≤ σ ^ L ∧
          (σ ^ L : ℝ) ≤ c₂ * (σ ^ J / Real.log (σ ^ J)) := by
  obtain ⟨C, hC0, hC⟩ := scaling_objective_approx σ n₀ e₀ hσ hn₀ (by omega)
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hσ1 : (σ : ℝ) - 1 ≠ 0 := by linarith
  have hD : (1 : ℝ) ≤ (e₀ : ℝ) - n₀ := by
    have : ((n₀ + 1 : ℕ) : ℝ) ≤ e₀ := by exact_mod_cast hne
    push_cast at this
    linarith
  set D : ℝ := (e₀ : ℝ) - n₀ with hDdef
  have hloge : 0 ≤ Real.log e₀ := Real.log_natCast_nonneg e₀
  have hlogn : 0 ≤ Real.log n₀ := Real.log_natCast_nonneg n₀
  set lam := Real.log (σ : ℝ) with hlamdef
  have hlam : 0 < lam := Real.log_pos (by linarith)
  set αE : ℝ := ((σ : ℝ) + 2) / 2 with hαEdef
  have hαE : 0 ≤ αE := by positivity
  set αB : ℝ := (3 - (σ : ℝ) ^ 2) / (2 * (σ - 1)) with hαBdef
  have hαB : ((σ : ℝ) - 1) * αB = (3 - σ ^ 2) / 2 := by
    rw [hαBdef]; field_simp
  have hαB0 : αB ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hg_lo : ∀ J L : ℕ, L ≤ J → σ * (J * lam) ≤ ((σ : ℝ) - 1) *
      (αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) + αB * (L * lam)) := by
    intro J L hL
    have hLJ : (L : ℝ) ≤ J := by exact_mod_cast hL
    have h1 : αB * (J * lam) ≤ αB * (L * lam) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hLJ hlam.le) hαB0
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ σ - 1)
    have h3 : ((σ : ℝ) - 1) * (αB * (J * lam)) = (3 - σ ^ 2) / 2 * (J * lam) := by
      rw [← mul_assoc, hαB]
    have h4 : 0 ≤ ((σ : ℝ) - 1) * αE * Real.log e₀ :=
      mul_nonneg (mul_nonneg (by linarith) hαE) hloge
    have h5 : 0 ≤ ((σ : ℝ) - 1) * (1 / 2 * Real.log n₀) :=
      mul_nonneg (by linarith) (by positivity)
    rw [hαEdef] at h4 ⊢
    linarith
  have hg_nonneg : ∀ J L : ℕ, L ≤ J →
      0 ≤ αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) + αB * (L * lam) := by
    intro J L hL
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < σ - 1)
    rw [mul_zero]
    have : 0 ≤ (σ : ℝ) * (J * lam) := by positivity
    linarith [hg_lo J L hL]
  have hg_up : ∀ J L : ℕ,
      αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) + αB * (L * lam) ≤
        αE * Real.log e₀ + 1 / 2 * Real.log n₀ + (αE + 1 / 2) * (J * lam) := by
    intro J L
    have : αB * (L * lam) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hαB0 (mul_nonneg (Nat.cast_nonneg _) hlam.le)
    linarith
  set c₂ : ℝ := 2 * D * lam + 2 with hc₂
  have hc₂lam : lam ≤ c₂ := by
    have := le_mul_of_one_le_left hlam.le (by linarith : (1 : ℝ) ≤ 2 * D)
    linarith
  have hc₂pos : 0 < c₂ := by linarith
  set c₁ : ℝ := D * lam / (2 * (σ * (αE + 1))) with hc₁
  have hc₁pos : 0 < c₁ := div_pos (mul_pos (by linarith) hlam) (by positivity)
  have hc₁' : σ * (αE + 1) * c₁ = D * lam / 2 := by
    rw [hc₁]; field_simp
  refine ⟨c₁, c₂, hc₁pos, hc₂pos, ?_⟩
  -- the eventual conditions
  have hlin : ∀ K : ℝ, ∀ᶠ J : ℕ in atTop, K ≤ J * lam := fun K =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlam).eventually_ge_atTop K
  set κ := Real.log ((n₀ : ℝ) + e₀ + 1) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by linarith)
  have hRlim : Tendsto (fun J : ℕ => ((J : ℝ) + 1) * (κ + J * lam) / (σ : ℝ) ^ J) atTop
      (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by linarith : (1 : ℝ) < σ)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by linarith : (1 : ℝ) < σ)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by linarith : (1 : ℝ) < σ)
    have := ((h2.const_mul lam).add (h1.const_mul (κ + lam))).add (h0.const_mul κ)
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun J => ?_)
    field_simp
    ring
  have hR : ∀ ε > 0, ∀ᶠ J : ℕ in atTop, ((J : ℝ) + 1) * (κ + J * lam) < ε * (σ : ℝ) ^ J := by
    intro ε hε
    filter_upwards [(tendsto_order.1 hRlim).2 ε hε] with J hJ
    rwa [div_lt_iff₀ (by positivity)] at hJ
  have h2C : (2 * C + 1) ≠ 0 := by positivity
  have hε₂ : 0 < D * lam / (2 * (2 * C + 1)) :=
    div_pos (mul_pos (by linarith) hlam) (by positivity)
  filter_upwards [eventually_ge_atTop 1, hlin (-(αB * lam) + C * (σ + 1)),
    hlin (2 * (αE * Real.log e₀ + 1 / 2 * Real.log n₀ + 2 * C)), hlin c₁,
    hR (1 / (2 * C + 1)) (by positivity), hR _ hε₂] with J hJ1 hE2 hE6 hE5 hE3 hE3'
  intro L hL hmin
  have hlogJ : Real.log ((σ : ℝ) ^ J) = J * lam := Real.log_pow _ _
  rw [hlogJ]
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have ht : 0 < (J : ℝ) * lam := mul_pos (by linarith) hlam
  have hP : 0 < (σ : ℝ) ^ J := by positivity
  have hR0 : 0 ≤ ((J : ℝ) + 1) * (κ + J * lam) := by positivity
  have hRC : 2 * C * (((J : ℝ) + 1) * (κ + J * lam)) ≤
      (2 * C + 1) * (((J : ℝ) + 1) * (κ + J * lam)) :=
    mul_le_mul_of_nonneg_right (by linarith) hR0
  have hE3u : 2 * C * (((J : ℝ) + 1) * (κ + J * lam)) < (σ : ℝ) ^ J := by
    have h := mul_lt_mul_of_pos_left hE3 (by positivity : (0 : ℝ) < 2 * C + 1)
    rw [show (2 * C + 1) * (1 / (2 * C + 1) * (σ : ℝ) ^ J) = (σ : ℝ) ^ J by field_simp] at h
    linarith
  have hE3l : 2 * C * (((J : ℝ) + 1) * (κ + J * lam)) < D * lam * (σ : ℝ) ^ J / 2 := by
    have h := mul_lt_mul_of_pos_left hE3' (by positivity : (0 : ℝ) < 2 * C + 1)
    rw [show (2 * C + 1) * (D * lam / (2 * (2 * C + 1)) * (σ : ℝ) ^ J) =
      D * lam * (σ : ℝ) ^ J / 2 by field_simp] at h
    linarith
  constructor
  · -- the lower bound
    by_contra hlt
    push Not at hlt
    have hsmall : (σ : ℝ) ^ L * (J * lam) < c₁ * (σ : ℝ) ^ J := by
      rw [← mul_div_assoc, lt_div_iff₀ ht] at hlt
      exact hlt
    rcases Nat.lt_or_ge L J with hLJ | hLJ
    · have b0 := hC J L hL
      have b1 := hC J (L + 1) hLJ
      rw [abs_le] at b0 b1
      rw [pow_succ] at b1
      push_cast at b1
      have hG : αE * Real.log e₀ + 1 / 2 * Real.log n₀ + (αE + 1 / 2) * (J * lam) + 2 * C ≤
          (αE + 1) * (J * lam) := by
        linarith
      have hg₁ := hg_up J (L + 1)
      push_cast at hg₁
      exact scaling_lower_step σ lam D C (((J : ℝ) + 1) * (κ + J * lam)) ((σ : ℝ) ^ J)
        ((σ : ℝ) ^ L) (J * lam)
        (αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) + αB * (L * lam))
        (αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) +
          αB * ((L + 1) * lam))
        (αE * Real.log e₀ + 1 / 2 * Real.log n₀ + (αE + 1 / 2) * (J * lam)) αE c₁
        (regularObjective σ n₀ e₀ J L) (regularObjective σ n₀ e₀ J (L + 1)) L hσ' hC0
        (by positivity) hαE (hmin (L + 1) hLJ) (by linarith [b0.1]) (by linarith [b1.2])
        (hg_nonneg J L hL) hg₁ hG hsmall hc₁' hE3l
    · have hLeq : L = J := le_antisymm hL hLJ
      subst hLeq
      have := mul_le_mul_of_nonneg_left hE5 hP.le
      linarith
  · -- the upper bound
    by_contra hgt
    push Not at hgt
    have hbig : c₂ * (σ : ℝ) ^ J < (σ : ℝ) ^ L * (J * lam) := by
      rw [← mul_div_assoc, div_lt_iff₀ ht] at hgt
      exact hgt
    rcases L with _ | M
    · have hJσ : (J : ℝ) ≤ (σ : ℝ) ^ J := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ σ - 1) J
        rw [add_sub_cancel] at h
        have : (J : ℝ) ≤ J * ((σ : ℝ) - 1) :=
          le_mul_of_one_le_right (Nat.cast_nonneg J) (by linarith)
        linarith
      have := mul_le_mul hJσ hc₂lam hlam.le hP.le
      rw [pow_zero, one_mul] at hbig
      linarith
    · have b1 := hC J (M + 1) hL
      have b0 := hC J M (by omega)
      rw [abs_le] at b0 b1
      rw [pow_succ] at b1 hbig
      push_cast at b1
      have hg₁ := hg_lo J (M + 1) hL
      push_cast at hg₁
      have hσt := mul_le_mul_of_nonneg_right hσ' ht.le
      exact scaling_upper_step σ lam D C (((J : ℝ) + 1) * (κ + J * lam)) ((σ : ℝ) ^ J)
        ((σ : ℝ) ^ M) (J * lam)
        (αE * (Real.log e₀ + J * lam) + 1 / 2 * (Real.log n₀ + J * lam) +
          αB * ((M + 1) * lam)) (αB * lam)
        (regularObjective σ n₀ e₀ J (M + 1)) (regularObjective σ n₀ e₀ J M) M (by positivity)
        (hmin M (by omega)) (by linarith [b1.1]) (by linarith [b0.2]) hg₁
        (by linarith) (by rw [hc₂] at hbig; linarith) hE3u

/-- **Eq. (12)** for the exact model description length
(`peixoto2014-hierarchical:c:bstar-exact`): over the regular hierarchies of `N = n₀ σ^J` nodes
and `E = e₀ σ^J` edges, of average degree `<k> = 2 e₀ / n₀ > 2`, every minimizing number of
blocks `B* = σ^L` is between two positive multiples of `N / ln N`, for all large `J`. -/
theorem regular_minimizer_theta (σ n₀ e₀ : ℕ) (hσ : 2 ≤ σ) (hn₀ : 0 < n₀) (hne : n₀ < e₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ J in atTop, ∀ L ≤ J,
      (∀ L' ≤ J, regularObjective σ n₀ e₀ J L ≤ regularObjective σ n₀ e₀ J L') →
        c₁ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) ≤ σ ^ L ∧
          (σ ^ L : ℝ) ≤ c₂ * (n₀ * σ ^ J / Real.log (n₀ * σ ^ J)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hev⟩ := scaling_minimizer_theta_aux σ n₀ e₀ hσ hn₀ hne
  have hσ' : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hn' : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hlam : 0 < Real.log (σ : ℝ) := Real.log_pos (by linarith)
  have hlogn : 0 ≤ Real.log (n₀ : ℝ) := Real.log_nonneg hn'
  refine ⟨c₁ / n₀, 2 * c₂ / n₀, by positivity, by positivity, ?_⟩
  have hlin : ∀ᶠ J : ℕ in atTop, Real.log n₀ ≤ J * Real.log σ :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlam).eventually_ge_atTop _
  filter_upwards [hev, hlin, eventually_ge_atTop 1] with J hJ hJl hJ1 L hL hmin
  obtain ⟨h1, h2⟩ := hJ L hL hmin
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have ht : 0 < (J : ℝ) * Real.log σ := mul_pos (by linarith) hlam
  have hlogJ : Real.log ((σ : ℝ) ^ J) = J * Real.log σ := Real.log_pow _ _
  have hP : 0 < (σ : ℝ) ^ J := by positivity
  have hlogN : Real.log ((n₀ : ℝ) * σ ^ J) = Real.log n₀ + J * Real.log σ := by
    rw [Real.log_mul (by linarith) hP.ne', hlogJ]
  have hA : 0 < Real.log n₀ + J * Real.log σ := by linarith
  have hn0 : (n₀ : ℝ) ≠ 0 := by linarith
  rw [hlogJ] at h1 h2
  rw [hlogN]
  constructor
  · calc c₁ / n₀ * (n₀ * σ ^ J / (Real.log n₀ + J * Real.log σ))
        = c₁ * ((σ : ℝ) ^ J / (Real.log n₀ + J * Real.log σ)) := by
          field_simp
      _ ≤ c₁ * ((σ : ℝ) ^ J / (J * Real.log σ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hP.le ht (by linarith)) hc₁.le
      _ ≤ σ ^ L := h1
  · calc (σ ^ L : ℝ) ≤ c₂ * ((σ : ℝ) ^ J / (J * Real.log σ)) := h2
      _ ≤ c₂ * ((σ : ℝ) ^ J / ((Real.log n₀ + J * Real.log σ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hP.le (by positivity) (by linarith)) hc₂.le
      _ = 2 * c₂ / n₀ * (n₀ * σ ^ J / (Real.log n₀ + J * Real.log σ)) := by
          field_simp

end Peixoto2014Hierarchical

end
