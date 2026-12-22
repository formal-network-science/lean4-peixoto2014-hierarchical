# Audit of the paper and the formalization

Paper: T. P. Peixoto, *Hierarchical block structures and high-resolution model selection in large
networks*, Phys. Rev. X 4, 011047 (2014), arXiv:1310.4377. The audit was made against the arXiv
LaTeX source, whose equation numbering is that of the published version: (1)–(12) in the main
text, (A1)–(A11), (B1) and (C1)–(C10) in the appendices. The paper has no numbered theorems; its
claims in running text are named by the labels of [`paper_routes.tsv`](paper_routes.tsv), all
prefixed `peixoto2014-hierarchical:`.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved, its approximations ("≃", "∼", "∝") in
  precise forms (Section 6), except what Section 9 lists: the empirical results, the figures, the
  running times, the statements without precise content, the citations that give context, the
  detectability threshold of the nested planted partition, and the sparse degree-corrected
  entropies (2), (C5)–(C7) as approximations.
- The claims E1–E3 are false as printed. Each is stated and proved in corrected form, and the
  formalization proves that the printed forms differ.
- The results the paper takes from Peixoto 2012 are proved from their formalizations: the numbers of
  graphs with given block counts from the library of the block model papers, `NetSciSbm`, and the closed
  forms of their logarithms from the formalization of Peixoto 2012, except the bound on Eq. (1),
  which is proved here by Peixoto 2012's argument (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Peixoto2014Hierarchical/Challenge.lean`](../../palomar/Peixoto2014Hierarchical/Challenge.lean), restates the main results in
  Mathlib's vocabulary.
- Every proof follows the paper's argument where the paper gives one (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: the change of the nested description length when two small blocks merge (after Fig. 3) is not the difference of Eq. (5), and the merge threshold derived from it is wrong. E2: the coefficients of Eq. (11) are wrong at the order `B ln N` that fixes `B*`; Eq. (12) holds anyway. E3: the second term of Eq. (A8) is wrong in the dense regime, and with it the comparison of the penalties of dense BMS and MDL measured from Eq. (1) |
| Gaps | none beyond the errors: the paper's derivations are computations, and every one that is right is carried out |
| Imprecise claims | the approximations of Eqs. (1), (8), (11), (A8), (C1)–(C4), of `ΔS_t = e_c ln 2` and of "both penalties become ∼ B(B + 1) ln N + N ln B" are formalized in precise forms (Section 6) |
| Missing hypotheses | none |
| Redundant hypotheses | none |
| Use of cited results | correct (Section 2) |
| Typos | E4: Eq. (6) lacks brackets; (A1) has `n_r n_r` for `n_r n_s`; (A7) has `C(n_r², ·)` for `C(n_r²/2, ·)` and a sign scope; Appendix B writes `I({x_i}, {x_i})`; the footnote on NMI writes `p_c(r)` for `p_c(s)` |

## 2. Results from prior work and how the paper uses them

### Proved in the repository

The equation numbers of Peixoto 2012 are those of its published version (Phys. Rev. E 85, 056122).

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| The number of simple graphs with given block counts, `∏_{r>s} C(n_r n_s, e_rs) ∏_r C(C(n_r,2), e_rr/2)` | the entropy `S_t = ln Ω` of the lowest level | Peixoto 2012, Eqs. (1)–(2) | [`card_simpleGraphs`](../../Peixoto2014Hierarchical/Counts.lean#L58) | [`NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/SimpleGraphs.lean#L94) |
| The number of multigraphs with given block counts, Eq. (3) | the entropy `S_m` of every upper level | Peixoto 2012, Eqs. (22)–(23) | [`card_multigraphs`](../../Peixoto2014Hierarchical/Counts.lean#L32) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/Multigraphs.lean#L61) |
| The number of directed graphs with given block counts, `∏_rs C(n_r n_s, e_rs)` | Appendix C, behind (C2) | Peixoto 2012, Eq. (8) | [`card_directedGraphs`](../../Peixoto2014Hierarchical/AppendixC.lean#L47) | [`NetworkScience.Multigraph.Directed.card_digraph_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/Directed.lean#L126) |
| The number of directed multigraphs, Eq. (C9) | Appendix C | Peixoto 2012, Eq. (27) | [`card_directedMultigraphs`](../../Peixoto2014Hierarchical/AppendixC.lean#L68) | [`NetworkScience.Multigraph.Directed.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/Directed.lean#L73) |
| `S_t ≃ (1/2) ∑ n_r n_s H_b(e_rs/(n_r n_s))`, Eqs. (1), (C1) | Eq. (5), Appendix A | Peixoto 2012, Eq. (5) | [`denseEntropyT_sub_entropyT`](../../Peixoto2014Hierarchical/Entropies.lean#L178) | Peixoto 2012's argument for its Eq. (5), the entropy bounds of each binomial coefficient ([`Real.log_choose_le_mul_binEntropy`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L285) and [`Real.mul_binEntropy_sub_log_le_log_choose`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/Basic/Analysis/SpecialFunctions/BinaryEntropy.lean#L311) of its formalization), with the `C(n_r, 2)` pairs of each block compared with `n_r²/2` directly; its error term differs from that of [`Peixoto2012.equation5`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L371): smaller for sparse diagonal blocks, larger for nearly complete ones |
| The sparse form (C3) | Section II.B.1, Appendix C | Peixoto 2012, Eq. (7) | [`sparseEntropyT_sub_denseEntropyT`](../../Peixoto2014Hierarchical/Entropies.lean#L261) | [`Peixoto2012.equation7`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L477) |
| The directed form (C2) | Appendix C | Peixoto 2012, Eqs. (8)–(9) | [`directedDenseEntropy_bounds`](../../Peixoto2014Hierarchical/AppendixC.lean#L90) | [`Peixoto2012.equation9`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L599) and [`Peixoto2012.equation8`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Count.lean#L206), for the block sizes of a labelling |
| The directed sparse form (C4) | Appendix C | Peixoto 2012, the text after its Eq. (9) | [`directedSparseEntropy_bounds`](../../Peixoto2014Hierarchical/AppendixC.lean#L123) | [`Peixoto2012.equation7_directed`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L584) |
| The integrals of Eq. (A7) | Appendix A | Guimerà, Sales-Pardo 2009; Côme, Latouche 2015 | [`log_denseIntegratedLikelihood`](../../Peixoto2014Hierarchical/AppendixA.lean#L956) | Beta integrals ([`MeasureTheory.integral_Ioo_rpow_mul_rpow_sub`](https://github.com/formal-network-science/lean4-netsci/blob/ac8322235ac11cc6cc045a5c32536273ccbc33b8/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L57)) |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The labellings with given block sizes number `M!/∏ n_r!`; the vectors of sizes, `((B, M))` | Eq. (7) | [`card_labellings_of_sizes`](../../Peixoto2014Hierarchical/ModelSelection.lean#L42), from [`ProbabilityTheory.card_countVec_eq`](https://github.com/formal-network-science/lean4-netsci/blob/ac8322235ac11cc6cc045a5c32536273ccbc33b8/NetworkScience/ForMathlib/Probability/PoissonSplitting.lean#L38) of NetworkScience; [`card_sizeVectors`](../../Peixoto2014Hierarchical/ModelSelection.lean#L35), from Mathlib's `Sym.natCard_sym_eq_multichoose` |
| The method of types, `M H - ln ((B, M)) ≤ ln(M!/∏ n_r!) ≤ M H` | Eq. (8), Appendix A | [`Finset.log_multinomial_le_mul_entropy`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/ForMathlib/Combinatorics/MethodOfTypes.lean#L152), [`Finset.mul_entropy_le_log_multinomial_add`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/ForMathlib/Combinatorics/MethodOfTypes.lean#L160) ([`NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/ForMathlib/Combinatorics/MethodOfTypes.lean)) |
| Stirling's bounds | Eqs. (8), (11), (12), Appendix A | [`Stirling.log_factorial_le_stirling`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/ForMathlib/Analysis/LogFactorial.lean#L19) ([`NetSciSbm.ForMathlib.Analysis.LogFactorial`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/ForMathlib/Analysis/LogFactorial.lean)), from Mathlib's Stirling sequence, whose lower bound is `Stirling.le_log_factorial_stirling` |
| The entropy of the Poisson law | after Eq. (9) | [`Real.hasSum_negMulLog_poisson`](../../Peixoto2014Hierarchical/Basic/Probability/Distributions/PoissonEntropy.lean#L60) ([`PoissonEntropy.lean`](../../Peixoto2014Hierarchical/Basic/Probability/Distributions/PoissonEntropy.lean)) |
| The Dirichlet integral over the simplex | Eqs. (A6), (A10)–(A11) | [`MeasureTheory.integral_lowerSimplex_rpow_of_ne`](https://github.com/formal-network-science/lean4-netsci/blob/ac8322235ac11cc6cc045a5c32536273ccbc33b8/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L278) ([`NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet`](https://github.com/formal-network-science/lean4-netsci/blob/ac8322235ac11cc6cc045a5c32536273ccbc33b8/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean)) |
| Fubini's theorem for products | Eqs. (A3)–(A5), (A7) | Mathlib's `MeasureTheory.integral_prod_mul`, `MeasureTheory.integral_fintype_prod_eq_prod` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| The ensemble counts of Peixoto 2012 | Eqs. (3), (4), (5) | correct |
| The closed forms (1), (C1)–(C4) | Eq. (5), Appendices A and C | correct as approximations for `n_r ≫ 1`, and in the sparse limit for (C3), (C4) |
| The sparse degree-corrected entropies (2), (C5), (C6) | after Eq. (9), the meta-analysis | used as closed forms; Peixoto 2012 gives no rigorous derivation of them as approximations, and Section 9 says why they are not formalized as such |
| The description length of Peixoto 2013 | Eq. (10), footnote to Eq. (9) | compared correctly, with Peixoto 2013's exact count before its approximation `E h(B(B + 1)/2E)` |
| The integrals of Guimerà, Sales-Pardo and Côme, Latouche | Eq. (A7) | correct, up to the misprints of E4 |

The other citations give context and enter no derivation: the detectability thresholds (Decelle
et al., Mossel et al., Nadakuditi and Newman, Peixoto 2013 on eigenvalues), the resolution limit of
modularity (Fortunato, Barthélemy; Lancichinetti, Fortunato), the scaling `B* ∼ √N` of the flat
model (Peixoto 2013), the inference algorithm (Peixoto 2014, "Efficient Monte Carlo"), and the
empirical data sets.

## 3. Errors and gaps in the paper

### E1. The merge of two small blocks (Section II.B.1, after Fig. 3)

The paper considers two isolated blocks of `n_c` nodes and `e_c/2` edges each, beside a remaining
network whose lowest level has `B` blocks and whose next level has `B_1`, with the hierarchy of
Fig. 3(d), and writes (TeX lines 744–747):

> after some manipulations we obtain `ΔΣ_nested = ΔS_t + ln n_c - ln ((3, e_c)) + ln(B+1) - ln(B+N-1) - ln(B_1+B+2)`

This is not the difference of Eq. (5). Merging changes the lowest level's entropy by `ΔS_t`, the
next level's entropy by `-ln ((3, e_c))`, the lowest partition term by
`ln(B+1) - ln(M+B+1) - ln C(2n_c, n_c)` and the next level's partition term by
`ln 2 - ln(B+B_1+2)`, with `M = N + 2n_c` nodes in all. Read with `N` and `B` those of the
remaining network, as its term `ln(B+1)` requires, the printed expression lacks
`-ln C(2n_c, n_c) ≈ -2n_c ln 2`, the price of describing which of the `2n_c` nodes belong to which
small block, and the `ln 2` of the next level's partition term, has `ln n_c` in their place, and has
`-ln(B+N-1)` for `-ln(N+2n_c+B+1)`. (Read with `N` and `B` the totals `M` and `B + 2`, its node term
is exact, and `ln(B+1)` and `-ln(B_1+B+2)` are off instead; the missing `-ln C(2n_c, n_c)` remains
under either reading.) It always exceeds the exact change, by about `2 n_c ln 2`, and can have the opposite sign:
with `B = 4`, `B_1 = 2`, remaining blocks of 1000 nodes, `n_c = 1000` and `e_c = 400`, the exact
change is `-1121.3` and the printed one `+267.6` with the exact `ΔS_t = 280.7` (from `ln Ω_t`), and
`-1124.8` and `+264.1` with the paper's `ΔS_t = e_c ln 2`. In the regime of Fig. 3
(`n_c = e_c/5`) at `N = 10^5`, with the exact `ΔS_t`, both are positive for every feasible `e_c` up
to 5000 and every `B_1 ≤ B ≤ 10^5` (for `e_c = 40`, `B = 4`, `B_1 = 2`: `16.4` and `27.3`).
[`numerics/merge.py`](numerics/merge.py) computes these values.

The paper's conclusions in the same paragraph hold for the exact change: it does not involve the
number of edges of the remaining network, and it depends on `N` and `B` only through logarithms.
The threshold does not: the paper's `e*_c ≈ [ln(B+N) - ln n_c]/ln 2` comes from the printed
expression, and also drops its `ln[(e_c+2)(e_c+1)]`. From the exact change, when `B_1 ≤ B`, the
blocks are kept apart when `ΔS_t - ln C(2n_c, n_c) - ln[(e_c+2)(e_c+1)] - ln(M+B) > 0` and merged
when it is below `-2 ln 2`. With `ΔS_t ≈ e_c ln 2` the threshold is
`(e_c - 2n_c) ln 2 ≈ ln(M+B) + O(ln e_c)`: up to these logarithms, two blocks are kept apart only
when their average internal degree `e_c/n_c` is above 2. For example, with `B = 4`, `B_1 = 2`,
`n_c = 1000` and `N = 10^6`, `e_c = 2000` gives `ΔΣ = -18.1` and `e_c = 2500` gives `+329.0`.

In Lean: [`descriptionLength_merge`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L492) (the exact change, [`mergeDelta`](../../palomar/Peixoto2014Hierarchical/Challenge.lean#L242)), [`descriptionLength_merge_eq`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L521)
(no dependence on the edges), [`mergeDelta_lt_printed`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L550), [`mergeDelta_approx`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L599), [`mergeDelta_neg_of`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L636),
[`mergeDelta_pos_of`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L645).

### E2. Eq. (11) and the number of detectable blocks (Section II.B.1)

For a regular hierarchy `B_l = σ^{L-l}` over `B` isolated blocks the paper writes (TeX 552–556)

> `Σ ≃ ((σ, 2)) B/(σ - 1) ln E + (σ/2) B ln B + N ln B - E ln min(B, B_true)`, where `B_l ≫ σ` was assumed, together with `L ≫ 1`

and concludes `B* ∝ N/ln N` (Eq. (12)) from its minimizer. The paper gives no derivation of
Eq. (11). The model description length of the regular hierarchy, computed exactly from Eqs. (3),
(6), (7), is

`N ln B + ((σ + 2)/2) B ln E + (1/2) B ln N + ((3 - σ²)/(2(σ - 1))) B ln B + O(B + (L + 1) ln(N + E + 1))`.

The coefficient of `B ln B` is `(3 - σ²)/(2(σ - 1))` (`-1/2`, `-3/2`, `-13/6` for `σ = 2, 3, 4`),
not `σ/2`, and the terms in `B ln E`, `B ln N` and `B ln B` together carry `σ/(σ - 1)` per `B ln N`
where Eq. (11) carries `σ²/(σ - 1)`: for blocks of fixed size, the model terms of Eq. (11) exceed
the exact ones by `σ B ln B + o(B ln B)` as `B` grows. The exact computation points to two sources:
`ln ((K, m)) ≈ (K - 1) ln m - ln (K - 1)!`, not `K ln m`, and the partition terms of the upper
levels, `σ B_l ln B_l`, of the same order as the terms kept. Peixoto 2017 (arXiv:1610.02703, the
text before its Eq. (72)) states the same estimate, "keeping only the leading terms",
`ln P(e) ≈ -B σ(σ + 1) ln E/(2(σ - 1))`, which counts `K ln m`.

Eq. (12) holds anyway, for Eq. (11) as printed and for the exact description length, with
different constants. For Eq. (11), `B* ln N/N → (<k>/2 - 1)(σ - 1)/σ²`. For the exact description
length, `B*` is between two positive multiples of `N/ln N` for every average degree `<k> > 2`, and
the continuous analysis of its leading terms gives the constant `(<k>/2 - 1)(σ - 1)/σ`. Peixoto
2017's Eq. (73) prints a third constant, `B_max = (σ - 1)(<k> - 2)/(σ(σ + 1)) × N/ln N`, from the
same `K ln m` approximation.

In Lean: [`printedDL_minimizer_tendsto`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L275) (Eq. (12) for Eq. (11), whose
minimizer exists: [`printedDL_exists_isMinOn`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L82)), [`regularModelDL_expansion`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L724) (the
exact expansion), [`printedDL_sub_regularModelDL_tendsto`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L803) (the difference `σ B ln B`),
[`regular_minimizer_theta`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L1189) (Eq. (12) for the exact description length).

### E3. The second term of Eq. (A8)

The paper approximates the integrated likelihood of the dense model (TeX 1299–1302), "assuming
`n_r ≫ 1`":

> `ln P(G | {b_i}, B) ≃ -(1/2) ∑_rs n_r n_s H_b(e_rs/(n_r n_s)) - (B + 1) ∑_r ln n_r`

By Eq. (A7), `ln P = -∑_{r ≥ s} [ln C(M_rs, m_rs) + ln(M_rs + 1)]` with `M_rs` the numbers of node
pairs. Stirling gives `ln C(M, m) = M H_b(m/M) - (1/2) ln(2π M p(1 - p)) + o(1)` for a fraction
`p = m/M` inside `(0, 1)`, so in the dense regime, where the edge fractions stay inside `(0, 1)`,
the second term is `-((B + 1)/2) ∑_r ln n_r`, half the printed one. The printed coefficient holds
when `ln m_rs = o(ln M_rs)`, or the same for `M_rs - m_rs`; in the sparse regime `m_rs ∝ n_r` the
coefficient is `3(B + 1)/4`. The first term, the leading one, is right.

The paper's next claim, that the penalties of dense BMS and of MDL "both become
`∼ B(B + 1) ln N + N ln B`", follows from the printed coefficient with Eq. (1) as the reference
entropy. With the corrected coefficient and the same reference, the `ln N` term of the dense BMS
penalty is `B(B + 1)/2`, half of MDL's. The claim holds when the penalty is measured from the exact
entropy `∑_{r ≥ s} ln C(M_rs, m_rs)`, from which Eq. (A7) puts the dense BMS penalty at
`∑_{r ≥ s} ln(M_rs + 1)` exactly; the formalization measures it so (Section 6).

In Lean: [`denseIntegratedLikelihood_dense_tendsto`](../../Peixoto2014Hierarchical/AppendixA.lean#L1149) (the limit `-B(B + 1)/2` per `ln m` for blocks
of `m` nodes), [`denseIntegratedLikelihood_bounds`](../../Peixoto2014Hierarchical/AppendixA.lean#L1001) (the two-sided bound), [`sum_log_pairCounts`](../../Peixoto2014Hierarchical/AppendixA.lean#L1022).

### E4. Typos

- Eq. (6) reads `L_t = ∑_{l=1}^L S_m(e^l, n^l) + L^{l-1}_t`, with `l` free in the last term. The
  next sentence ("how to partition the nodes of the current level into `B_l` blocks, which
  corresponds to the term `L^l_t` in the equation above") makes the partition term part of each
  level: `∑_{l=1}^L [S_m(e^l, n^l) + L^{l-1}_t]`.
- Eq. (A1) has the exponent `(n_r n_r - e_rs)/2` for `(n_r n_s - e_rs)/2`; only the latter gives the
  maximum `-S_t` of Eq. (1).
- Eq. (A7) has `ln C(n_r², e_rr/2)` for `ln C(n_r²/2, e_rr/2)` (the Beta integral of (A1)'s diagonal
  factor, consistent with the printed `ln(n_r²/2 + 1)`; a generalized binomial coefficient when
  `n_r` is odd), and `-∑ ln C + ln(M + 1)` for `-∑ [ln C + ln(M + 1)]`.
- Appendix B writes `I({x_i}, {x_i})` for `I({x_i}, {y_i})`.
- The footnote defining NMI writes `p_b(r) p_c(r)` for `p_b(r) p_c(s)`.

## 4. Missing hypotheses

None.

## 5. Redundant hypotheses

None.

## 6. How the formalization reads the paper

- **Networks and partitions.** A network at a level of the hierarchy is a matrix of edge
  multiplicities on `Fin n` whose diagonal counts each self-loop twice; a partition is a labelling
  `Fin n → Fin B`, blocks may be empty (Eq. (7) counts compositions with empty parts). The block
  matrix [`blockMatrix`](../../palomar/Peixoto2014Hierarchical/Challenge.lean#L70) is the paper's `e_rs`, twice the edges when `r = s`, so the block matrices of
  successive levels are aggregates of one another ([`blockMatrix_comp`](../../Peixoto2014Hierarchical/Model.lean#L34)). [`Bridges.lean`](../../Peixoto2014Hierarchical/Bridges.lean) identifies
  these with the core of the collection's library `NetworkScience`: block sizes, block edges, and
  the successive quotient multigraphs ([`blockMatrix_blockMatrix_adj_eq_adj_quotient_quotient`](../../Peixoto2014Hierarchical/Bridges.lean#L39)).
- **Hierarchies.** `Hierarchy n` is a chain of labellings from `n` nodes up. The description length
  (5)–(7) requires `B_L = 1` ([`Hierarchy.Complete`](../../palomar/Peixoto2014Hierarchical/Challenge.lean#L119)), and Section II.A's `B_l ≤ B_{l-1}` is
  [`Hierarchy.Nonincreasing`](../../palomar/Peixoto2014Hierarchical/Challenge.lean#L125). The comparison `min Σ ≤ min Σ_{L=1}` is over these hierarchies, and
  the moves of Section III connect them through such hierarchies.
- **Entropies.** `S_t` and `S_m` are the logarithms of the numbers of graphs, `ln Ω` (the paper's
  definition in Section II.A); Eqs. (1) and (C3) are approximations of `S_t`, formalized as bounds.
  Eq. (2) enters only through its closed form.
- **The approximations.** Each "≃" is read as an explicit bound or a limit in the regime the paper
  names:
  - Eq. (1): `0 ≤ (1) - ln Ω_t ≤ ∑_{r ≥ s} ln(M_rs + 1) + ∑_r δ_r`, with `δ_r` the error of the
    `n_r²/2` pairs of a block, at most `(n_r/2) ln(C(n_r,2)/(C(n_r,2) - e_rr/2))`;
  - (C3): `0 ≤ (C3) - (1) ≤ (1/2) ∑ e_rs²/(n_r n_s)`;
  - Eq. (8): `B_{l-1} H ≤ L^l_t ≤ B_{l-1} H + ln ((B_l, B_{l-1}))`;
  - "`L^l_t` can be much smaller for nonuniform partitions": a family with `L^l_t / (B_{l-1} ln B_l) → 0`;
  - `ΔS_t = e_c ln 2`: the limit `e_c ln 4 - ln C(e_c, e_c/2)` as `n_c → ∞`, within `ln(e_c + 1)` of `e_c ln 2`;
  - Eq. (11): the exact expansion of E2; Eq. (12): the limit for Eq. (11) as printed, and bounds by
    multiples of `N/ln N` for the exact description length over `B = σ^L`;
  - "`S_t ≃ -E ln B`, ignoring additive constants": exact in the sparse form (C3) for perfectly
    detected, uniformly merged and evenly subdivided planted partitions;
  - (A8): the bounds and the dense limit of E3; the maximum of (A9) "`≃ -S_t`": within
    `ln ((K, E))` below `-ln Ω`;
  - "both penalties become `∼ B(B + 1) ln N + N ln B`": with the dense BMS penalty measured from the
    exact entropy ([`penaltyBMS`](../../Peixoto2014Hierarchical/AppendixA.lean#L1501)), `(penalty - N ln B)/ln N` tends to `B(B + 1) - 2 + (B - 1)/2` for
    MDL and `B(B + 1) + (B - 1)/2` for dense BMS, as `N → ∞` with `B` fixed and `ln E/ln N → 2`.
- **Eq. (12).** The paper minimizes Eq. (11) over a real `B`; the formal statement is about every
  minimizer over `B > 0`. For the exact description length, `B` ranges over `σ^L`, the network has
  `N = n₀ σ^J` nodes and `E = e₀ σ^J` edges with `e₀ > n₀` (every rational average degree above 2),
  and the entropy is the paper's `S_t ≃ -E ln B`.
- **The merge (E1).** The configuration of Fig. 3(d) is a hierarchy whose lowest level has the
  remaining `B` blocks and the two small ones, and whose next level puts the two small blocks alone
  in a block; the levels above are arbitrary.
- **Section IV.** "They generate the same networks" is about the hierarchies inferred in the
  experiment. Its mathematical content is Eq. (5) itself: the network enters `Σ` only through the
  entropy of the lowest level, so two hierarchies with the same lowest level differ in `Σ` by their
  model description lengths, immediately from the definition ([`descriptionLength_sub_of_same_lowest`](../../Peixoto2014Hierarchical/Benchmarks.lean#L25)).
- **Bayesian model selection.** The flat Dirichlet law on `K` probabilities is `(K - 1)!` times
  Lebesgue measure on all coordinates but one ([`simplexIntegral`](../../palomar/Peixoto2014Hierarchical/Challenge.lean#L194)). The integrated likelihood (A5)
  is the product of the two integrals of (A4), equal to the joint integral (A3)
  ([`integratedLikelihood_eq_joint`](../../Peixoto2014Hierarchical/AppendixA.lean#L1474)). The Challenge states Appendix A's conclusion as
  `P(G, {b_i} | B) = exp(-Σ_{L=1})` ([`integratedLikelihood_eq_exp`](../../Peixoto2014Hierarchical/AppendixA.lean#L1462)), which includes `P > 0`.
- **Degree-corrected comparisons.** "`S_c + L_c = S_t + L_t`" holds exactly between the sparse closed
  forms (2) and (C3) with Poisson degree laws; "a shorter description length" for other laws is the
  identity with `-∑_r n_r KL(p^r ‖ Poisson)`, strictly negative for laws of finite support.

Corrections of the paper's statements: E1, E2 and E3, and the misprints of E4.

## 7. Departures from the paper's proofs

None. Where the paper gives an argument (the counts behind Eq. (7), Eq. (10), the merge, the
Bayesian integrals and their comparison with Eq. (10), the Poisson computation after Eq. (9)), the
formal proof follows it; for E1 the paper's computation is carried out and gives a different
result. Where the paper asserts a claim without an argument, the formal proof is the standard one,
named in its docstring: the method of types for Eq. (8), the log-sum and Gibbs inequalities for the
claims on maxima and refinements, the conditional entropies for the variation of information, and
deletes and inserts for the moves of Section III. Eqs. (11) and (12) are proved by computing the
description length of the regular hierarchy exactly and bounding each level: the paper states
Eq. (11) without a derivation, and its coefficients are wrong (E2).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean): every result depends only on the
standard axioms ([`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice), [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)). Labels are those of
[`paper_routes.tsv`](paper_routes.tsv), without the prefix `peixoto2014-hierarchical:`.

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `c:consistency` | [`sum_blockSizes`](../../Peixoto2014Hierarchical/Model.lean#L50), [`sum_blockMatrix`](../../Peixoto2014Hierarchical/Model.lean#L57), [`levelTotals`](../../Peixoto2014Hierarchical/Model.lean#L82) | – |
| `c:trivial-min` | [`nestedEntropy_singletons_le`](../../Peixoto2014Hierarchical/Model.lean#L178) | – |
| `eq:sm` | [`card_multigraphs`](../../Peixoto2014Hierarchical/Counts.lean#L32) | [`NetworkScience.Multigraph.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/Multigraphs.lean#L61) |
| `c:omega-t` | [`card_simpleGraphs`](../../Peixoto2014Hierarchical/Counts.lean#L58) | [`NetworkScience.Multigraph.card_simpleGraph_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/SimpleGraphs.lean#L94) |
| `c:sizes-count` | [`card_sizeVectors`](../../Peixoto2014Hierarchical/ModelSelection.lean#L35) | – |
| `c:partition-count` | [`card_labellings_of_sizes`](../../Peixoto2014Hierarchical/ModelSelection.lean#L42) | – |
| `eq:dli` | [`partitionDL_eq_log_card`](../../Peixoto2014Hierarchical/ModelSelection.lean#L53) | – |
| `c:uniform-code` | [`log_card_labellings`](../../Peixoto2014Hierarchical/ModelSelection.lean#L75) | – |
| `eq:dli-approx` | [`partitionDL_bounds`](../../Peixoto2014Hierarchical/ModelSelection.lean#L87), [`log_multichoose_le`](../../Peixoto2014Hierarchical/ModelSelection.lean#L127) | – |
| `c:uniform-recover` | [`partitionDL_of_uniform`](../../Peixoto2014Hierarchical/ModelSelection.lean#L158) | – |
| `c:much-smaller` | [`partitionDL_skewed_div_tendsto`](../../Peixoto2014Hierarchical/ModelSelection.lean#L237) | – |
| `c:poisson` | [`degreeDL_poisson`](../../Peixoto2014Hierarchical/ModelSelection.lean#L294) | – |
| `c:poisson-equal` | [`sparse_dc_poisson`](../../Peixoto2014Hierarchical/ModelSelection.lean#L392) | – |
| `c:dc-shorter` | [`sparse_dc_eq_sub_kl`](../../Peixoto2014Hierarchical/ModelSelection.lean#L470), [`sparse_dc_lt`](../../Peixoto2014Hierarchical/ModelSelection.lean#L527) | – |
| `c:lt-lt-lc` | [`degreeDL_poisson_pos`](../../Peixoto2014Hierarchical/ModelSelection.lean#L577) | – |
| `c:upper-bound-2013` | [`degreeDL_le_peixoto2013`](../../Peixoto2014Hierarchical/ModelSelection.lean#L599) | – |
| `c:sc-constant` | [`sparseEntropyC_sub`](../../Peixoto2014Hierarchical/ModelSelection.lean#L687) | – |
| `eq:dl_flat` | [`descriptionLength_flat`](../../Peixoto2014Hierarchical/ModelSelection.lean#L704) | – |
| `c:only-difference` | [`flatModelDL_sub_peixoto2013`](../../Peixoto2014Hierarchical/ModelSelection.lean#L729) | – |
| `c:min-nested-le-flat` | [`iInf_descriptionLength_le_iInf_flat`](../../Peixoto2014Hierarchical/ModelSelection.lean#L770) | – |
| `c:pp-total` | [`sum_ppMatrix`](../../Peixoto2014Hierarchical/ResolutionLimit/PlantedPartition.lean#L34) | – |
| `c:pp-c1` | [`ppThreshold_one`](../../Peixoto2014Hierarchical/ResolutionLimit/PlantedPartition.lean#L47) | – |
| `c:pp-entropy` | [`sparseEntropyT_pp`](../../Peixoto2014Hierarchical/ResolutionLimit/PlantedPartition.lean#L56), [`sparseEntropyT_pp_subdivided`](../../Peixoto2014Hierarchical/ResolutionLimit/PlantedPartition.lean#L87) | – |
| `c:strong-threshold` | [`strong_threshold`](../../Peixoto2014Hierarchical/ResolutionLimit/PlantedPartition.lean#L125) | – |
| `c:merge` | [`descriptionLength_merge`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L492) | – |
| `c:merge-E` | [`descriptionLength_merge_eq`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L521) | – |
| `c:merge-printed` | [`mergeDelta_lt_printed`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L550) | – |
| `c:merge-approx` | [`mergeDelta_approx`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L599) | – |
| `c:merge-threshold` | [`mergeDelta_neg_of`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L636), [`mergeDelta_pos_of`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L645) | – |
| `c:dS-merge` | [`mergeEntropy_tendsto`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L708), [`log_two_mul_le_mergeEntropyLimit`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L738) | – |
| `c:merge-flat` | [`flatModelDL_merge`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L775) | – |
| `c:merge-flat-dense` | [`flatMergeDelta_strictAnti_edges`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L787), [`flatMergeDelta_strictAnti_nodes`](../../Peixoto2014Hierarchical/ResolutionLimit/Merge.lean#L807) | – |
| `eq:bstar` | [`printedDL_minimizer_tendsto`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L275), [`printedDL_exists_isMinOn`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L82) | – |
| `c:dl-opt-exact` | [`regularModelDL_expansion`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L724) | – |
| `c:dl-opt-printed` | [`printedDL_sub_regularModelDL_tendsto`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L803) | – |
| `c:bstar-exact` | [`regular_minimizer_theta`](../../Peixoto2014Hierarchical/ResolutionLimit/Scaling.lean#L1189) | – |
| `c:moves-construct` | [`Move.reachable`](../../Peixoto2014Hierarchical/Algorithm.lean#L63), [`Move.reachable_nonincreasing`](../../Peixoto2014Hierarchical/Algorithm.lean#L103) | – |
| `c:resize-local` | [`descriptionLength_resize`](../../Peixoto2014Hierarchical/Algorithm.lean#L123), [`descriptionLength_resize_top`](../../Peixoto2014Hierarchical/Algorithm.lean#L143), [`levelDL_resize`](../../Peixoto2014Hierarchical/Algorithm.lean#L156) | – |
| `c:same-networks` | [`descriptionLength_sub_of_same_lowest`](../../Peixoto2014Hierarchical/Benchmarks.lean#L25) | – |
| `eq:st` | [`denseEntropyT_sub_entropyT`](../../Peixoto2014Hierarchical/Entropies.lean#L178) | – |
| `eq:st_s_a` | [`sparseEntropyT_sub_denseEntropyT`](../../Peixoto2014Hierarchical/Entropies.lean#L261) | [`Peixoto2012.equation7`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L477) |
| `c:bern-max` | [`denseLikelihood_isGreatest`](../../Peixoto2014Hierarchical/AppendixA.lean#L763) | – |
| `c:refine-likelihood` | [`denseEntropyT_le_comp`](../../Peixoto2014Hierarchical/AppendixA.lean#L796) | – |
| `eq:A7` | [`log_denseIntegratedLikelihood`](../../Peixoto2014Hierarchical/AppendixA.lean#L956) | – |
| `eq:bms_dense` | [`denseIntegratedLikelihood_bounds`](../../Peixoto2014Hierarchical/AppendixA.lean#L1001), [`sum_log_pairCounts`](../../Peixoto2014Hierarchical/AppendixA.lean#L1022), [`denseIntegratedLikelihood_dense_tendsto`](../../Peixoto2014Hierarchical/AppendixA.lean#L1149) | – |
| `c:dense-degree` | [`avgDegree_half`](../../Peixoto2014Hierarchical/AppendixA.lean#L1254) | – |
| `eq:il_summary` | [`integratedLikelihood_eq_joint`](../../Peixoto2014Hierarchical/AppendixA.lean#L1474) | – |
| `eq:A6` | [`log_partitionPrior`](../../Peixoto2014Hierarchical/AppendixA.lean#L1279) | – |
| `c:sparse-max` | [`sparseLikelihood_max_bounds`](../../Peixoto2014Hierarchical/AppendixA.lean#L1308) | – |
| `eq:bms_sparse` | [`sparseIntegratedLikelihood`](../../Peixoto2014Hierarchical/AppendixA.lean#L1378) | – |
| `c:bms-equals-mdl` | [`log_integratedLikelihood`](../../Peixoto2014Hierarchical/AppendixA.lean#L1415), [`integratedLikelihood_eq_exp`](../../Peixoto2014Hierarchical/AppendixA.lean#L1462) | – |
| `c:dense-penalties` | [`penalty_mdl_tendsto`](../../Peixoto2014Hierarchical/AppendixA.lean#L1509), [`penalty_bms_tendsto`](../../Peixoto2014Hierarchical/AppendixA.lean#L1552) | – |
| `c:vi-zero` | [`variationOfInformation_nonneg`](../../Peixoto2014Hierarchical/AppendixB.lean#L153), [`variationOfInformation_eq_zero_iff`](../../Peixoto2014Hierarchical/AppendixB.lean#L165) | – |
| `eq:smd_a` | [`card_directedMultigraphs`](../../Peixoto2014Hierarchical/AppendixC.lean#L68) | [`NetworkScience.Multigraph.Directed.card_blockEdges_eq`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/67df6ce4e570d1261fe1878b2ca0fa84a6592713/NetSciSbm/Count/Directed.lean#L73) |
| `eq:std_a` | [`directedDenseEntropy_bounds`](../../Peixoto2014Hierarchical/AppendixC.lean#L90) | [`Peixoto2012.equation8`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Count.lean#L206), [`Peixoto2012.equation9`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L599) |
| `eq:std_s_a` | [`directedSparseEntropy_bounds`](../../Peixoto2014Hierarchical/AppendixC.lean#L123) | [`Peixoto2012.equation7_directed`](https://github.com/formal-network-science/lean4-peixoto2012/blob/3cc24a9f07591f6a3145a044a63b229dfe99e604/Peixoto2012/SimpleGraphs/Standard.lean#L584) |

The route check compares each proof with the results that the paper's derivation uses; every
difference is recorded in [`route_differences.tsv`](route_differences.tsv) with its reason. Most
come from Eqs. (3), (7), (10) and (C3) being definitions: the proofs use the formulas, and the
theorems that carry the equations' labels are their counting interpretations.

## 9. Not formalized

- The empirical and numerical results: the figures, the benchmarks of Section IV and Appendix B,
  the empirical networks of Section V and the meta-analysis.
- The detectability threshold of the nested planted partition, `<k> = [(B_0 - 1)/(c B_0 - 1)]^2`
  (Section IV), which the paper obtains "via spectral methods" from Peixoto 2013 and the literature
  on the planted partition model. Detectability thresholds are outside this formalization, like the
  other citations that give context.
- The algorithm's running times, `O(N ln² N)` and `O(B_{l-1} ln² B_{l-1})`, and its behaviour
  ("tends to find consistent hierarchies").
- The sparse degree-corrected entropies (2), (C5), (C6) and the sparse condition (C7) as
  approximations of the logarithm of the number of graphs with given degrees and block counts:
  Peixoto 2012 gives no rigorous derivation of them, and no argument of this paper uses them beyond
  their closed forms.
- Statements without precise content: the interpretation of the nested model as a hierarchical
  Bayesian model, the recovery of Clauset et al.'s hierarchical random graph as a special case,
  the rough scaling "`∼ B² ln E + N ln B`" of the flat description length, and the scaling
  `e*_c ∼ √N` of the flat merge read from Fig. 3.
- The citations that give context (Section 2).

## 10. The paper in the literature

Searched on 2026-12-19 (web search, from the paper's references and its title; the APS page of the
article was not checked directly), and from the paper's own account.

### Before the paper

- **Block models.** The stochastic block model goes back to Holland, Laskey and Leinhardt (Social
  Networks 5, 109–137, 1983); the degree-corrected variant used at the lowest level is Karrer and
  Newman's (Phys. Rev. E 83, 016107, 2011), formalized in the collection (lean4-karrer2011).
- **Ensemble entropies.** Peixoto (Phys. Rev. E 85, 056122, 2012) computes the entropies of block
  model ensembles: the counts behind Eqs. (1) and (3) (its Eqs. (1)–(2) and (22)–(23)), and the
  closed forms the paper uses (Section 2). It is formalized in the collection (lean4-peixoto2012),
  and its counts in `NetSciSbm`.
- **Minimum description length.** Rosvall and Bergstrom (PNAS 104, 7327, 2007) select modular
  structure by compression; Peixoto (Phys. Rev. Lett. 110, 148701, 2013) gives the description
  length of the flat block model and the limit `B_max ∼ √N`, which this paper overcomes. The flat
  description length is recovered here with the partition code of Eq. (7) (Eq. (10)).
- **Resolution limits.** Fortunato and Barthélemy (PNAS 104, 36, 2007) show that modularity may fail
  to resolve modules below `√(2E)` edges; Lancichinetti and Fortunato (Phys. Rev. E 84, 066122,
  2011) show that scale parameters do not remove the limit.
- **Hierarchical models.** Clauset, Moore and Newman (Nature 453, 98, 2008) fit dendrograms; Sales-Pardo
  et al. (PNAS 104, 15224, 2007) and Rosvall and Bergstrom (PLoS ONE 6, e18209, 2011) find
  multilevel modules. The nested model does not impose a binary tree or assortativity.
- **Bayesian model selection.** Guimerà and Sales-Pardo (PNAS 106, 22073, 2009) and Côme and Latouche
  (Statistical Modelling 15(6), 2015; arXiv:1303.2962) integrate the dense likelihood with flat
  priors (Eq. (A7)).

### Concurrent work

- Peixoto, *Efficient Monte Carlo and greedy heuristic for the inference of stochastic block
  models* (Phys. Rev. E 89, 012804, 2014), the algorithm that the inference of Section III uses at
  each level.
- Kawamoto and Rosvall, *Estimating the resolution limit of the map equation in community
  detection* ([arXiv:1402.4385](https://arxiv.org/abs/1402.4385); Phys. Rev. E 91, 012809, 2015), the
  same question for the map equation, by another method.

### Since the paper

- Peixoto, *Model selection and hypothesis testing for large-scale network models with overlapping
  groups* (Phys. Rev. X 5, 011033, 2015; [arXiv:1409.3059](https://arxiv.org/abs/1409.3059)), applies
  minimum description length and posterior odds to block models with overlapping groups.
- Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block model*
  ([arXiv:1610.02703](https://arxiv.org/abs/1610.02703); Phys. Rev. E 95, 012317, 2017), recasts the
  nested model as a Bayesian hierarchy of priors and hyperpriors, with partition priors over
  nonempty blocks; it is the form that graph-tool's `NestedBlockState` implements. Its Eqs.
  (72)–(73) restate Eqs. (11)–(12) for its uniform hierarchy, keeping only the `B ln E` term of
  Eq. (11), and print `B_max = (σ - 1)(<k> - 2)/(σ(σ + 1)) × N/ln N` (E2).
- Peixoto, *Bayesian stochastic blockmodeling* ([arXiv:1705.10225](https://arxiv.org/abs/1705.10225);
  a chapter of *Advances in Network Clustering and Blockmodeling*, Wiley, 2019), reviews the nested
  model and its resolution against the flat model's `B_max ∝ √N`.
- Zhang and Peixoto, *Statistical inference of assortative community structures*
  (Phys. Rev. Research 2, 043271, 2020), a model without the resolution limit of modularity.
- Papamichalis and Ruane, *Evidence thresholds of collapsed structured block models*
  ([arXiv:2601.02828](https://arxiv.org/abs/2601.02828), version 2, 2026), cite the paper as
  removing the resolution limit of the flat description length, and report exact description
  lengths of a ring of cliques on which its nested prior keeps the cliques that independent block
  priors merge.
- Rigorous results on hierarchical block models: Lyzinski, Tang, Athreya, Park and Priebe
  (IEEE Trans. Netw. Sci. Eng. 4(1), 13–26, 2017) detect and classify the subgraphs of a
  hierarchical stochastic block model; Li, Lei, Bhattacharyya, Van den Berge, Sarkar, Bickel and
  Levina (J. Amer. Statist. Assoc. 117, 951–968, 2022) prove that recursive bipartitioning recovers
  the tree of a binary-tree block model. Neither gives a rigorous form of Eq. (12) or of the merge
  threshold.

No erratum, correction or counterexample to the paper was found.

### Formalizations

None of this paper or of its main results was found before this one. The collection of which
this formalization is part formalizes Peixoto 2012 (lean4-peixoto2012), whose results this one uses
(Section 2), and Karrer and Newman 2011 (lean4-karrer2011); Peixoto 2017 is in progress
(lean4-peixoto2017).

## 11. What's next

### Open directions

- **The resolution of the nested model without its idealizations.** Eq. (12) rests on the entropy
  `S_t ≃ -E ln min(B, B_true)` and on a regular hierarchy. A statement to aim for: for the planted
  partition with `B_true ≤ c N/ln N` blocks, `c` small enough depending on `<k>`, and `<k> > 2`, the
  hierarchy minimizing the exact description length (5) recovers `B_true` with high probability. It
  needs the exact entropies of merged and subdivided partitions of a random network, and a bound
  over all hierarchies rather than the regular ones.
- **The merge threshold.** With the exact change of E1, the threshold `(e_c - 2n_c) ln 2 ≈ ln(M + B)`
  depends on the average internal degree of the small blocks; a sharp statement for random blocks
  needs the distribution of `ΔS_t`.
- **The degree-corrected entropies.** Peixoto 2012 gives no rigorous derivation of (2), (C5)–(C7);
  an asymptotic enumeration of graphs with given degrees and block counts, in the regime (C7), would
  make the degree-corrected description length exact.

### Simpler proofs

None for the paper's own arguments, which are computations. For the claims the paper asserts
without an argument, the formalization's arguments are short: the reachability of every hierarchy
goes through the one-level hierarchy, by deletes and their inverse inserts; the bounds of Eq. (8)
are the method of types, exact rather than asymptotic.

### The formalization

- [`Peixoto2014Hierarchical/Basic/`](../../Peixoto2014Hierarchical/Basic) holds the general
  mathematics that only this paper needs, the entropy of the Poisson law, in Mathlib's namespaces
  and on Mathlib only. The method of types and Stirling's bounds with the half-logarithm are in the
  library of the block model papers (`NetSciSbm.ForMathlib`). The Dirichlet integral over the simplex and the Dirichlet law, written for this
  paper, are in the collection's library ([`NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet`](https://github.com/formal-network-science/lean4-netsci/blob/ac8322235ac11cc6cc045a5c32536273ccbc33b8/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean)), which other papers share.
- [`Peixoto2014Hierarchical/External/Peixoto2013/`](../../Peixoto2014Hierarchical/External/Peixoto2013)
  states the description lengths of Peixoto 2013 that the paper compares with, for a formalization
  of that paper to bridge to.
- The degree-corrected nested model, the directed nested model, and the algorithm's moves as an
  optimization (its termination) are not formalized beyond what the paper claims.
