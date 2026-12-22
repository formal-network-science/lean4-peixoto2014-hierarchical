# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper, asked for its formalization in the
  repository shared with other papers on the stochastic block model, and decided how its false
  claims and its approximations are formalized.
- Formalization: Claude Code 2.1.353 (VS Code extension) with Claude Opus 5.5
  (`claude-opus-5-5`), in one session and its sub-agents, from scratch (no draft).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, and
  the conventions of the collection rooted at lean4-netsci.
- Review: no person has reviewed the proofs. Independent sub-agents of the same model checked the
  statements against the TeX source (before the proofs, recomputing the two errors found by then),
  the proofs against the paper's arguments, the report's findings and literature, and the revision
  that applied those reviews.

## First formalization (2026-12-19)

How it was made:

- The main session read the paper and the papers it cites (Peixoto 2012 and 2013), wrote the
  inventory, found the errors E1 and E2 by recomputing the paper's derivations numerically, asked
  the maintainer how to formalize them and the approximations, and wrote every statement, the
  Challenge and the routes of the paper's claims.
- An independent sub-agent reviewed the statements against the TeX source; it confirmed E1 and E2
  and found E3, which the maintainer decided to formalize in corrected form. The reviewed
  statements are the baseline of the proofs.
- Sub-agents proved, each in a git worktree of its own: the Dirichlet integral (shared with the
  formalizations of Karrer and Newman 2011 and of Peixoto 2017 in the same repository), the
  general lemmas (the method of types, the counts of labellings, Stirling's bounds, the Poisson
  entropy), and, in parallel, Section II.B, the merge and the planted partition, Eqs. (11)–(12),
  Appendix A, and the entropies with Appendices B and C. The main session proved Sections II.A and
  III, most of the planted partition facts, and the counts, from the formalization of Peixoto 2012
  in the same repository.
- The main session integrated the work, checked every statement against the baseline, ran the
  audit, the route check and Comparator, and wrote the documents; independent sub-agents compared
  the proofs with the paper and checked the report.
- The main session applied the two reviews. From the proof review: Eq. (12) for the exact
  description length was generalized from an integer half-degree to every average degree above 2;
  theorems were added for the difference between the printed and the exact Eq. (11), the positivity
  of the integrated likelihood and its joint-integral form; and the bounds cited from Peixoto 2012
  were derived from that paper's formalization. From the report review: corrections to E1–E3, to the
  reading of Eq. (6), to the citations and to the literature, and the Section IV claims. A last
  independent review of that revision corrected a claim that the bound on Eq. (1) is sharper than
  Peixoto 2012's, and the presentation of the Section IV remark.

Figures, from 2026-12-19 16:19 PST to the commit that completes [`REPORT.md`](REPORT.md), from the session
transcripts:

- elapsed time: 4.1 h;
- sub-agents: 13, at most 5 running at once, 3.8 h of work in all;
- sub-agents: 799 tool calls; 1.51M output tokens, 3.28M input tokens, 133M cache reads;
- main session: 387 tool calls; 0.75M output tokens, 1.97M input tokens, 198M cache reads;
- model calls: Claude Opus 5.5 only (383 in the main session, 758 by sub-agents).

The figures leave out the time the maintainer spent answering questions, and the work of the other
sessions in the repository (Peixoto 2012, Karrer and Newman 2011, Peixoto 2017), whose results this
formalization uses or shares.

## After the report, and the move to a repository of its own (2026-12-19)

- The follow-up papers, which stay private, were finished and checked independently, and a web
  fetch by a sub-agent of Claude Haiku 5.5 (`claude-haiku-5-5`) confirmed a 2026 paper that cites
  this one, now in the report's literature.
- When the maintainer decided that each paper of the collection has a repository of its own, the
  formalization moved from lean4-sbm to this repository. The Dirichlet integral went unchanged to
  the collection's library `NetworkScience`, and so did the counts of graphs with given block
  counts, from the formalization of Peixoto 2012; the counts are now taken from `NetworkScience`
  through bridges written for the move, and the closed forms of their logarithms from
  lean4-peixoto2012. The main session made the move and reran the build, the audit, the route
  check, Comparator and Palomar's local checks. No statement of the paper changed.

Figures, from the commit that completed the report to the commit that completes the move:

- elapsed time: 0.7 h;
- sub-agents: 3, one at a time, 0.4 h of work in all, 66 tool calls;
- main session: about 90 tool calls;
- model calls: Claude Opus 5.5, and Claude Haiku 5.5 for one web fetch.

## The library of the block model papers (2026-12-21)

The counts of graphs with given block counts moved from the root library to
[lean4-netsci-sbm](https://github.com/formal-network-science/lean4-netsci-sbm), the library of the
papers on the stochastic block model. The method of types and the bounds of factorials and of
multiset coefficients, which several of these papers had proved separately, have one copy there. The
session that coordinates these papers (Claude Code with Claude Opus 5.6, `claude-opus-5-6`) made
this library take them from it. The statements of the paper's results did not change.
