# Peixoto 2013

Peixoto, *Parsimonious module inference in large networks*, Phys. Rev. Lett. **110**, 148701
(2013), <https://doi.org/10.1103/PhysRevLett.110.148701>.

[`DescriptionLength.lean`](DescriptionLength.lean) states, in the namespace
`External.Peixoto2013`, the two description lengths of the flat block model that later papers
compare with:

- `modelDLt B N E`, the logarithm of the number of block matrices of `E` edges among `B` blocks,
  `((((B, 2)), E))`, times the number `B^N` of partitions of `N` nodes into `B` blocks (the
  text before the paper's Eq. (lt); the equation itself approximates this logarithm for
  `E ≫ 1`);
- `degreeDL N K p`, the degree term `-N ∑_k p_k ln p_k` of its Eq. (lc).

These are definitions; no result of the paper is used.
