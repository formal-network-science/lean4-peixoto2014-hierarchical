#!/usr/bin/env python3
"""The change of the nested description length when two small blocks merge (finding E1).

Evaluates the exact change `mergeDelta` (Peixoto2014Hierarchical/Defs.lean) and the
expression printed after Fig. 3 (`printedMergeDelta`), with the exact entropy change
`mergeEntropy` (from ln Omega_t) or with the paper's approximation `Delta S_t = e_c ln 2`.

    python3 docs/Peixoto2014Hierarchical/numerics/merge.py
"""

from math import comb, lgamma, log


def log_choose(n, k):
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def log_multichoose(n, k):
    return log_choose(n + k - 1, k)


def merge_entropy(nc, ec):
    """ln Omega_t of one block of 2 n_c nodes and e_c edges, minus that of two blocks of n_c
    nodes and e_c / 2 edges each."""
    return log_choose(comb(2 * nc, 2), ec) - 2 * log_choose(comb(nc, 2), ec // 2)


def merge_delta(B, B1, M, nc, ec, dS):
    """The exact change: B remaining blocks, B1 blocks at the next level, M nodes in all."""
    return (dS - log_multichoose(3, ec) + log(B + 1) - log(M + B + 1) - log(B + B1 + 2)
            + log(2) - log_choose(2 * nc, nc))


def printed_merge_delta(B, B1, N, nc, ec, dS):
    """The printed expression, with N the nodes of the remaining network."""
    return (dS + log(nc) - log_multichoose(3, ec) + log(B + 1) - log(B + N - 1)
            - log(B1 + B + 2))


def main():
    B, B1 = 4, 2
    print("Example of the report: B = 4, B_1 = 2, remaining blocks of 1000 nodes, "
          "n_c = 1000, e_c = 400")
    N, nc, ec = 4000, 1000, 400
    M = N + 2 * nc
    for name, dS in [("exact Delta S_t", merge_entropy(nc, ec)), ("e_c ln 2", ec * log(2))]:
        print(f"  {name:16s} = {dS:9.2f}: exact change {merge_delta(B, B1, M, nc, ec, dS):9.2f}, "
              f"printed {printed_merge_delta(B, B1, N, nc, ec, dS):9.2f}")
    print("The regime of Fig. 3, n_c = e_c / 5, N = 10^5 (exact Delta S_t), B = 4, B_1 = 2:")
    N = 10 ** 5
    for ec in [30, 40, 80, 200, 1000, 5000]:
        nc = ec // 5
        dS = merge_entropy(nc, ec)
        print(f"  e_c = {ec:5d}: exact change {merge_delta(B, B1, N + 2 * nc, nc, ec, dS):9.2f}, "
              f"printed {printed_merge_delta(B, B1, N, nc, ec, dS):9.2f}")
    # For B_1 <= B, ln(B + 1) - ln(B + B_1 + 2) >= -ln 2 with equality at B_1 = B, and the other
    # terms that involve B decrease in B; so over B_1 <= B <= Bmax both expressions are smallest
    # at B_1 = B = Bmax.
    Bmax = 10 ** 5
    feasible = [ec for ec in range(30, 5001, 10) if ec // 2 <= comb(ec // 5, 2)]
    lo_exact = min(merge_delta(Bmax, Bmax, N + 2 * (ec // 5), ec // 5, ec,
                               merge_entropy(ec // 5, ec)) for ec in feasible)
    lo_printed = min(printed_merge_delta(Bmax, Bmax, N, ec // 5, ec, merge_entropy(ec // 5, ec))
                     for ec in feasible)
    print(f"  over feasible e_c in [30, 5000] (step 10) and B_1 <= B <= 10^5: smallest exact change "
          f"{lo_exact:.2f}, smallest printed {lo_printed:.2f}")
    print("Average internal degree e_c / n_c near 2, n_c = 1000, N = 10^6 (exact Delta S_t), "
          "B = 4, B_1 = 2:")
    N, nc = 10 ** 6, 1000
    for ec in [2000, 2500]:
        dS = merge_entropy(nc, ec)
        print(f"  e_c = {ec:5d}: exact change {merge_delta(B, B1, N + 2 * nc, nc, ec, dS):9.2f}")


if __name__ == "__main__":
    main()
