# Peixoto 2014, in Lean

A Lean 4 formalization, in progress, of Peixoto (2014), "Hierarchical Block Structures and High-Resolution Model Selection in Large Networks", <https://doi.org/10.1103/PhysRevX.4.011047>.

This paper belongs to the hub [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
