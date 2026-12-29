> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Induced Saturation of V_3 and Lambda_3 (Standalone Lean 4.37.1)

A standalone, zero-import, zero-Mathlib Lean `4.37.1` proof improving the lower bound on the induced poset saturation numbers of `V_3` and its order dual `Lambda_3`:

```
n + 2 <= sat*(n, V_3) = sat*(n, Lambda_3) <= 2n   for all n >= 2
```

and proving exact tightness `2n <= |F|` whenever the empty set belongs to `F` (for all `n >= 1`), together with the matching `2n` upper-bound construction.

## Context and Prior Art

The poset `V_3` has 4 elements `{a, b, c, d}` with `a < b`, `a < c`, `a < d`, and `{b, c, d}` pairwise incomparable (an antichain `A_3`). `Lambda_3` is its order dual.

| Result | Lower bound | Upper bound |
| --- | --- | --- |
| Ferrara et al. (2017, `arXiv:1701.03010`) | `log2(n)` | `2n` |
| Freschi, Piga, Sharifzadeh, Treglown (2022/2023, `arXiv:2207.03974`) | `2 * sqrt(n)` | `2n` |
| Brownlie and Jaffe (July 2025, `arXiv:2507.08353v2`) | `n / 2` | `2n` |
| Janzer (remark in `arXiv:2509.10294v1`, Sep 2025) | `n + 1` (for all `V_k`, `k >= 2`) | `2n` |
| **This repository (Lean 4.37.1)** | **`n + 2` for all `n >= 2` (`2n` if `empty in F`, `n >= 1`)** | **`2n`** |

This strictly improves both Brownlie and Jaffe (`n + 2` vs `n / 2`, `> 2x` for every `n >= 2`) and Janzer's remark in `arXiv:2509.10294v1` (`n + 2` vs `n + 1`, plus exact `2n` whenever `empty in F`).

**Open question:** Determining whether `sat*(n, V_3) = 2n` holds for all `V_3`-saturated families when `empty not in F` remains open.

## Proof Overview

1. **Upper bound (`V3Exact.twoChainsFam_v3_sat`):** For all `n >= 1`, two maximal chains sharing only `{empty, [n]}` form an induced-`V_3`-saturated family of size `2n`.
2. **Case `empty in F` (`V3Exact.empty_mem_v3Sat_ge_2n`):** Removing `empty` leaves an `A_3`-free family, which is covered by two chains `C_1, C_2` (`two_chains_of_a3Free`). Extending `C_1` to `ch_1 = {empty, [n]} union C_1` and setting `ch_2 = {empty, [n]} union (F \ ch_1)` forces every step in both chains to have gap size 1, yielding `|F| >= (n + 1) + (n + 1) - 2 = 2n` for all `n >= 1`.
3. **Case `empty not in F` (`V3Exact.no_empty_v3Sat_ge_n_add_2`):**
   - Build a covering chain `[n] = X_0 > X_1 > ... > X_k = S` down to an inclusion-minimal member `S` of `F` (Lemma 3 of `arXiv:2507.08353v2`), recording `Z_i in F` with `Z_i \ X_{t+1} = {i}` for each `i in [n] \ S`, and witnesses `Q_i, R_i in F` whenever `|X_t \ X_{t+1}| >= 2`.
   - For each `j in S`, let `F_j = {W in F : S \ W = {j}}` (nonempty by Lemma 5 of `arXiv:2507.08353v2`). If `F_j` meets `{Z_i}`, choose `i_j` minimizing the gap level `lv(i_j) = n - |X_t|`. Not both `Q_{i_j}` and `R_{i_j}` can contain `j` (else `{S, Q_{i_j}, R_{i_j}, X_{t+1}}` forms an induced `V_3` in `F`), so at least one `W_j in {Q_{i_j}, R_{i_j}}` lies in `F_j` and escapes both `{Z_i}` and the chain.
   - Thus `{S}`, `{Z_i : i not in S}`, and `{W_j : j in S}` give `n + 1` distinct sets in `F`. An extra set escapes all three: `X_t` if any gap has size `>= 2`; a second set outside the chain from Lemma 5 if all gaps have size 1 and `|S| >= 2`; or two sets of an `A_3` outside the chain if all gaps have size 1 and `|S| = 1`. Hence `|F| >= n + 2`.
4. **Order duality (`V3Exact.sat_Lambda3_ge_n_add_2`):** Set complement maps `Lambda_3`-saturated families bijectively to `V_3`-saturated families of the same size.

## Main Theorems (`V3SatLower.lean`)

| Theorem | Axioms |
| --- | --- |
| `V3Exact.isV3_gives_embedding` | none (0 axioms) |
| `V3Exact.isLambda3_gives_embedding` | none (0 axioms) |
| `V3Exact.twoChainsFam_v3_sat` | `[propext, Classical.choice, Quot.sound]` |
| `V3Exact.empty_mem_v3Sat_ge_2n` | `[propext, Classical.choice, Quot.sound]` |
| `V3Exact.no_empty_v3Sat_ge_n_add_2` | `[propext, Classical.choice, Quot.sound]` |
| `V3Exact.sat_V3_ge_n_add_2` | `[propext, Classical.choice, Quot.sound]` |
| `V3Exact.sat_V3_n1` | `[propext, Classical.choice, Quot.sound]` |
| `V3Exact.sat_Lambda3_ge_n_add_2` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false V3SatLower.lean
```

- Zero imports, zero Mathlib, zero `Std`, zero `set_option`, zero `sorry`, zero `native_decide`.
- Exits `0` with `0` errors and `0` warnings.
- `V3SatLower.lean`: `2,762` lines, `138,775` bytes, SHA-256 `109aa140c33886e028776269626ccc9b9b9018cfb314f645cee748c554d2c63f`.

## Author and License

Author: Jarett Dunn (`@staccoverflow`)
License: MIT (see `LICENSE`)
