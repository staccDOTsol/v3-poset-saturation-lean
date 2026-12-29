# Changelog

## 2026-12-29T15:02:56Z - Cite Janzer's `n + 1` remark in `arXiv:2509.10294v1`

- **Summary:** Added citation in `README.md` to Barnabas Janzer's remark in `arXiv:2509.10294v1` (Sep 2025) giving `sat*(n, V_k) >= n + 1` for all `k >= 2`, clarifying that `V3SatLower.lean` strictly improves both `arXiv:2507.08353v2` (`n / 2`) and `arXiv:2509.10294v1` (`n + 1`) to `n + 2` for all `n >= 2` (and exact `2n` when `empty in F`).
- **Changed files:** Updated `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`. `V3SatLower.lean` and `LICENSE` untouched byte-for-byte.
- **Metric delta:** Documentation only (`0` proof changes); `V3SatLower.lean` SHA-256 unchanged (`109aa140c33886e028776269626ccc9b9b9018cfb314f645cee748c554d2c63f`).
- **Verification status:** `SHA256SUMS.txt` regenerated and checked `4/4 OK`; hygiene clean (`EM=0`, `EN=0`, zero forbidden tokens).

## 2026-12-29T14:50:51Z - Initial standalone proof of `n + 2 <= sat*(n, V_3) = sat*(n, Lambda_3) <= 2n`

- **Summary:** Published standalone zero-import, zero-Mathlib Lean `4.37.1` proof establishing `n + 2 <= sat*(n, V_3) = sat*(n, Lambda_3) <= 2n` for all `n >= 2`, exact `2n <= |F|` whenever `empty in F` (`n >= 1`), `sat_V3_n1` (`2 <= |F|` for `n = 1`), and the matching `2n` upper-bound construction `twoChainsFam_v3_sat` (`n >= 1`). Exact `sat*(n, V_3) = 2n` for `empty not in F` remains open.
- **Changed files:** Added `V3SatLower.lean`, `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Lower bound on `sat*(n, V_3)` and `sat*(n, Lambda_3)` improved from `n / 2` (Brownlie and Jaffe, July 2025, `arXiv:2507.08353v2`) to `n + 2` for all `n >= 2` (`> 2x` improvement; exact `2n` when `empty in F`). `V3SatLower.lean`: `2,762` lines, `138,775` bytes, SHA-256 `109aa140c33886e028776269626ccc9b9b9018cfb314f645cee748c554d2c63f`.
- **Verification status:** `elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false V3SatLower.lean` exits `0` with `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`. All `8/8` headline theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`isV3_gives_embedding` and `isLambda3_gives_embedding`: `0` axioms). Independent double-review passed with zero nits prior to publication.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
