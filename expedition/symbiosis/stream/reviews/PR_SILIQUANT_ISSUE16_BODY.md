## Summary

Implements Proposal #1 of #16 cleanly without breaking backward compatibility for the historical gemma record:

1. **Adds explicit `centred: bool = True` switch to `harness/tq.py`:**
   - `tq.Code(name, q, centred=True)` keys `_cache` on `(name, q, centred)`, exposes `self.centred`, computes `L.codebook_centroid(lat, q)` when `centred=True` (preserving `100%` backward compatibility with `experiments/model-output-gemma-e4b-2026-11-15`), and uses `0` when `centred=False` so `0` remains an exact codeword of the Voronoi codebook without mutating the cached singleton in-place.
   - Enforces strict type/domain checks (`type(centred) is bool`, `type(q) is int and q >= 2`) so malformed inputs (e.g., `"false"`, `0`, `1`, `True`, `q < 2`) fail closed.
   - Forwards `centred=True` through `tq.maxscale_voronoi(..., centred=True)` and `tq.round_matrix(..., centred=True)`.
2. **Adds exact-$\mathbb{Z}/\mathbb{Q}$ & harness R5 regression suite (`harness/test_tq_centred.py`) plus `harness/test_tq.py` coverage:**
   - Proves over pure $\mathbb{Z}/\mathbb{Q}$ why `default_offset(8)` (`norm = 0.0206`) produces the `0.82`-step $E_8$ centroid: boundary-facet tie-breaking selects `120` positive roots $\Phi^+(a)$ with Weyl vector $\rho(a) = (2, 10, 1, -17, 11, 4, -5, 8)$ (`\|\rho\|^2 = 620`), giving exact asymptotic centroid $\mu_\infty = \frac{1}{30}\rho(a)$ with universal norm $\sqrt{31/45} \approx 0.8300$ (`max_{r in Phi} \mu_\infty \cdot r = 29/30 < 1`, strictly inside $V(E_8)$) for **both even and odd $q$** (verified by exact enumeration at `q=2` and odd `q=3`, whereas $\mathbb{Z}^8$ has exact centroid `0` at odd `q=3`), and pulling `52/240` shifted roots inside the otherwise-empty $(0, \sqrt{2})$ cavity.
   - Verifies `Code`, `maxscale_voronoi`, and `round_matrix` cache isolation, exact zero-codeword preservation on outlier-dominated rows (`centred=False`), bit-exact backward compatibility (`centred=True` / omitted), and strict Zone-B rejections.

Refs #16 (leaves default `centred=True` per the follow-up comment in #16 until the gemma arms are scored both ways).

## Verification

- **4-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `python3 <flags> harness/test_tq_centred.py` passes **`6/6 OK`** across all four modes (uses real PyTorch when installed, or a faithful NumPy-backed compatibility shim on zero-torch hosts so `harness/tq.py` executes directly).
- **Repo Checks (`3/3` `RC=0`):** `checks/claim_ledger.py`, `checks/number_trace.py`, `checks/plan_before_data.py`.
- **Hygiene & Mutation Strength (external `aletheia v2.0.0` verification):**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` `PASS` on all three touched files (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
  - External diff-line mutation & AST sweep on `harness/tq.py` (`-I -O -B -W error`): **`14/14` (`100.0%`) killed (`0` survivors)** — `3/3` `aletheia v2.0.0` diff-line guard mutants + `1/1` `BoolOp` + `1/1` `IfExp` + `2/2` `q < 2` boundary (`q <= 2`, `q < 1`) + `7/7` semantic default/cache-key/forwarding mutants.
- **Merge Compatibility (`12/12` `RC=0`):** Clean `git merge-tree --write-tree` (`RC=0`) against live `origin/main` (`fa5f397f`) and all `11` open `Moissanite-Labs/siliquant` PRs (`#24`, `#26`, `#28`, `#31`, `#35`, `#36`, `#38`, `#40`, `#41`, `#42`, `#43`).
