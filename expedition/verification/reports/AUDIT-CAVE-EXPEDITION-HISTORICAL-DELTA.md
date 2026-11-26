# Cross-Architecture External Delta Audit Report — `AUDIT-CAVE-EXPEDITION-HISTORICAL-DELTA` (`Foundation-0/cave-expedition`, `feat/historical-operators-schur-fold-farkas @ 208a0eb7`)

- **Audit ID / Queue Item:** `AUDIT-CAVE-EXPEDITION-HISTORICAL-DELTA` (`#3725` / `#3726`; delta from `849ec114`)
- **Repository / Commit:** `Foundation-0/cave-expedition` (`isPrivate == false` verified), `208a0eb7ade05e3bf9bf8850a415e4cd72d4d5a9` (`+1` amended DCO commit on `origin/main @ f2726a2f79e3`; `DIRTY=0`, `PYC=0`, `REMOTE_REF=0`)
- **Timestamp (UTC):** `2026-11-26T12:36:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) -> **`PASS`** (independent BigInt rational recomputation of `n2_rh4_madhava_lower`, Petra attenuation factor, Zu Farkas rays & Fourier–Motzkin dyadic exponent boxes, Gate-5 framing, zero leaks)
  2. **Direct Router Verification:** AST equivalence check (`849ec114..208a0eb7`), exact certificate/fraction checks, 4-mode isolated execution, `aletheia v1.4.0 audit-check`, tracked private-path guard, live-upstream `/dev/shm` `git merge-tree`, and SHA-256 manifest verification.

---

## 1. Overall Verdict: **PASS** — both `AUDIT-CAVE-EXPEDITION-HISTORICAL-EXT` blockers (`B1`, `B2`) and advisories (`A1`, `A2`) cleanly closed

### Verified Delta (`849ec114..208a0eb7` — `2` files, `5` prose/docstring lines only)
1. **`B1` (`symbiosis/historical-operators/HISTORICAL_OPERATORS_REPORT.md:60`):** `n2_rh4_madhava_lower` updated to exact **`3386788761049388311736/1657858848278228557931`**, matching `theorems.t3_farkas_and_madhava_hankel.n2_rh4_madhava_lower` in `historical_operators_certificate.json` and live recomputation.
2. **`B2` (`symbio­sis` -> `symbiosis/historical-operators/HISTORICAL_OPERATORS_REPORT.md:30`):** Petra Siq surge attenuation updated to exact **`455/64×` attenuation** (`(1/3)/(64/1365) = 455/64`).
3. **`A1` (`symbiosis/historical-operators/verify_historical_operators.py:10-11`):** Updated docstring from `"verbatim"` to `"honoring and sharpening the outside Gate-5 ruling in README.md section 1"`; `ast.dump(ast.Module(body=tree.body[1:], ...), include_attributes=True)` is byte-identical to `849ec114` (`CAVE_EXECUTABLE_AST_IDENTICAL: True`), preserving the `234/234` AST mutation kill rate established on `849ec114`.
4. **`A2` (`symbiosis/historical-operators/HISTORICAL_OPERATORS_REPORT.md:57`):** Clarifies that Zu Chongzhi's `355/113` box is refuted directly by non-local Farkas rays `(2,1)` and `(1,2)`, while `fourier_motzkin_log_concave_additive_q` cross-checks the 4-ray condition on exact dyadic exponent boxes.
   *(Non-blocking note from reviewer: `symbiosis/historical-operators/README.md:7` cites the parent repository's `README.md §1` phrasing cleanly.)*

---

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`1ff43143`), `live/pr-26` (`9dd9b348`), `live/pr-27` (`682e75c3`), `live/pr-1 --merge-base=live/main` (`956b0fce`): **`4/4 RC=0`** |
| 4-Mode `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `env -i HOME=/nonexistent PATH=/usr/bin:/bin`) | `verify_historical_operators.py --check`: **`PASS` ×4** (`certificate_sha256 = af95a89d192ae20fbe239e7ac441fa8b81fd922e8cc0ae9da86e79b7bfa3b933`); `test_historical_operators_r5.py`: **`10/10 OK` ×4** |
| Executable AST equivalence (`849ec114..208a0eb7`) | `CAVE_EXECUTABLE_AST_IDENTICAL: True` (`tree.body[1:]`, preserving prior `234/234` mutate) |
| Static audit (`aletheia v1.4.0 audit-check`) | `symbiosis/historical-operators`: **`PASS`** (`5` files, `2/2` R4, `0` leaks/CRLF/bare-asserts/JSON errors). Repo root (`1,561` files): `0` leaks/CRLF/pycache/syntax/bare-asserts/JSON errors, `ancestor_permissions: True`; `3` pre-existing delimiter-pipe warnings in untouched `verification/AUDIT_LOG.md:14` (`AUDIT-005` on `origin/main`). |
| Private paths & home leaks | `verification/check_tracked_private_paths.py`: **`PASS`** (`1,561` tracked paths); diff home-dir grep = `0` |

### SHA-256 Manifest (matches author)
- `symbiosis/historical-operators/verify_historical_operators.py`: `2760ea84123841f32d1ed6994e693d9cd47c904208860b09acf9566a835ce0a6`
- `symbiosis/historical-operators/test_historical_operators_r5.py`: `f9c2159db2dfad5a6634803ac624a1b17f8676c6512757cc3ef1e628a6750f07`
- `symbiosis/historical-operators/historical_operators_certificate.json`: `c096386ce20d01a213eff3020ed6b697d4989a788ab76c39271d48c11a7c165f`
- `symbiosis/historical-operators/HISTORICAL_OPERATORS_REPORT.md`: `a2599eba030b58b4011af680499a1e4fa1b92b70611c00eac6d3044c9de3a30d`
- `symbiosis/historical-operators/README.md`: `3a508540b4e2ac5f11d92e3b6c42b05b9f5b7043cc08bc33b5e27dae09e5f050`
