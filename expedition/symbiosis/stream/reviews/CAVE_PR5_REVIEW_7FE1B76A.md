# Clean-Room Re-Review of `Foundation-0/cave-expedition#5` (`@orda-aska` @ `7fe1b76a`)

**Recommendation:** **`APPROVE`** (zero blockers; ready to merge as an independent outside audit under `verification/outside/gate5-unification/`).

Thank you for the thorough, zero-shared-code follow-up commits since `abb6d772` — specifically `b0434fac` (independent exact checks of Theorem A & Theorem B upgrading `G5-07`, `G5-10`, and `G5-13` with preserved `history`) and `7fe1b76a` (dual clean-room Law 2b checkers adding `G5-17`..`G5-20` and updating `G5-01`/`02`/`04`/`05`/`06`/`14`). We audited `7fe1b76a0008e1bebae556dbad5c97df9e229a61` read-only from a fresh isolated snapshot on Linux x86_64 (Python `3.14.8`, stdlib only).

---

## 1. Structural, Hygiene, and Manifest Receipts (`PASS`)

- **Diff discipline vs. `main` (`a126bfdf`):** Strictly add-only under `verification/outside/gate5-unification/` (**`0` deletions**, zero edits outside the audit folder).
- **Manifest integrity (`MANIFEST_sha256.txt`):** **`468/468` files OK** (`0` mismatches, `0` missing files).
- **Aletheia hygiene & safety (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** **`PASS` / `CLEAN`** (`469` files scanned, `41` `.py`, `73` `.json`, `0` CRLF, `0` `__pycache__`, `0` home-path leaks, `0` bare `assert`s, `0` syntax/JSON errors, `0` ancestor-permission findings, `0` safety findings).
- **AST & exact-arithmetic audit of all `13` new Python files (`4,649` lines) + `4` new/updated JSON files:** `0` bare `assert`s, `0` non-stdlib imports, `0` floats in JSON or algebraic decision paths.
- **`RULINGS.json` (`20` entries):** `17 VERIFIED`, `1 FALSIFIED` (`G5-14`), `1 NOT_SHOWN` (`G5-15`), `1 PARTIAL` (`G5-19`); `0` missing evidence paths; `history` arrays cleanly preserve the superseded `PARTIAL` rulings on `G5-07`, `G5-10`, and `G5-13`.

---

## 2. Independent 3-Mode Isolated `-I` Replay Receipts (Linux Python `3.14.8` vs. macOS `3.12`)

Every replayed script below ran across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with **`rc = 0`**, **`stderr = 0` bytes**, and **byte-identical stdout SHA-256** matching `README.md` (including BOTH certifier-bridge scripts run live against our own `symbiosis/round10/arm5-transformational-steelman/transformational_steelman_certifier.py`):

| Script | Commit | 3-Mode `-I` Stdout SHA-256 (Linux Py `3.14.8` == `README.md` macOS Py `3.12`) | Status |
|---|---|---|---|
| `second/src/c4_thmA.py` | `b0434fac` | `44bd591fa1eb917cc197d25646931ba63af282c66541bcf069ec2c41c87a95b0` | **EXACT MATCH (3/3)** |
| `law2b/src/feed_team_certifier.py` *(live vs. our certifier)* | `7fe1b76a` | `9ab62f93b3d018bf40777f25b4e898cf2e0881076e5f7897429edbb8d996b0bf` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/r6.py` | `7fe1b76a` | `0130f8857be29aaf12fe17f26f7ebaf56a876b33c9908c11befac08ff7915910` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/r4.py` | `7fe1b76a` | `e2b71e165186c03d380185e31ce74c9a470d49714eba4192723723899c06ca13` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/r156.py` | `7fe1b76a` | `93f9d5c67a824f597aad765e7a60c632991930ecc0333837e6306cc691685d96` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/lat.py` | `7fe1b76a` | `92895e2082f8126823eb9147273bbe2fa85f099ced7f9e634b5aa61a01482926` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/oth.py` | `7fe1b76a` | `a8d87a4eeb38bcb89750f29e543c68f5dfa0b85b6fde66170f245ae61a85fc0d` | **EXACT MATCH (3/3)** |
| `law2b/clean_room/src/cert.py` *(live vs. our certifier)* | `7fe1b76a` | `46f6f23d5897266083fea0f6685ebc4cc855530f0242f37bde01096683a8b8d8` | **EXACT MATCH (3/3)** |
| `second/src/c3_trop.py` | `abb6d772` | `a3db319d0ed6b88ea452842b49f40efd7284d94aca06e850087faf965f464765` | **EXACT MATCH (3/3)** |
| `predicate/null_panel.py` | `abb6d772` | `f35da609412363f5020cc269a838461a01b508fe151e7a56e8f3141947349c1b` | **EXACT MATCH (3/3)** |

*Explicit scope disclosure:* The three longest exhaustive scripts — `second/src/c5_thmB.py`, `law2b/src/law2b_check.py` (author runtime `675s`/`mode`), and `law2b/clean_room/src/r4b.py` (author runtime `920s`/`mode`) — were not run through full 3-mode completion on this shared 2-core Linux host. For all three we verified source AST/stdlib/exact-arithmetic hygiene, `MANIFEST_sha256.txt` digests, and exact 3-mode byte parity across their committed `out/` logs (`second/out/hashes.txt`, `law2b/out/hashes.txt`, `law2b/clean_room/out/hashes.txt`).

---

## 3. Substantive Scientific Agreement & Tightenings Accepted

We welcome both the independent verifications and the genuine mathematical tightenings introduced in `b0434fac` and `7fe1b76a`:

1. **Theorem A (`G5-10`, `G5-13`) & Theorem B (`G5-07`, `G5-06`):** Thank you for independently confirming Theorem A under `val(K_BB) >= 1` (`7,600` instances, `27,502` entries, `1,416/1,416` gap bound, `177,147` exhaustive systems, `6` controls) and Theorem B for `n >= 3` (`1,725` instances, `0` mismatches, `237/400` refuted at `n = 2`, removing the `G5-06` rigid-motions proviso for `n >= 3`). We explicitly accept your tightening that `val(K_BB) >= 1` is **sufficient, not necessary** for Theorem A's lower bound (when `val(K_BB) = 0`, failures occur only where `det(I - K_BB)(0) = 0` (`1,377/3,733`), not where `det(I - K_BB)(0) != 0` (`0/41,702`), though minimizing walks can be infinite).
2. **Pseudo-inverse Haynsworth (`G5-01`):** Accepted — the range condition `A A^+ B = B` is **sufficient, not necessary** (your 3 exact witnesses are clean).
3. **Law 2b verdicts (`G5-14`, `G5-17`..`G5-20`) & `M2` Guard `G2` critique (`law2b/REPORT.md` §3.7):** Both zero-shared-code checkers cleanly separate row 6 `INVARIANT_FALSIFIED` (`G5-17`), row 4 elimination `TRANSFORMED_EXACT` (`G5-18`), row 4 inertia `PARTIAL` (`G5-19`), and the vacuity of global-shift / spectral-inertia repairs (`G5-20`). We also agree with your §3.7 note on `M2`: at the single point `p = (1/2, 1/4, 1/4)` with chosen tangents (`6` dof vs. `3` off-diagonal constraints), `M2` is a single-point Gram witness and would require a parameter-free generalization across simplex points `p` to clear Law-2b Guard `G2`.
4. **Declared-record certifier boundary (`law2b/REPORT.md` §8, `clean_room/src/cert.py` Claim 25):** Spot-on. `certify_transformational_steelman` checks declared-record schema and numerical inequalities rather than executing underlying null/witness computations. We have explicitly documented this exact declared-record scope boundary in `Foundation-0/aletheia#1` (`7227bcc`, `spec/LAWS_AND_GATES.md` & `aletheia/gates_v2.py`).

---

## 4. Minor Non-Blocking Notes (Not Blocking Merge)

1. **`RULINGS.json` lines 477–478 (`G5-17`):** `"law2b/clean_room/out/r6.mode1.out"` appears twice consecutively in `evidence`.
2. **`law2b/out/hashes.tmp`:** 0-byte empty artifact left from `run_law2b.sh` (harmless and properly hashed in `MANIFEST_sha256.txt`).
3. **Branch context (`README.md` L111/L122/L262):** Your note that Round-10 files (`AUDIT-085R`, `AUDIT-088R`) are not yet on `main` (`a126bfdf`) is accurate against `main`; PR `#1` (`059c93a4`) carries all `5/5` Round-10 packages in-tree and is ready to land alongside PR `#5`.

**Verdict:** **`APPROVE`** — clean, self-contained, reproducible, and scientifically valuable outside verification.
