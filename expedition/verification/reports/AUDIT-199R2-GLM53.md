# External Delta Re-Audit Report: `AUDIT-199R2` on Frozen `Track S99` R2 (`track-s99-optifab-5org-convergence/`)

- **Report ID:** `AUDIT-199R2-GLM53`
- **Date (UTC):** `2026-11-25T09:26Z`
- **Auditor Provenance:** Zhipu **GLM 5.3** (`zai-glm-5-3` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s99-optifab-5org-convergence/` (`8` frozen files; `4/8` core R1 files untouched + `4/8` R2 updates)
- **Verdict:** **`VERIFIED`** (`8/8` manifest exact; `18/18` live Lean 4.36.0; `7/7` upstream pins; `6/6 ×3` `-I` replay; `S99-VER-01..03` + `S99-NOTE-02` closed live; `1,190/1,190` payload forgery probes rejected)
- **Directory Hygiene Post-Run:** Exact `8` files unchanged (`TREE_DELTA=NONE`), `0` `__pycache__`, `0` `/tmp` scratch

---

# AUDIT-199R2 — Delta Re-Audit of Track S99 R2

## Verdict: VERIFIED

All 8 frozen files hash-identical to the manifest, all 4 verification gates green, 3-mode replay 6/6, all reachable R1 blocker closures confirmed live, 1190/1190 payload forgery probes rejected, directory byte-clean. Two sub-items verified via the frozen R5 suite replay rather than my independent probe (noted below). No FALSIFIED or PARTIAL findings.

## Frozen state (live receipts, batch 1)

| File | SHA-256 (live = manifest) | Perm |
|---|---|---|
| OptiFabFiveOrgConvergence.lean | `dea818157f634fd3...beac485` | 644 |
| lakefile.toml | `d4a8183d2caaa2f4...feb3759e0a` | 644 |
| lean-toolchain | `582a63f8f9c51280...e1c29b774a` | 644 |
| s99_optifab_convergence_certificate.json | `05728e67f902b610...0de6c85305` | **600 (0o600 as claimed)** |
| s99_optifab_convergence_oracle.py | `4f8efc7dfea22139...6e14911ae` | 644 |
| verify_s99_optifab_convergence.py | `ba62adce8bad6bac...1faa05cee` | 644 |
| test_s99_optifab_convergence_r5.py | `f2d53f3609bee095...5d83e549c` | 644 |
| REPORT.md | `b611defeb033cf12...3900c165b` | 644 |

## Verification gates

- `--standalone | cmp -s`: **STANDALONE_BIT_IDENTICAL** (byte-exact vs frozen certificate)
- `--check`: **RC=0**, `PASS ... cert_sha256=ccab2dcf72bc3c49 lean_live=True thms=18`
- `--verify-lean`: **RC=0**, `PASS_LEAN thms=18 sha256=dea818157f634fd3` (matches frozen Lean file)
- `--verify-upstream [REDACTED_SECRET:unix_home_path]/Projects/expedition`: **RC=0**, `PASS_UPSTREAM matched=7/7` (S51,S53,S58,S61,S83,S86,S94 pins)
- 3-mode replay (`-I -B`, `-I -O -B`, `-I -B -W error`): **all RC=0, PASS_R5 tests=6/6 skips=0**

## R1 blocker closure (live probe receipts)

- **S99-VER-01** — `MAX_INT_DIGITS=620` live (`verify_s99_optifab_convergence.py:41`); cap enforced at `:176` inside `_parse_q_strict` (`:168`); 620-digit ACCEPT; 621-digit and 5000-digit num and den all reject **typed `VerificationError`** (`:87` — subclasses ValueError); chokepoints at `:187` (SEC/FR0 equality gates) and `:787 w_vec` (FR1) route all ingestion through one function. Zero raw `ValueError` tracebacks observed in any rejection.
- **S99-VER-02 + NOTE-02** — `SAFE_LEAN_ENV_KEYS=("PATH","HOME","LANG","LC_ALL","TMPDIR")` (`:45`), excludes `LEAN_PATH/LEAN_OPTS/LD_PRELOAD/ELAN_TOOLCHAIN`; clean-env allowlist built at `:469`, 4.36.0 gate at `:478`. Live poisoned-env `--verify-lean` (`LEAN_PATH=/poisoned`, `LEAN_OPTS=--poisoned`, `ELAN_TOOLCHAIN=bogus`, `LD_PRELOAD=/nonexistent`): **RC=0, PASS_LEAN thms=18 sha256=dea81815** — immunity confirmed. All 15 R12 escape strings (`@[csimp] private theorem` … `{ ({} : _) with native }`) reject with typed `VerificationError` via `static_scan_lean` (`:391-403`, `FORBIDDEN_LEAN_PATTERNS` loop at `:397`); broadened `THEOREM_DECL_RE` live pattern covers `private|protected|noncomputable|unsafe|partial` × `theorem|lemma`. Frozen `.lean` passes the full require-chain scan with 0 FP (NUL/string-literal/guillemet/dup/mismatch checks at `:392-402` all clean).
- **S99-VER-03** — `build_pillar3`/`build_pillar4` (`s99_optifab_convergence_oracle.py:1112/:1285`, deepcopies at `:1228,:1247,:1306-1308`): zero shared mutable container ids across calls, pillar3/4 fully disjoint, rebuild digests identical after destructive mutation of returned dicts, module constants (`THREE_NODE_EXECUTION_NODES`, `PROPOSAL_MESH_NODES`, `UPSTREAM_OPTIFAB_PIN`, `ASKA_PUBLIC_SIBLING_HEADS`, `UPSTREAM_EXPEDITION_CERTS`) unpoisoned before/after.
- **required_orgs=None** — introspection of every callable in all three modules found **zero** signatures accepting `required_orgs`; the only uses are oracle-internal frozen node data fields (`:1198,:1204,:1216`). No public injection vector exists, so no raw-`TypeError` path is reachable — closed by removal of the parameter surface rather than by guarding.
- **Exhaustive single-leaf re-signed forgery** — independent walker replay over every payload leaf (extra/missing keys, list length/type, scalar variants) with `_resign` + `verify_certificate_dict`: **1190/1190 payload probes rejected with typed `VerificationError`, 0 bypasses**. `verify_certificate_dict` on the frozen cert PASSes live.

## Cleanliness (read-only discipline)

`PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""` exported on every call; pre/post `find` snapshots identical (**TREE_DELTA=NONE**, incl. no `.lake`, `__pycache__`, `*.pyc`, `*.olean` residue anywhere under the track); post-audit re-hash of all 8 files unchanged; cert still `600`; `/tmp` scratch removed — **clean**.

## Caveats (audit-probe scope, not track defects)

1. **VER-01 "1/2/3" sub-item**: my probe tested the bare literals `"1","2","3"` (correctly ACCEPTED as valid rationals — right behavior, wrong target). The multi-slash `len(parts)<=2` rejection and CLI `rc=1` path are covered only by the frozen R5 suite (6/6 x 3 modes, REPORT.md:84 claim), not independently re-probed.
2. **Escape attribution**: every escape string raised typed `VerificationError`, but my probe did not capture the message, so for theorem-bearing snippets I cannot distinguish forbidden-pattern match from the zero-theorem/theorem-set guard (`:400-402`). The property that matters — nothing escapes acceptance — held for all 15; the dedicated 75-probe R12 test with 0-FP controls (`REPORT.md:83`) is green in all replay modes.
3. **Envelope "bypasses" artifacts**: tampering `certificate_sha256`/`payload_sha256` or deleting a root envelope key then re-signing "passes" because `_resign` regenerates the envelope over unchanged signed content — by design, not forgeries; named-payload-prefix filtering confirmed the true payload scope above is fully tight.

I ran 5 tool calls (the requested 4 plus one recovery pass after the call-3 probe output was truncated in transit); all were read-only, batched, and left the track byte-clean.
