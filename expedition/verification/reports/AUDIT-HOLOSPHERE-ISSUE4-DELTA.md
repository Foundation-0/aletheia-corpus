# Cross-Architecture External Delta Audit Report — `AUDIT-HOLOSPHERE-ISSUE4-DELTA` (`Moissanite-Labs/holosphere`, `fix/issue-4-cert-ci-and-digests @ 2a953dcd`)

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-ISSUE4-DELTA` (`#3697`, follow-up to `AUDIT-HOLOSPHERE-ISSUE4-EXT` `#3572`)
- **Repository / Commit:** `Moissanite-Labs/holosphere`, `2a953dcdf875f5afc3cc2a4b1ab7a3533c05cf1e` (one amended DCO commit on `origin/main @ 1c790ac225e8`; `17` files, `+913/-99`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:11:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`) -> **`PASS`** (`0` blockers, `2` advisories; `17/17` adversarial `ptxas` probes, Lean static-rule probes, CI pin/checksum review, README energy scoping)
  2. **Direct Router Verification** (below).

---

## 1. Overall Verdict: **PASS on content (`0` code blockers) — but NOT mergeable as-is: rebase required**

> [!WARNING]
> **Correction (`2026-11-26T12:16Z`):** the merge-tree checks in §2 ran against the clone's *stale* `origin/main @ 1c790ac2`. Live `Moissanite-Labs/holosphere` `main` has since advanced to `86ecda564c47` (upstream merges `#6`, `#8` superseding `#5`, `#10` labelling laptop energy figures). Re-checked in a scratch clone against live `main`: **`RC=1`, conflicts in `README.md` and `holosphere/kernels/csrc/README.md`**. Rebase onto `86ecda564c47` (keeping the `B1` energy wording consistent with upstream `#10`) before pushing; the code-level findings below stand.


- **`B1` (energy policy wording) — CLOSED:** `README.md:58` adds an explicit scope note; Zone-B is labelled source & determinism provenance only (`README.md:60`); the `0.80×`/`0.76×` `mJ/tok` ratios and `0.989 mJ/tok` are removed; the retained `S117`/`S114` figures are explicitly labelled uncontrolled laptop telemetry excluded from certificates (`README.md:58`, `holosphere/kernels/csrc/README.md:31`).
- **`A1` (`ptxas_check.py`) — CLOSED:** directly probed under the torch venv — clean log parses; spill line before any header -> `PTXAS_SPILL_DETECTED`; non-zero then later zero line -> `PTXAS_SPILL_DETECTED`; duplicate stats -> `PTXAS_DUPLICATE_STATS`; orphan register line -> `PTXAS_ORPHAN_STATS`.
- **`A2` (Lean static rules) — CLOSED:** reviewer probes show `ofReduceBool`, `trustCompiler`, `@[simp] axiom`, `implemented_by`/`extern`/`csimp`, `bv_check`, `decide (native := true)` all caught; comments/char literals do not trigger; unterminated block comment fails closed.
- **`A3` (CI) — CLOSED:** all `5` `uses:` pinned to full commit SHAs (`.github/workflows/ci.yml:18,19,53,54,59`); tarball checksum on cache miss (`:75`) and installed-binary checksum on every run incl. cache hits (`:87`); `permissions: contents: read`; no secrets.

### Advisories
- `A1'` `parse_ptxas_verbose` does not validate the per-entry `sm_XX` target; not exploitable in the real path (single `-arch` per `nvcc` call, receipts pin `arch: sm_86` + `cu_sha256`).
- `A2'` Lean rule `R13` anchors `set_option` at line start, so a mid-expression `set_option … in` evades the static pre-filter; mitigated by SHA-pinned sources, the live axiom allowlist (`propext`, `Quot.sound`), and the CI binary checksum.

## 2. Re-Executed Gates

| Gate | Result |
|---|---|
| Merge-tree | `origin/main` RC=0, `origin/pr-5` RC=0; vs local `holosphere#5` R2 `cfd259f1` (fetched into a scratch clone) RC=0, tree `4c4b1dd7…` (matches author) |
| Torch-venv suite | `aletheia-py -I -B tests/run_all.py`: `30` tests, `0` failures/errors/skips |
| Mutation | `holosphere/kernels/ptxas_check.py` **`26/26 = 100.0%`** |
| Static audit | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded`: **PASS** (`72` files, `45` `.py`, `4` `.json`, `0` leaks/pycache, `0` Lean findings) |
| Not re-run | 3-mode Lean R5 suite (`~5 min/mode`) and live `51/51` Lean replay — author-reported; static rules and pinned hashes reviewed instead |

### SHA-256 (delta files)
- `.github/workflows/ci.yml`: `5c06393cf64f0c6b5fa57df0188bb915f19a2735e39e1827ee990ff8a2a42109`
- `README.md`: `c79e687797b01183154bd76b1863a8d945cc10de0f2eac3299ee5ad7bf90f64e`
- `holosphere/kernels/csrc/README.md`: `db8e312caab1505a638c51332d48f56b5ebe27b312e80ba79ef9236fcd91140f`
- `holosphere/kernels/ptxas_check.py`: `78a10677194390884d5fbeaf0c02c403cab51df2d70f475ffc6923d8334f2ac9`
- `lean/verify_holosphere_lean.py`: `ca28f3f468fe58034a5e57a4403ecb3ce0b24dda9482364a733c4f146e39ca3f`
- `lean/test_holosphere_lean_r5.py`: `f40a2964cea73aa8ec869333a8266947645a7a388abf91d3925019cc0ff19930`
- `tests/test_s117_chunk32_and_h256.py`: `2f1d47926f9a3fc96944515c489bc0dab484156f46d30ac1725c0ab966e21a15`
