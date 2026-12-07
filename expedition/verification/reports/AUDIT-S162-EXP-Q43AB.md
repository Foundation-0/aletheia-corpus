# External, Hardened, & Deterministic Audit — `Track S162` (`EXP-Q43a` & `EXP-Q43b`, `#4235`)

- **Target Track:** `track-s162-malecns-wave22-neuro-crosspollination/` (`10` delivered files; external FlyEM `.feather` tables pinned outside repository, `0` `.feather`/weights inside track)
- **Snapshot Integrity:** `10/10` SHA-256 digests verified verbatim against `REPORT.md:116-126`; staged read-only for disjoint external inspection (`0` `.lake`, `0` `__pycache__` at rest).
- **Disjoint External Audit (`vibe` `mistral-large-4-0`, read-only `--enabled-tools read_file`, all `10` files read in full):** `VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 3` (`0` mathematical/Lean/claim-scope defects across all `16` pure-`Init` theorems, `5`-operator tables, tail-collapse ratios, Law-4 `N0/N1`, and Law-5 `0` energy claims).
- **Combined External + Live Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 1 · LOW 4` — single live/read-only operational blocker in `verify_s162_malecns_neuro_bridge.py` `--live-lean` runner; all mathematical, Lean 4.36.0, determinism, and mutation gates `100%` verified).

---

## 1. Blocking Finding (`MED-1`)

1. **`[MED-1]` `verify_s162_malecns_neuro_bridge.py:409-458` (`default_live_lean_runner`) mutates `track_dir` in-place and fails on read-only snapshots:**
   - `lake build` executes directly in `cwd=str(track_dir)` instead of copying the Lean sources (`MaleCNSNeuroBridge.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`) into a `tempfile.TemporaryDirectory()`.
   - **Live Repro 1 (Read-only snapshot):** Running `python3 -I -B <ro_snapshot>/verify_s162_malecns_neuro_bridge.py --check --json --live-lean` fails with `RC=2` (`{"code":"LAKE_BUILD_FAIL","message":"lake build failed","status":"FAIL"}`).
   - **Live Repro 2 (Post-run safety-scan failure):** Running `--live-lean --verify-data` on the track directory leaves `.lake/build/lib/lean/MaleCNSNeuroBridge.olean` in-place, causing subsequent `aletheia audit-check ... --lean-audit --strict-ancestors --safety-scan --strict-unseeded` to report `"status": "FAIL"` (`agent safety-surface findings (0 findings, 0 skipped, 1 undecodable, 0 unreadable)` on `.lake/build/lib/lean/MaleCNSNeuroBridge.olean`). Removing the generated `.lake` restores `audit-check PASS`.
   - **Required Fix:** Stage Lean files into a `tempfile.TemporaryDirectory()` in `default_live_lean_runner` (ignoring any `.lake`), verify `--live-lean --check --json` on a read-only (`chmod -R a-w`) copy leaves zero `.lake`, re-run `audit-check` + `3x -I` + dual `mutate` + `BoolOp`, and refresh SHA-256 digests in `REPORT.md`.

---

## 2. Non-Blocking Observations (`LOW 4`)

- **`[LOW-1]` `verify_s162_malecns_neuro_bridge.py:213-258` (`_scan_json_text_strict`):** No explicit trailing-`\n` check on JSON input (canonical `--write` always emits `\n` and `cert == expected` validates parsed dict equality; non-failing-open).
- **`[LOW-2]` `verify_s162_malecns_neuro_bridge.py:763-774` (`main`):** Does not catch `UnicodeDecodeError` or `subprocess.SubprocessError` (`TimeoutExpired`) at top level; unreachable in normal `--check` flow because strict UTF-8 & SHA-256 checks wrap/guard decoding sites.
- **`[LOW-3]` `REPORT.md:26-30`:** Unsigned Laplacian inertia `[5, 0, 1]` / `[7, 0, 1]` and stabilized control counts `12/14`, `20/20` are mathematically consistent with the graph constructions but are not emitted as explicit keys in `s162_malecns_neuro_bridge_certificate.json`.
- **`[LOW-4]` `REPORT.md:139`:** Reports `1/1 R4 bit-identical` under the printed `audit-check` invocation without showing `--scripts verify_s162_malecns_neuro_bridge.py` (`audit-check` checks R4 scripts only when `--scripts` is passed; confirmed `r4_scripts_passed=1` with `--scripts` once `.lake` is absent).

---

## 3. Verified Deterministic, Mutation, Zone-B, & Disjoint Mathematical Gates

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`10/10`) | **`PASS`** | Exact match to `REPORT.md:116-126` (`MaleCNSNeuroBridge.lean` `24f27295...`, cert `bf5ff7c9...`, oracle `675b651a...`, verifier `39d06a7a...`, R5 `60a8010f...`, `REPORT.md` `a43dc9fa...`) |
| `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `--check --json` = `6a9f13c5f0d0a0ba1046474e20014288a513d750c7b835f6a8c03959f01fd99e` (`x3`); default stdout = `9f172331d0bb76629d181554b6b264ec6e3f63e06556b6e01c4942b607e93711` (`x3`); R5 = `8/8 OK x3` |
| Live Lean 4.36.0 + `.feather` pin (`RW` tree) | **`RC=0`** | `f0be25fc12dcdd920395973697e48f5a7636c18a4b165be76f19a75081f9c1bb` (`16/16` theorems `[propext, Quot.sound]`, `3/3` external `.feather` SHAs verified; failed `RO` with `LAKE_BUILD_FAIL` per `MED-1`) |
| `aletheia audit-check` (clean tree, with `--scripts`) | **`PASS`** | `10` files, `1/1` R4 bit-identical, `1/1` Lean clean, `0` leaks, `0` bare asserts, `0` safety findings; **FAILS** if `.lake/` created by `--live-lean` remains (`MED-1`) |
| Dual `aletheia mutate` (`default` & `--guards require_ok`) | **`340/340 (100.0%)`** | `verify_s162_malecns_neuro_bridge.py`: `116/116` x2 (`null_mutant: passed`, `0` survived); `s162_malecns_neuro_bridge_oracle.py`: `54/54` x2 (`0` survived) |
| Whole-file `ast.BoolOp` flip sweep | **`7/7 (100.0%)`** | `verify_s162_malecns_neuro_bridge.py`: `3/3` killed; `s162_malecns_neuro_bridge_oracle.py`: `4/4` killed |
| Zone-B live CLI fault probes (`8/8`) | **`RC=2`** | Symlink (`SYMLINK_IN_PATH`), FIFO (`NOT_REGULAR_FILE`), invalid UTF-8 (`BAD_UTF8`), BOM (`BAD_BOM`), CRLF (`BAD_CRLF`), float (`FLOAT_FORBIDDEN`), directory (`NOT_REGULAR_FILE`), mode conflict (`MODE_CONFLICT`) |
| Disjoint External Audit (`mistral-large-4-0`, `RO`) | **`PASS (0/0/3)`** | Independent hand audit of all `16` Lean proofs, signed/unsigned/Perron/Cavity/Hashimoto/MoLT/MUX/Floodgates tables, tails, `0` floats, `0` laptop energy claims, `0` leaks |
