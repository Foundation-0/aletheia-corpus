# External, Hardened, & Deterministic Delta-2 Audit — `Track S162` (`EXP-Q43a` & `EXP-Q43b`, `#4246`)

- **Target Track:** `track-s162-malecns-wave22-neuro-crosspollination/` (`10` delivered files; external FlyEM `.feather` tables pinned out-of-repo)
- **Delta Scope (`#4243 -> #4246`):** Modified only `verify_s162_malecns_neuro_bridge.py` (`e3427c22...`, `29,739` B), `test_s162_malecns_neuro_bridge_r5.py` (`55bcebab...`, `47,442` B), and `REPORT.md` (`71e5a1f5...`, `19,407` B). All Lean sources (`MaleCNSNeuroBridge.lean` `24f27295...`), `s102_malecns_anchor.json` (`067638e0...`), `s162_malecns_neuro_bridge_certificate.json` (`bf5ff7c9...`), and `s162_malecns_neuro_bridge_oracle.py` (`675b651a...`) remain bit-identical to Round 1.
- **Disjoint External Provenance:**
  - Round 1 (`#4235`): `vibe` (`mistral-large-4-0`, read-only) -> `PASS (0/0/3)` mathematically; local RO/live gate raised `MED-1` (`AUDIT-S162-EXP-Q43AB.md`).
  - Delta-2 (`#4246`): `muse` (`1.4.25`, `muse-wonder-full-1.0`, strict read-only `--disable-write --disable-shell --disable-web-tools`) -> **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 0`**.
- **Final Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 0`; `MED-1` & `L1`/`L2`/`L4` verified closed via live RO/RW `--live-lean`, dual `audit-check`, `3x -I`, Zone-B probes, `BoolOp`, and `171/171 x2` dual `mutate`).

---

## 1. Round-1 Finding Closure Verification

1. **`[MED-1 CLOSED]` `verify_s162_malecns_neuro_bridge.py:410-470` (`default_live_lean_runner`):**
   - Verified `default_live_lean_runner` stages `MaleCNSNeuroBridge.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` via `read_regular_bytes_capped` into `tempfile.TemporaryDirectory(prefix="s162_live_lean_")` and runs `lean --version`, `lake build`, and `lean MaleCNSNeuroBridge.lean` strictly in `cwd=str(stage_dir)`.
   - **Live RO Repro:** Running `python3 -I -B <ro_snapshot>/verify_s162_malecns_neuro_bridge.py --check --json --live-lean` on a `chmod -R a-w` copy succeeded with `RC=0` (`SHA-256 = 73f41c8ae7d159112005cfff3b32936a80d71cd6244be208f6fa9681b52ba5fb`, `RO_DOTLAKE=0`).
   - **Live RW & Pre/Post `audit-check`:** `audit-check` (`--scripts verify_s162_malecns_neuro_bridge.py --lean-audit --strict-ancestors --safety-scan --strict-unseeded`) passed **`PASS`** **both before and after** `--check --json --live-lean --verify-data` (`RC=0`, `f0be25fc12dcdd920395973697e48f5a7636c18a4b165be76f19a75081f9c1bb`, `RW_DOTLAKE=0`), with `T09` added to R5 verifying `chmod a-w` RO execution.
2. **`[L1/L2/L4 CLOSED]`:** Trailing LF enforced (`PROBE no_lf -> RC=2 BAD_TRAILING_NEWLINE`); top-level `main()` maps `UnicodeDecodeError` (`UNICODE_DECODE_ERROR`) and `subprocess.SubprocessError` (`SUBPROCESS_ERROR`) to `RC=2` JSON (`T08` verified); `REPORT.md:139` updated to explicitly include `--scripts verify_s162_malecns_neuro_bridge.py`.

---

## 2. Deterministic, Mutation, Lean 4, & Disjoint Verification Summary

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`10/10`) | **`PASS`** | All `10/10` files match `REPORT.md:116-126` (`verify` `e3427c22...`, `test` `55bcebab...`, `REPORT.md` `71e5a1f5...`; cert `bf5ff7c9...` & oracle `675b651a...` unchanged) |
| `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `--check --json` = `6a9f13c5f0d0a0ba1046474e20014288a513d750c7b835f6a8c03959f01fd99e` (`x3`); text = `9f172331d0bb76629d181554b6b264ec6e3f63e06556b6e01c4942b607e93711` (`x3`); R5 = `9/9 OK x3` |
| RO & RW `--live-lean` (`Lean 4.36.0`) | **`PASS`** | `RO` `RC=0` (`73f41c8a...`, `0` `.lake`), `RW --verify-data` `RC=0` (`f0be25fc...`, `0` `.lake`, `16/16` `[propext, Quot.sound]`, `3/3` external `.feather` pins) |
| `aletheia audit-check` (Before & After `--live-lean`) | **`PASS x2`** | `10` files, `1/1` R4 bit-identical, `1/1` Lean clean, `0` leaks, `0` bare asserts, `0` safety findings |
| Dual `aletheia mutate` (`default` & `--guards require_ok`) | **`342/342 (100.0%)`** | `verify`: `117/117` x2 (Delta-2 fresh, `null_mutant: passed`, `0` survived); `oracle` (unchanged `675b651a...`): `54/54` x2 (`0` survived) |
| Whole-file `ast.BoolOp` sweep + Zone-B probes | **`PASS`** | `BoolOp`: `verify` `3/3` (Delta-2 fresh) + `oracle` `4/4` = `7/7 (100.0%)`; Zone-B probes `9/9 RC=2` (incl. `BAD_TRAILING_NEWLINE`) |
| Disjoint External Audit (`muse-wonder-full-1.0`, `RO`) | **`PASS (0/0/0)`** | Zero findings across `default_live_lean_runner`, `BAD_TRAILING_NEWLINE`, `main()` `RC=2` handlers, `T09`, and `REPORT.md` §4 |
