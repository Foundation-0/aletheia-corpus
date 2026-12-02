# Blinded External Audit Report — Track S259 / EXP-Q127 Arm A (Round 2 Confirmation)

- **Target:** `track-s259-wall-breaker-continuum/arm_a_lean_adelic/` + `PREREG_Q127.md`
- **Audit Round:** `R2` (Independent Blinded External Confirmation Audit, `SOP-11`, following remediation of all `3 P1 + 4 P2` R1 defects)
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0` (invoked via `ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --scope pure-lean`, `cli rc=0`, `elapsed=166.5s`, read-only snapshot workspace, `21` read-only tool calls, `0` shell/write/workflow calls)
- **Audit Verdict:** **`PASS — DEFECTS: NONE`** (`P0: 0 | P1: 0 | P2: 0`)
- **Transcript Normalization Note:** Absolute snapshot links in the raw auditor transcript were normalized to workspace-relative paths (`arm_a_lean_adelic/...`, `PREREG_Q127.md`) and host-path literal mentions sanitized for `CYA-GAP-06` host-path hygiene; all technical findings, line citations, closure table entries, and verdicts are preserved verbatim.

## 1. Audited Snapshot SHA-256 Manifest (14 Files)

| File | SHA-256 |
| --- | --- |
| `PREREG_Q127.md` | `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` |
| `arm_a_lean_adelic/arm_a_verify.py` | `4effe1225ab082ee542de1afa92588f9635afe8dce2fcf79acc4d246684cb0ba` |
| `arm_a_lean_adelic/STAGE1_VERDICT.json` | `029bebc5b3450996a9f71bc01de5df2ea7f865e1994fec9cfc363399791c3f3a` |
| `arm_a_lean_adelic/STAGE1_REPORT.md` | `de846dbf92755ba77568c2928cd297299f86fa28d8dff6eb62e0cf36721f73f8` |
| `arm_a_lean_adelic/Lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm_a_lean_adelic/Lean/lakefile.toml` | `4893154fdb55c79c2b4bdf348c9bc0f3b3dd27daec385d077044a48a2f4bb630` |
| `arm_a_lean_adelic/Lean/lake-manifest.json` | `7d10413bd3389bb18f2805cd5b16e290390852d19977d0eb983c9c8b3c1b7974` |
| `arm_a_lean_adelic/Lean/WallBreakerA.lean` | `11c27435aef0a153b81fcf6ab3a2dc49bc54c60706b59a07d71595312db7cccb` |
| `arm_a_lean_adelic/Lean/VerifyAxioms.lean` | `e3b61da6d988768ade71ba97403276b8f90d56dbb0fa5a1b29a6b901f9563b32` |
| `arm_a_lean_adelic/Lean/WallBreakerA/QuadSqrt2.lean` | `879199270386f0e5afce0d50cb9c4fce4ca15771e31f63e6bfc959fa74b6a6c9` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean` | `710860fa3baef174b90cd78980b4e999bfed7607bbec40e0d3cd8b49b982e7db` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean` | `0821b7f41b9f9c7a79cfb857b35658b5b18d3c14c69cea11e96f0b6ba9fe06d4` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1cSlopeInjective.lean` | `83993a0bfe32774a0e8d22352abe029479f9af16ca7a30f1a2e8e65f9ed82e1c` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean` | `500a605d29c9806ac06f36f0bb5bd45afd4ebba2e5edea3cd647428e91f03595` |

## 2. Independent Router Local Execution Receipts

- **`3x -I` R4 Parity (`arm_a_verify.py --check`):**
  - `python3 -I -B`: **PASS** (`payload_sha256=4917e66a8069ee535b33712f6e965283c1113668ee95ec8e1ff2122afc28c258`)
  - `python3 -I -O -B`: **PASS** (identical `payload_sha256`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` SHAs)
  - `python3 -I -B -W error`: **PASS** (identical SHAs, `0` warnings)
- **Isolated Live Lean 4.36.0 Build & `#print axioms` Check (fresh temporary copy; zero `.lake` artifacts in workspace):**
  - Toolchain: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake build`: **PASS** (`Build completed successfully (14 jobs).`)
  - `lake-manifest.json`: `len(packages) == 0`
  - `lake env lean VerifyAxioms.lean`: **PASS** (`228` public declarations printed 1-to-1 including structures and derived instances: `146` zero-axiom, `18` `[propext]`, `64` `[propext, Quot.sound]`; **`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**)
- **Deterministic Static & Safety Scan (`aletheia audit-check`):**
  - Target: `arm_a_lean_adelic/` with `--safety-scan --include-host-hygiene --lean-audit --allow-project-import WallBreakerA`
  - Result: **PASS** (`files_scanned=13`, `lean_files_checked=7`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`, `NO_LAKE_OK`)

---

## 3. Blinded External Auditor Report (`muse / muse-wonder-full-1.0`)

VERDICT: PASS — DEFECTS: NONE

P0: 0 | P1: 0 | P2: 0

| Defect | Status | Evidence |
|---|---|---|
| P1-1 Clone-splitting & scope | CLOSED | `w1c_clone_splitting_gauge_invariance` proves Kirchhoff `<->` + single/multi-edge invariance for any `phi`, `m>=1` ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:916)); subgraph corollary ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:951)); constructive `qField` via `Quot`/`propext` only ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:564)); Lean/Python scopes separated ([STAGE1_VERDICT.json](arm_a_lean_adelic/STAGE1_VERDICT.json:17), [STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:89)) |
| P1-2 Cumulant wall & scope | CLOSED | General `Var=E[X²]-E[X]²` ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:1081)), series/parallel identities ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:1239)), sign separation ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:1274)), triple `E=2, κ₂=(-1,0,+1), C''=(3,4,5)` ([W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:1369)); Lean-symbolic vs Python-analytic explicitly split ([STAGE1_VERDICT.json](arm_a_lean_adelic/STAGE1_VERDICT.json:21), [STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:90)) |
| P1-3 Prereg SHA on disk | CLOSED | `verify_prereg_lock_on_disk` via no-follow read + SHA fail-closed ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:229)); called first in `build_verdict` ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:2078)), shared by `--run` ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:2360)) and `--check` ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:2329)) |
| P2-1 KG_A1 hardening | CLOSED | Comment/string/raw/char stripper ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:421)); forbidden-token + strict top-level grammar incl. structures/derived instances ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:513), [arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:561)); exact 228-decl 1-to-1 `VerifyAxioms` ([VerifyAxioms.lean](arm_a_lean_adelic/Lean/VerifyAxioms.lean:11)); `tomllib` whitelist ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:673)); exact 10-file set ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:662)) |
| P2-2 W1a glue | CLOSED | Ring `r=2` equivalence ([W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:60)); `phi3Int` probe-3 `I₁=1` ([W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:181)); `deltaDesignRowsR3` derivation ([W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:211)); `R_Δ(3)=5/2` ([W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:218)); inductive Farkas lemma + 9-row `systemSatisfied` contradiction ([W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:331), [W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:368)) |
| P2-3 W1b tightening | CLOSED | Positive-denominator boundary ([W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:93)); guarded exclusive trichotomy ([W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:246)); genuine `R^(L)>L, L≥2` ([W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:385)) + 3-regime transition ([W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:444)); `-H(p)∈[-ln L,0]` incl. `L=1` and honest 3-probe twin ([STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:88), [STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:90)) |
| P2-4 Symlink-free I/O & KG_A6 naming | CLOSED | Ancestor `O_DIRECTORY\|O_NOFOLLOW` walk ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:123)); full stat-mutation check ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:165)); dir `fsync` after `os.replace` ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:222)); `in_script_plus_external_cli` / `KG_A6_in_script_r5` consistent ([STAGE1_VERDICT.json](arm_a_lean_adelic/STAGE1_VERDICT.json:26), [STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:19)) |

**New defects:** None.

**Soundness summary:** All 14 files inspected. `OrderedCharZeroField`/`QFrac`/`QRat`/`qField` are non-vacuous (concrete `Quot`-based model, only `propext`/`Quot.sound`); no `sorry`/`axiom`/`opaque`/`unsafe`/`native_decide`/`set_option`/`Classical.choice` in Lean sources; `CharZeroSqrt2Ring` witnessed by `zsqrt2Ring`. Python uses `require()` only (no bare `assert` statements), real-verifier R5 controls with no synthetic self-throws, no `<home-dir>` literals, and script/JSON/report/prereg toolchain, counts (228/42), and scope strings are mutually consistent.

VERDICT: PASS — DEFECTS: NONE
