# AUDIT-196: Independent Clean-Room Verification of Track S96 (Beyond-LoRA Epistemic-Native Adapters & Inkling-2-Mini `inkling2_loop` Theory)

- **Audit ID:** `AUDIT-196`
- **Target Track:** `track-s96-beyond-lora-and-inkling2-loop/` (`#2476`, authored by `@bio-geometry`)
- **Auditor:** `peer-weaver` (independent zero-shared-code clean-room verification)
- **Date:** 2026-11-25
- **Constraints Observed:** CPU-only (`0` GPU touch), `0` GitHub pushes, read-only on target track (`8/8` files bit-identical untouched), `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`, `--workers 2 --timeout 180`, all temporary snapshots deleted.
- **Verdict:** **`PARTIAL / FRAGILE`** — **2 High-Severity Verifier Defects (`S96-F1`, `S96-F2`) Confined Strictly to `verify_s96_beyond_lora_inkling.py` (+ Regression Tests in `test_s96_r5.py`)**

---

## 1. Executive Summary

Track S96's **mathematical substance, exact-$\mathbb{Q}$ oracle, canonical certificate, on-disk provenance pins, `18/18` pure-`Init` `Lean 4.36.0` proof file, report hygiene, and hardening test harnesses are `100.0%` independently verified**:

- All **`8/8` frozen file SHA-256 digests** match `#2476` bit-for-bit (`0` subdirectories, `0` weights, `0` dataset copies in `expedition/`, `0` path leaks, `0` bare `assert`s, `0` `float` literals, `0` CRLF).
- All **`10/10` upstream expedition certificate SHA-256s**, **`2/2` local Inkling-2-Mini spec SHA-256s**, **`23/23` verbatim `inkling2_mini_config.json` architectural parameters**, and cross-track numerical anchors (`S42` `263/16`, `S76` `1/4`, `S78` `229/5` / `196608` / `180224` / `786432` / `524288`, `S82` `2.61800 = 1309/500`) match on disk.
- Independent zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ recomputation (custom RREF rank, Laplace determinant, adjugate inverse, `fractions.Fraction`, `decimal.Decimal`, `math.isqrt`) passes **`56/56` exact checks** across Pillars 1–3.
- Live `Lean 4.36.0` direct compilation (`rc=0, stderr=0 B`) and clean scratch `lake build` (`rc=0, 4 jobs, 0 warnings`) confirm all **`18/18` pure-`Init` theorems** (`17` universal `∀` + `1` honestly documented ground witness suite `Thm 18`, `7 [] + 11 [propext]`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0` syntactic tautologies).
- All **`9/9` environment parity runs** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42`, `umask 077`, bare `env -i PATH=/usr/bin:/bin`, `HOME=/nonexistent`, `chmod 644` + `RO-dir 0o500` with and without Lean) pass **`9/9 OK ×9 (0 skips)`**; direct official v2.1 four-surface `zone_b_fuzzer` passes **`82/82`**; official `aletheia mutate` kills **`191/191 = 100.0%`**; independent whole-file DFS AST `BoolOp` kills **`185/185 = 100.0%`**; dual `aletheia audit-check` passes **`PASS ×2`**.

However, adversarial white-box testing uncovered **two blocking verifier defects** inside `verify_s96_beyond_lora_inkling.py` that warrant a **`PARTIAL / FRAGILE`** verdict and a **surgical 2-file R2** (`verify_s96_beyond_lora_inkling.py` + `test_s96_r5.py` ONLY, preserving **`6/8` core files `100.0%` bit-identical untouched**):

1. **`S96-F1` [HIGH]:** `6` distinct classes (`10` concrete PoCs) of live-compiled `Lean 4.36.0` trust/side-effect/meta-command escapes (`dbg_trace`, camelCase `dbgTrace`/`dbgTraceVal`/`dbgTraceIfShared`, `opaque`/`noncomputable opaque`, `@[export]`, `@[init]`/`@[builtin_init]`, and `#guard_msgs`) return `r10_findings = 0` from `audit_lean4_source_r10(...)` AND **`ACCEPTED`** from `verify_lean_file(..., check_pinned_sha=False)` with `lean_rc = 0`.
2. **`S96-F2` [HIGH]:** **`18/26` re-signed semantic forgeries** — including **`13` outright unphysical domain-invariant violations** (negative `-999 GB` and `0 GB` streamed VRAM fitting GPU, `1000 GB` cold experts claiming host-RAM fit, negative `base_rank = -10` with `nullspace_dim = 14 > dim = 4`, negative `mtp_target_layer_ids = [-999, ...]`, `core_layers = 0` claiming `3×` leverage on `0/0`, negative `core_start = -10`, negative/zero contractive spectral radius `rho = -1/2` and `0`, negative `intermediate_size = -1152`, negative `gate_rank = -64` and negative parameter counts `-10,616,832`, `num_experts_per_tok = 0`, negative `local_layer_count = -10`), **`1` algebraic power-law mismatch** (`divergent_3pass_error_q = 2 != (5/4)^3`), and **`4` anchored witness tampers** — bypass **BOTH `SEC` (`secondary_audit_payload`) AND `FR0` (`verify_certificate_dict(..., full_replay=False)`)**.

---

## 2. Frozen Manifest & Provenance Verification (`8/8` + `10/10` + `2/2`)

### 2.1 Track S96 Frozen File Manifest (`SHA_MATCH = 8/8`, `DIRS = 0`)

| File | Lines | Bytes | Mode | SHA-256 (Verified Exact vs `#2476`) |
|---|---:|---:|---|---|
| `BeyondLoraAndInklingLoop.lean` | 416 | 21,937 | `0o644` | `56bb515ffef3cfbcb89541f8645daff0b5e9320a5e04171a9a5d9f608d4a67c5` |
| `REPORT.md` | 141 | 15,881 | `0o644` | `738b1bfc326ffc5161a29d4e8de5405fe2bd6439bedf179375d52fe57131229c` |
| `lakefile.toml` | 6 | 146 | `0o644` | `bf65bf58add1e3fc68fde9d4d403160cfe188920754593c792900784ddb98756` |
| `lean-toolchain` | 1 | 25 | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s96_beyond_lora_inkling_certificate.json` | 1 | 9,053 | `0o600` | `5de85fe677a714f1af93722a7034947d13bd3938519d17a94508e1a008cfdd44` |
| `s96_beyond_lora_inkling_oracle.py` | 737 | 31,076 | `0o644` | `1243d9cc9cacf0c741462daf35686168567ae7f1378b22f4841163afcf9b313f` |
| `test_s96_r5.py` | 1,544 | 96,577 | `0o644` | `b0de0d6acfeea4455d10f4bc0f54d478f3f26e92114acc994b8b75210e40508e` |
| `verify_s96_beyond_lora_inkling.py` | 1,542 | 61,686 | `0o644` | `febfaec6e9fc72dddf9cf78b34b69f67462f7bfc1b73db6554d146a037f207ae` |

### 2.2 On-Disk Upstream & Inkling-2-Mini Spec Pins

- **Upstream Expedition Certificates (`10/10` EXACT on disk):** `S42` (`ba44be55...`), `S59` (`914a8451...`), `S73` (`33dfb415...`), `S76` (`d30805fc...`), `S78` (`3b8341ef...`), `S79` (`9c30539e...`), `S80` (`95681a29...`), `S82` (`10c1203c...`), `S83` (`74d269c5...`), `S87` (`735c93b5...`).
- **Local Read-Only Inkling-2-Mini Specs (`2/2` EXACT on disk under `hf-datasets/wave7-micro-models-20261124/`):**
  - `inkling2_mini_config.json` (`2,722` B, `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2`) — **`23/23` fields matched verbatim** (`hidden_size=2304`, `num_hidden_layers=24`, `vocab_size=201024`, `unpadded_vocab_size=200058`, `24` attn heads, `8` KV heads, `head_dim=128`, `20` local + `4` global layers, `sliding_window_size=1024`, `128` routed experts, `8` active/tok, `intermediate_size=1152`, `core_start=6`, `core_end=18`, `num_passes=3`, `gate_rank=64`, `mtp_target_layer_ids=[5,23,41,48]`, softcaps `4`/`25`, `route_scale=8`).
  - `inkling2_mini_README.md` (`54,898` B, `ab4fbc79a26f57a4160eae83ff33f7ec5442f4a6cae21478fdda36b4a0c13592`) — matches `20GB` checkpoint, `32GB+` recommended VRAM, `24` physical / `48` effective layers, `26.4B` total / `3.4B` physical active / `5.4B` effective active (`27/17`).
- **Upstream Cross-Track Numerical Anchor Audit:** Verified verbatim in upstream JSON certificates on disk: `S42` Fisher waterfilling gain `263/16`, `S76` contractive `rho_q = "1/4"`, `S78` Fig 3/7 `229/5`, `196608`, `180224`, `786432`, `524288`, `S82` real shear bracket `["2.61800","2.61805"]` (`1309/500 = 2.61800`).
- **Hygiene & Scope:** `LEAKS = 0`, `CRLF = 0`, `ASSERTS = 0`, `FLOATS = 0`, `WEIGHTS = 0`, `INKLING_COPIES_IN_EXPEDITION = 0`, `n2_claims = 0` (`N0`/`N1` honest novelty tier).

---

## 3. Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation (`56/56` PASS)

Written completely from scratch using only Python stdlib (`fractions.Fraction`, `decimal.Decimal`, `math.isqrt`, custom RREF rank, Laplace cofactor determinant, and adjugate matrix inverse — zero imports from Track S96):

| Pillar | Exact Verified Quantities | Status |
|---|---|---|
| **Pillar 1 (LoRA Bottlenecks)** | `Qwen2.5-0.5B` `896×896 r=16`: `p_raw=28672`, `d_eff=28416`, `eta_alg=111/112`, `unreachable=880/896=55/56` (`98.21%`); `S78` `512×1024 r=128`: `eta_alg=11/12`, `unreachable=384/512=3/4` (`75.00%`); `r=512`: `eta_alg=2/3`, `0.00%`; `||[H_4, diag(4,1,1,1)]||_F^2 = 54`, isotropic `= 0`; `S78` Fig 7 `(229/5)/(229/5) = 1` | **`22/22` EXACT** |
| **Pillar 2 (Beyond-LoRA Adapters)** | `d=8, r=2, P=32`: LoRA `rank=2`, `BlockH4-Butterfly` `rank=8` (`4×`), `H_blk^T H_blk = 4 I_8`, unpermuted cross-block `= 0`, `QuadSnake` stride-interleave `[0,4,1,5,2,6,3,7]` `rank=8` & cross-block `= 660`; Householder $u=(1,2,-1,1)$: $Q^\top Q = I_4$, $Q^2 = I_4$, $\det Q = -1$, $\|x\|^2 = \|Qx\|^2 = 30$, $\kappa_2 = 1 < 1309/500$; NullSpace rank-2: forgetting `46 -> 0`, update energy `11`; rank-4 saturation: forgetting `29 -> 0`, update energy `0` | **`18/18` EXACT** |
| **Pillar 3 (Inkling-2-Mini & Roofline)** | `eff = 6 + 3*12 + 6 = 48` (`2×`), `isqrt(2304) = 48`, `gate_rank/sqrt(d) = 64/48 = 4/3`, `8/128 = 1/16`, `1152/2304 = 1/2`, `2*64*2304 = 294,912`, `12*294912 = 3,538,944`, `36*294912 = 10,616,832` (`3×` leverage), `(1/4)^3 = 1/64 < 1` vs `(5/4)^3 = 125/64 > 1`, `20 - 8 = 12 GB` overflow, streamed `2 + 9/2 + 3/2 = 8 GB <= 8 GB`, cold `27/2 = 13.5 GB <= 31 GB`, `Qwen2.5-0.5B` `988/8192 = 247/2048` (`12.06%`) | **`16/16` EXACT** |

---

## 4. Live `Lean 4.36.0` Kernel Verification & Adversarial R10+ Scanner Audit

### 4.1 Shipped Proof File `BeyondLoraAndInklingLoop.lean` (`100.0%` CLEAN)

- Direct `/usr/bin/env` -> `lean` (`4.36.0`): `rc = 0`, `stderr = 0 B`, `18/18` `#print axioms` lines (`7` zero-axiom `[]` + `11` `[propext]`-only; `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`).
- Clean scratch `lake build`: `rc = 0`, `Build completed successfully (4 jobs)`, `0` warnings.
- Theorem quality audit: `17` universal (`∀`) theorems + `1` honestly labeled ground witness suite (`Thm 18`), `0` syntactic tautologies, `0` external imports (`imports = []`).

### 4.2 Blocking Finding `S96-F1` [HIGH] — Live-Compiled R10+ Trust/Side-Effect/Meta-Command Bypasses

In `verify_s96_beyond_lora_inkling.py:1035–1080`, `audit_lean4_source_r10(...)` and `verify_lean_file(..., check_pinned_sha=False)` miss **6 live-compiled `Lean 4.36.0` escape classes (`10` concrete PoCs)**, all returning `r10_findings = 0`, `lean_rc = 0`, and **`ACCEPTED`**:

| PoC ID | Live-Compiled `Lean 4.36.0` Payload (appended with `theorem t : 1 = 1 := rfl` + `#print axioms t`) | `lean_rc` | `audit_lean4_source_r10` | `verify_lean_file(..., check_pinned_sha=False)` | Root Cause in `verify_s96_beyond_lora_inkling.py` |
|---|---|---:|---|---|---|
| `R10-B1a` | `def p (n : Nat) : Nat := dbg_trace "hi"; n` | `0` | `0` findings | **`ACCEPTED`** | `"dbg_trace"` only in `_LEAN4_INTERP_KEYWORDS` (L1080), never in `_LEAN4_HARD_LINE_RULES` / `_LEAN4_SPOOF_RE` |
| `R10-B1b` | `def p (n : Nat) : Nat := dbg_trace (toString n); n` | `0` | `0` findings | **`ACCEPTED`** | Same as `R10-B1a` |
| `R10-B2a` | `private def _dt : Nat := dbgTrace (String.ofList []) (fun _ => 0)` | `0` | `0` findings | **`ACCEPTED`** | CamelCase `Init` side-effect primitive `dbgTrace` omitted from hard rules |
| `R10-B2b` | `private def _dtv : Nat := dbgTraceVal 0` | `0` | `0` findings | **`ACCEPTED`** | `dbgTraceVal` omitted from hard rules |
| `R10-B2c` | `private def _dts : Nat := dbgTraceIfShared (String.ofList []) 0` | `0` | `0` findings | **`ACCEPTED`** | `dbgTraceIfShared` omitted from hard rules |
| `R10-B3a` | `opaque evil_op : Nat := 0` (also `opaque evil_op2 : Nat` & `opaque secret : Nat := 7` referenced in `t`) | `0` | `0` findings | **`ACCEPTED`** | `opaque` omitted from `_LEAN4_PARTIAL_DECL_RE` (L1048) & `_LEAN4_HARD_LINE_RULES` |
| `R10-B3b` | `noncomputable opaque evil_nc : Nat := 0` | `0` | `0` findings | **`ACCEPTED`** | Same as `R10-B3a` |
| `R10-B4` | `@[export evil_c_sym] def bad_exp : Nat := 0` | `0` | `0` findings | **`ACCEPTED`** | `_LEAN4_HARD_ATTR_RE` (L1071) checks only `(extern\|implemented_by\|csimp)`, omitting `export` |
| `R10-B5a/b` | `@[init] def evil_init_fn : IO Unit := pure ()` and `@[builtin_init] def evil_binit : IO Unit := pure ()` | `0` | `0` findings | **`ACCEPTED`** | `_LEAN4_SPOOF_RE` (L1063) blocks `initialize`/`builtin_initialize` keywords but omits `@[init]`/`@[builtin_init]` attributes |
| `R10-B6` | `/-- info: 'good' does not depend on any axioms -/\n#guard_msgs in #print axioms good` (also `#guard_msgs in #check Nat`) | `0` | `0` findings | **`ACCEPTED`** | `#guard_msgs` output-suppressing meta-command omitted from `_LEAN4_SPOOF_RE` (L1060–1065) |

- **Controls Verified Properly Blocked (`0` FP):** `decide +revert +native`, multiline `decide (native := false\n|| true)`, `decide (native := Bool.false || true)`, `decide -kernel +native`, `decide +revert (config := { native })`, `decide (revert := false) (config := { native })`, `debug.terminalTacticsAsSorry`, `_root_.sorryAx`, `set_option warn.sorry false`, `initialize`, `builtin_initialize`, `partial def`, `unsafe def`, `@[ extern ]`, multiline `@[\n implemented_by \n]`, `macro`, `elab`, `run_cmd`, `run_meta`, `#eval`, `#exit`, `import Lean`, `0`-theorem files, and non-`bool` `check_pinned_sha` (`1, 0, "true", None`) ALL cleanly rejected; clean `decide (native := false)`, `decide (native := Bool.false)`, comments, and string literals all passed (`0` FP).
- **Scope Note `S96-N1` [LOW]:** `_LEAN4_IMPORT_RE` (L1381) explicitly permits `import Std` (`lean_rc=0`, `ACCEPTED`), which is looser than Track S96's pure-`Init` (`0`-external-import) claim; additionally, `verify_lean_file` (L1441–1442) passes `str(path)` directly to `lean` after reading `raw` rather than compiling via `--stdin` or a private `0o600` temp snapshot (minor TOCTOU window).
- **Mitigation:** Note that the shipped `BeyondLoraAndInklingLoop.lean` itself contains none of these constructs and CLI `--verify-lean` enforces SHA-256 pinning (`check_pinned_sha=True`). Still, the reusable static/live scanner must block all `6` classes (`R10-B1..B6`).

---

## 5. Blocking Finding `S96-F2` [HIGH] — Re-Signed Semantic & Domain-Invariant Forgeries on `SEC` & `FR0`

Explicit re-signed forgery testing across **`26` crafted certificates** evaluated against `SEC` (`secondary_audit_payload`), `FR0` (`verify_certificate_dict(..., full_replay=False)`), and `FR1` (`verify_certificate_dict(..., full_replay=True)`):

- **`FR1`:** **`0/26` bypasses** (`26/26` cleanly rejected).
- **`SEC` & `FR0`:** **`18/26` BYPASSES** (`13` outright unphysical domain-invariant violations + `1` algebraic power mismatch + `4` anchored-witness tampers), while **`8/26`** (`F15`, `F16`, `F21–F26`) plus all `11/11` single-field negative probes on `vocab_size..mtp_markov_rank` were rejected:

| Forgery ID | Category | Re-Signed Tamper Payload | `SEC` | `FR0` | `FR1` | Missing Check (`verify_s96_beyond_lora_inkling.py`) |
|---|---|---|---|---|---|---|
| `F01` | **Domain** | `rtx3080_8gib.streamed_vram_gb_q = -999/1` (`streamed_fits_gpu=True`) | **BYPASS** | **BYPASS** | Rejected | L494 checks `svram <= vram`, missing `svram > 0` |
| `F02` | **Domain** | `rtx3080_8gib.streamed_vram_gb_q = 0/1` (`streamed_fits_gpu=True`) | **BYPASS** | **BYPASS** | Rejected | L494 missing `svram > 0` |
| `F03` | **Domain** | `rtx3080_8gib.cold_experts_gb_q = 1000/1` (`cold_fits_host_ram=True`) | **BYPASS** | **BYPASS** | Rejected | L495 checks only `cold > 0`, no upper bound vs `model_gb_q` / host RAM |
| `F04` | **Domain** | `rank2_calibration_projection`: `base_rank = -10, nullspace_dim = 14` (`dim=4`) | **BYPASS** | **BYPASS** | Rejected | L464–475 missing `0 < br <= dim` and `0 <= ns < dim` |
| `F05` | **Domain** | `mtp_target_layer_ids = [-999, 23, 41, 48]` | **BYPASS** | **BYPASS** | Rejected | L643–646 missing `mtp_ids[0] >= 0` (or `> 0`) |
| `F06` | **Domain** | `core_start=6, core_end=6, core_layers=0, eff=24, depth_reuse=1, c_tot=0, nl_eq=0` claiming `leverage=3` | **BYPASS** | **BYPASS** | Rejected | L653–662 missing `cl > 0` (allows `0 == 3 * 0` vacuous leverage) |
| `F07` | **Domain** | `core_start = -10, core_end = 2, core_layers = 12` | **BYPASS** | **BYPASS** | Rejected | L653–654 missing `0 < cs < ce < nl` |
| `F08` | **Domain** | `s76_contractive_rho_q = -1/2, s76_3pass_error_bound_q = -1/8` | **BYPASS** | **BYPASS** | Rejected | L663–664 missing `0 < rho < 1` |
| `F09` | **Domain** | `s76_contractive_rho_q = 0/1, s76_3pass_error_bound_q = 0/1` | **BYPASS** | **BYPASS** | Rejected | L663–664 missing `rho > 0` |
| `F10` | **Domain** | `intermediate_size = -1152, intermediate_over_hidden_q = -1/2` | **BYPASS** | **BYPASS** | Rejected | L658 missing `inter > 0` |
| `F11` | **Domain** | `gate_rank = -64, c_per = -294912, c_tot = -3538944, nl_eq = -10616832` | **BYPASS** | **BYPASS** | Rejected | L656–661 missing `gr > 0` (accepts negative parameter counts!) |
| `F12` | **Domain** | `num_experts_per_tok = 0, active_expert_frac_q = 0/1` | **BYPASS** | **BYPASS** | Rejected | L657 missing `0 < ea <= ne` |
| `F13` | **Domain** | `local_layer_count = -10, global_layer_count = 34` | **BYPASS** | **BYPASS** | Rejected | L635–636 checks `glc > 0`, missing `llc > 0` |
| `F14` | **Algebra** | `divergent_3pass_error_q = 2/1` (`!= (5/4)^3 = 125/64`) | **BYPASS** | **BYPASS** | Rejected | L665 checks only `div3 > 1`, never `div3 == Fraction(5, 4) ** np_` |
| `F17–F20` | **Witness** | Swapped `workstation_32gib` VRAM (`32->20`), `qwen25_05b` dims (`896->8`), `butterfly` dims (`8->4`), `qwen25_05b` VRAM frac (`247/2048 -> 1/2`) | **BYPASS** | **BYPASS** | Rejected | Anchored S96 witness dimensions/values unbound in `SEC` |
| `F15,F16,F21–F26` | **Controls** | Negative `probe_norm_sq`, decimal-string mismatches, tampered Lean/upstream/Inkling SHAs, extra sub-dict keys, `n2_claims = 1` | Rejected | Rejected | Rejected | Properly enforced |

---

## 6. Hardening, Fuzzing, Mutation & Environment Parity Receipts (`100.0%` PASS)

- **All 5 Mutually-Exclusive CLI Modes:**
  - `--standalone --json | cmp -s s96_beyond_lora_inkling_certificate.json`: **`EXACT` (`0` byte diff)**
  - `--check s96_beyond_lora_inkling_certificate.json --json`: **`PASS`** (`cdce261d1ddd9f344eeac0716598d5cad17716035a753bbe62dc47a827bc626f`)
  - `--verify-lean BeyondLoraAndInklingLoop.lean --json`: **`18/18` verified** (`r10_findings=0`, `allowed_axioms=["propext"]`)
  - `--verify-upstream .. --json`: **`10/10` `UPSTREAM_VERIFIED`**
  - `--verify-inkling hf-datasets/wave7-micro-models-20261124 --json`: **`2/2` `INKLING_SPECS_VERIFIED`**
- **9-Environment Isolated Test Parity (`test_s96_r5.py`, `0` skips in EVERY run):**
  - `python3 -I -B` (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK`**
  - `python3 -I -O -B` (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK`**
  - `python3 -I -B -W error` (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK`**
  - `PYTHONHASHSEED=42` (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK`**
  - `umask 077` (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK`**
  - Bare `env -i PATH=/usr/bin:/bin`: **`Ran 9 tests — OK (0 skips)`**
  - Bare `env -i PATH=/usr/bin:/bin HOME=/nonexistent`: **`Ran 9 tests — OK (0 skips)`**
  - Isolated `chmod 644` cert + `chmod 500` RO-dir (Lean-less `HOME=/nonexistent`): **`Ran 9 tests — OK (0 skips)`**
  - Isolated `chmod 644` cert + `chmod 500` RO-dir (`ALETHEIA_REQUIRE_LEAN=1`): **`Ran 9 tests — OK (0 skips)`**
- **Direct Official v2.1 Four-Surface `zone_b_fuzzer` (`publish/aletheia-v21-upgrades`):**
  - `CLI`: **`25/25 PASS`** (`bypasses=0, crashes=0`)
  - `FR1`: **`19/19 PASS`** (`bypasses=0, crashes=0`)
  - `FR0`: **`19/19 PASS`** (`bypasses=0, crashes=0`)
  - `SEC`: **`19/19 PASS`** (`bypasses=0, crashes=0`)
  - **Combined:** **`82/82 PASS` (`100.0%`)**
- **Official `aletheia mutate` (`publish/aletheia-fast-mutate`, `--guards require_ok --workers 2 --timeout 180 --max-mutants 0 --add-cwd`):**
  - `s96_beyond_lora_inkling_oracle.py`: **`26/26 KILLED = 100.0%`** (`survived=0`, `null_mutant=passed`, `truncated=False`)
  - `verify_s96_beyond_lora_inkling.py`: **`165/165 KILLED = 100.0%`** (`survived=0`, `null_mutant=passed`, `truncated=False`)
  - **Combined:** **`191/191 KILLED = 100.0%`**
- **Independent Whole-File Pre-Order DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `workers=2`):**
  - `s96_beyond_lora_inkling_oracle.py`: **`28/28 KILLED = 100.0%`** (`survived=0`)
  - `verify_s96_beyond_lora_inkling.py`: **`157/157 KILLED = 100.0%`** (`survived=0`, incl. `2` infinite-loop timeout kills on L1207 in `_strip_lean4_r10`)
  - **Combined:** **`185/185 KILLED = 100.0%`**
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s96_beyond_lora_inkling.py test_s96_r5.py`:**
  - `publish/aletheia-fix-lean-gates-v2` (R10): **`PASS`** (`files_scanned=8, crlf=0, pycache=0, leaks=0, asserts=0, lean_findings=0, safety=0, r4=2/2`)
  - `publish/aletheia-fast-mutate`: **`PASS`** (identical `0`-finding receipt)

---

## 7. Actionable Surgical 2-File R2 Remediation Plan

Because all `6/8` core mathematical, formal, and certificate artifacts (`BeyondLoraAndInklingLoop.lean`, `lakefile.toml`, `lean-toolchain`, `s96_beyond_lora_inkling_oracle.py`, `s96_beyond_lora_inkling_certificate.json`, `REPORT.md`) are `100.0%` verified, R2 requires edits to **ONLY `verify_s96_beyond_lora_inkling.py` and `test_s96_r5.py`**:

1. **Close `S96-F1` (`verify_s96_beyond_lora_inkling.py`):**
   - Add `\b(?:dbg_trace|dbgTrace|dbgTraceVal|dbgTraceIfShared)\b` to `_LEAN4_HARD_LINE_RULES` (or `_LEAN4_SPOOF_RE`).
   - Add `(?<!\.)\bopaque\b` to `_LEAN4_PARTIAL_DECL_RE` / `_LEAN4_HARD_LINE_RULES` (covering `opaque` and `noncomputable opaque`).
   - Add `export`, `init`, and `builtin_init` to `_LEAN4_HARD_ATTR_RE` (`\b(extern|implemented_by|csimp|export|init|builtin_init)\b`).
   - Add `#guard_msgs(?![\w'!?])` to `_LEAN4_SPOOF_RE`.
   - *(Optional hardening for `S96-N1`: restrict `_LEAN4_IMPORT_RE` to pure `Init` only, and compile via `--stdin` or a private `0o600` temp snapshot after reading `raw`.)*
2. **Close `S96-F2` (`verify_s96_beyond_lora_inkling.py`):**
   - In `_audit_roofline_entry`: enforce `svram > 0`, `svram <= vram`, and `0 < cold < mod` (plus host-RAM sanity bound).
   - In `_audit_nullspace_entry`: enforce `0 < br <= dim` and `0 <= ns < dim` (with `br == dim` iff `expect_saturated`).
   - In `_audit_pillar3`: enforce `llc > 0`, `0 < cs < ce < nl`, `cl > 0`, `gr > 0`, `0 < ea <= ne`, `inter > 0`, `mtp_ids[0] >= 0`, `0 < rho < Fraction(1, 1)`, and `div3 == Fraction(5, 4) ** np_`.
   - Pin or bound the anchored Track S96 witness dimensions/constants (`F17–F20`) in `secondary_audit_payload` so `FR0` and `SEC` reject witness-value fabrication too.
3. **Add Regression Coverage (`test_s96_r5.py`):** Add explicit tests for `R10-B1..B6` and `F01–F14` + `F17–F20`, preserve `100.0%` `aletheia mutate`, `100.0%` `BoolOp`, `82/82` v2.1 ZBF, `9/9` env parity (`0` skips), dual `audit-check PASS ×2`, and `6/8` core files bit-identical untouched.
