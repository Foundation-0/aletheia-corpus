# Cross-Architecture External Audit Report — `AUDIT-ALETHEIA-R13B-DELTA3` (`Foundation-0/aletheia`, `feat/r13b-bv-decide-and-manifest-hardening @ 3c557e82`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-R13B-DELTA3` (`#3609` / `#3607`, delta follow-up to `#3545` `AUDIT-ALETHEIA-R13B-DELTA2`)
- **Repository / Branch / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), branch `feat/r13b-bv-decide-and-manifest-hardening` at `3c557e82a805a52bf174b22c863c319c2aa02d6d` (rebased onto `origin/main` at `72a0ad590e8a4a733a07f382368580e52afe93d6`, `4` files changed, `+1,728/-96`)
- **Timestamp (UTC):** `2026-11-26T10:37:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`--permission-mode dontAsk`, resumed session `5bd5cd72-7fac-41e8-a75a-770a147bfa8b`) — strict read-only isolated worktree snapshot (`724` files)
  2. `vibe 3.1.4` (`--model zai-glm-5-3`, recovered session `0c0596d3-0c76-4c7c-7e4f-078e86400541` with `--disabled-tools bash --disabled-tools read_file --max-turns 1`) — strict read-only isolated worktree snapshot (`724` files) *(Note: an initial `grok` invocation returned HTTP `403` safety refusal on prompt terminology; replaced with `vibe` per routing fallback rules.)*
  3. **Direct Router Verification:** Directly verified `18/18` `aletheia/lean_r13b.py` mutation passes (both default & `--guards require_ok`), all `3` `aletheia audit-check` scopes (`PASS`), `M036/M037` regression assertions in `tests/test_lean_r13b_r5.py:832-866`, `tests/run_all.py` `253/253 OK`, `git merge-tree` vs `origin/main` (`9ed777ff...`) & vs `feat/evidence-tracks-s121-s124-s127 @ 6d233c64` (`22ebb998...`), `PRE == POST`, and `/dev/shm` scratch cleanup.

---

## 1. Overall Verdict: **PASS** (Zero Working Bypasses; All Prior Blockers & Advisories Closed; `4` Cleanliness/Edge Advisories)

Across **`96` live `Lean 4.36.0` probes** (`70` compiled sources + `4` axiom-log lines in `vibe` + `26` probes in `claude` + transitive `Std` `.olean` closure analysis):
- **Working live bypasses found: `0`** (`lean rc == 0` with leaked axiom or `sorry` AND `audit_lean4_source clean == True` NEVER occurred).
- **All prior R13b DELTA2 blockers (`E1`, `C3`, `B1`, `B3`, `B4`, `B5`, `B6`) and advisories (`A1'`, `A2'`, `D1`, `D2`) are VERIFIED CLOSED** in `aletheia/lean_r13b.py` (`648` lines) + `aletheia/audit_check.py` + `tests/test_lean_r13b_r5.py` (`869` lines).
- **PR #34 (`LEAN4_DECIDE_NATIVE` at `audit_check.py:1427,1441`) and PR #35 (`safety_max_file_bytes` at `audit_check.py:2247,2262-2268`) rebase invariants are intact.**
- All determinism (`253/253 OK ×3`), `18/18` mutation (both guard modes), `3/3` `audit-check`, and `2/2` `git merge-tree` gates PASS with `PRE == POST`, `DIRTY=0`, `PYC=0`, `ELF=0`.
- `4` non-blocking advisories (`A1`–`A4`) are documented for follow-up cleanup.

---

## 2. Live `Lean 4.36.0` Exploit-Closure Matrix (`0` Bypass Rate)

Toolchain verified live: `Lean 4.36.0` (`commit 611c117bfaf7...`) with `Std.Tactic.BVDecide` `.olean` libraries resolved. Exact toolchain transitive dependency audit confirms `Std` and `Std.Tactic` are the **only** `Std`/`Init` umbrella modules importing `Std.Tactic.BVDecide`, matching `BV_DECIDE_UMBRELLA_MODULES`. In `Lean.Meta.Native.nativeEqTrue`, `decide` / `native_decide` and `bv_decide` are the only callers.

| Exploit Family Tested | Live `lean rc` | Axiom / Sorry Leakage (if `rc=0`) | `audit_lean4_source` / Log Scanner | Closure Status |
|---|---|---|---| :---: |
| **`E1` / `B2` Guillemet/Umbrella `bv_decide`** (`import«Std».Tactic.BVDecide`, `import«Std»`, `import«Std».«Tactic».«BVDecide»`, `import«Lean».Elab`, `import«Lean».Elab.Tactic.Grind.BVDecide`, `import all«Std»`) | `0` (or `1` on `import all`) | `_native.bv_decide.ax_*` when `rc=0` | `clean=False`: `LEAN4_BV_DECIDE_IMPORT`, `LEAN4_BV_DECIDE`, `LEAN4_NON_INIT_IMPORT` | **CLOSED** |
| **`B1` / `B4`–`B6` Interpolated String / Macro / Elaborator Masks** (`def m!`, `logInfo`, `v!`, `throwError`, `reportIssue!`, glued `m!"{"`, `dbg_trace "{"`, `Macro.trace[...]`, multiline `macro`, 3-line `syntax`, 5-line `macro ... interpolatedStr`, `elab` + interp) | `0` (`1` glued / `elab`) | `sorryAx` / `_native.decide.ax_*` when `rc=0` | `clean=False`: `LEAN4_SORRY` / `LEAN4_DECIDE_NATIVE` via dual-projection, `LEAN4_META_SYNTAX_ESCAPE`, `LEAN4_DBG_FFI_ESCAPE` | **CLOSED** |
| **`N1` / `B3` Ambiguous Lexing & Raw-String Adj.** (`#check'"'`, `#print'"'`, `#evalr"\ "`, `#eval!r"\"`, `#kx'"'+"`, `#kxr"\"  "`, `#kα'"'+"`, `#k_'"'+"`, `#checkx'"'+"`, custom `syntax "#mycmd"`) | `0` / `1` | `sorry` when `rc=0` | `clean=False`: `LEAN4_AMBIGUOUS_LEXING` (+ `LEAN4_EVAL_SPOOF`, `LEAN4_SORRY`) | **CLOSED** |
| **`B4` `decide +native` / `DecideConfig` Bindings / `native_decide`** (`decide +native`, `+«native»`, `(config := {native := true})`, `(native := !false)`, bound `cfg : DecideConfig`, `{ ... with native := true }`, `⟨false,true,true,false⟩`, `native_decide`) | `0` | `_native.decide.ax_1_1`, `_native.native_decide.ax_1_1` | `clean=False`: `LEAN4_DECIDE_NATIVE` / `LEAN4_NATIVE_DECIDE`; `{native := false}` clean (`0` FP) | **CLOSED** |
| **Multiline `debug.skipKernelTC` & Axiom-Log Replay** (`set_option\n(debug.)skipKernelTC true`, live `_native.decide.ax_1_1` / `_native.grind.ax_0` / `Lean.ofReduceNat`) | `0` / `1` | live native axioms | `LEAN4_SKIP_KERNEL_TC`; `scan_lean4_axiom_log_text` catches all 3 (`LEAN4_NATIVE_AXIOM`, `LEAN4_OF_REDUCE_NAT`) | **CLOSED** |
| **Negative / Benign Controls** (`s!"a {if true then "sorry" else "ok"} b"`, doc comments, nested block comments, char literals `'"'`, standard `[propext, Classical.choice, Quot.sound]`) | `0` | none | `clean=True` (`0` false positives) | **PASS** |

---

## 3. Executed Gates & Verification Matrix

| Gate | Command / Target | Directly Observed Result |
|---|---|---|
| **Git Provenance & Diff Scope** | `HEAD` (`3c557e82`) vs `HEAD^` / `origin/main` (`72a0ad59`) | DCO `Signed-off-by: shahid arifuddin`, exact diffstat **`4` files `+1,728/-96`**: `aletheia/audit_check.py`, `aletheia/lean_r13b.py`, `tests/test_lean_and_gates_hardening.py`, `tests/test_lean_r13b_r5.py`; PR #34 & PR #35 lines verified intact |
| **Merge-Tree (Main & Wave 11-15)** | `git merge-tree --write-tree` vs `origin/main` & `6d233c64` | **2/2 RC=0**: `9ed777ffa1365096dacbd25e1859743a1aa27760` (vs `origin/main`) & `22ebb9988d90e919f7ea843681c59fbb009c3f1b` (vs `feat/evidence-tracks-s121-s124-s127 @ 6d233c64`) |
| **3-Mode Isolated Suite (`tests/run_all.py`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`253/253 OK` ×3**, `0` failures, `13/13` (`100.0%`) internal R5 self-check; identical normalized JSON stdout `SHA-256 = 8fe5ead4...` across all 3 modes |
| **Targeted Tests** | `test_lean_r13b_r5.py` (`7` tests) & `test_lean_and_gates_hardening.py` (`9` tests) | **`7/7 OK` (`0.160s`)** & **`9/9 OK` (`25.469s`)**; `M036/M037` exact/child/sibling/project-import regression cases present & green (`tests/test_lean_r13b_r5.py:832-866`) matching `audit_check.py:1384-1395` |
| **Mutation (`aletheia/lean_r13b.py`)** | Default AND `--guards require_ok` (`--max-mutants 0 --workers 4`) | **`18/18 = 100.0%` PASS (Default)** & **`18/18 = 100.0%` PASS (`--guards require_ok`)** (`0` survived, `null_mutant: passed`) |
| **`aletheia audit-check` (`3` scopes)** | `aletheia/` (`--lean-audit --strict-ancestors --safety-scan --strict-unseeded`), `tests/test_lean_r13b_r5.py`, `.` (`724` files) | **`3/3 PASS`** (`0` leaks, `0` bare asserts, `0` safety findings across `22`, `1`, and `724` scanned files) |

---

## 4. Non-Blocking Advisories (`A1`–`A4`) & Read-Only Hygiene

- **[ADVISORY `A1`] Dead shadowed Lean lexer tables in `aletheia/audit_check.py:884-922, 981-1003`:** Old lexer constants & helper (`_LEAN4_ID_FIRST_CHARS`, `_LEAN4_WORD_CONT_CHARS`, `_LEAN4_INTERP_BANG_WORDS`, `_LEAN4_INTERP_KEYWORDS`, `_LEAN4_TRACE_BRACK_WORDS`, `_LEAN4_SIMPLE_GUILLEMET_INNER_RE`, `_match_lean4_char_literal_end`) migrated to `aletheia/lean_r13b.py` remain shadowed in `audit_check.py` with zero callers (`count=1` for 9 symbols). Moreover, `audit_check.py:907` `_LEAN4_WORD_CONT_CHARS` omits `'`, creating divergence risk vs `lean_r13b.py`, and `:884` lacks a PEP-8 blank-line separator. Recommend deleting the dead duplicate block.
- **[ADVISORY `A2`] Guillemet `#cmd` glued-quote scanner blind spot (`aletheia/lean_r13b.py:128,152`):** `match_lean4_hash_command_end` (`:137`) stops at `«`, so `audit_lean4_source` returns `clean=True` on malformed `#check«x»'"'+"` / `#k«x»'"'+"`. Not live-exploitable (`lean 4.36.0` returns `rc=1`, `0` axioms leaked). Extending command parsing past `«...»` segments closes this cleanly.
- **[ADVISORY `A3`] ASCII-only `_LEAN4_GUILLEMET_IDENT_RE` (`aletheia/audit_check.py:759`):** Only strips `«...»` on `[A-Za-z_][A-Za-z0-9_']*`, whereas `lean_r13b.py:174` `is_lean4_safe_guillemet_ident` checks `_LEAN4_WORD_CONT_CHARS` (Unicode/digits). No live exploit found.
- **[ADVISORY `A4`] Dual-projection mode scope & scanner C-style comment note:** Under default policy `import Lean` already triggers `LEAN4_NON_INIT_IMPORT`, so all-or-nothing custom macro dual projection matters only with `allow_non_init_imports=True`; separately, the lexer strips C-style `/* ... */` comments as comments even though Lean 4.36.0 rejects them (`rc=1`, fail-closed).

### Strict Read-Only & Environment Hygiene
- `PRE == POST` byte-identical across all **`724/724`** files in both collaborator snapshots (`repo_1` and `repo_2`), `DIRTY=0`, `PYC=0`, `ELF=0`, `HEAD` unchanged (`3c557e82...`).
- Source repo `SRC_DIRTY=0`, `SRC_PYC=0`; temporary `/dev/shm/r13b*` scratch and raw CLI snap dirs cleaned (`CLEANUP OK`), zero pushes executed.
