# Collegial Read-Only Security & Hardening Review: `1337isnot1337/verifier`

- **Target:** `https://github.com/1337isnot1337/verifier` (`isPrivate: false` verified live)
- **Reviewed Commit:** `1e009d7adeb43a1ddffe8b8148be4bebba69e720` (`2026-10-17`, *"Rank an open endpoint below an attained tie on exponent boards"*)
- **Baseline Tests:** `83/83` existing unit tests pass (`python3 -B -m unittest discover -s tests -q`, `0.246s`)
- **Methodology:** Full read-only source review across `scripts/*`, `.github/workflows/*`, `profiles/*`, `docs/*`, and `tests/*`, followed by isolated live `Lean 4.36.0` + `lake` PoCs in a private `/tmp` directory (`PYTHONDONTWRITEBYTECODE=1`; read-only clone cleaned after inspection; zero GitHub writes).
- **Overall Assessment:** **`1337isnot1337/verifier` has an exceptionally well-engineered core sandbox and trust boundary.** Most Wave-10 verifier pitfalls (`LEAN_PATH`/`ELAN_*`/`LD_PRELOAD` host env injection, untrusted `lakefile.toml` `srcDir`, symlinks/submodules/hooks, `>4300`-digit integer DoS, duplicate manifest keys, unframed hash collisions) are **already blocked cleanly**. Our live testing surfaced **4 genuine, live-reproducible hardening improvements** (2 high-value defense-in-depth / correctness fixes + 2 parser edge cases), all with minimal surgical fixes.

---

## 1. Confirmed Live-Reproducible Findings (`4`)

### Finding 1 `[HIGH]` — Persistent Writable `.lake/build/lib/lean/` Shadows Toolchain Stdlib (`Init`/`Std`/`Lean`) Across `lean` -> `audit` -> `nanoda` Phases

- **Locations:** `scripts/verifier.py:376-380, 430-492`; `scripts/inside.py:23-38`
- **Mechanism:**
  1. `sandbox_args()` (`scripts/verifier.py:377, 380`) bind-mounts `stage/.lake/build` and `WORK/scratch` (`/tmp`) **read-write** across all three phases (`lean`, `audit`, `nanoda`).
  2. The author's comment at `scripts/inside.py:26-28` explicitly identifies this threat (*"Submission code can write build products. Never trust its copy of the challenge `.olean`/trace on a later run"*), and attempts to mitigate it at `scripts/inside.py:29-35` by deleting only `stage/.lake/build/{lib/lean,ir}/VerifierChallenge.*` before `lean`/`nanoda` (and deleting nothing before `audit`).
  3. However, `lake env` sets `LEAN_PATH` in the order:
     `stage/.lake/packages/<deps>/.lake/build/lib/lean : stage/.lake/build/lib/lean : <toolchain>/lib/lean`
     While read-only dependency packages (`Mathlib`) precede `stage/.lake/build/lib/lean`, the writable build directory **`stage/.lake/build/lib/lean` precedes `<toolchain>/lib/lean`** (`Init`, `Std`, `Lean`).
  4. During `verify_lean`, untrusted submission compile-time code (`#eval`, `elab`, `run_cmd`) runs inside `bwrap` with full write access to `stage/.lake/build/lib/lean/` and can plant shadowed `Init*.olean`, `Std*.olean`, or `Lean*.olean` files that survive `inside.py:29-35` cleanup and are loaded during `audit` and `verify_nanoda` (including when `verify_nanoda` rebuilds `VerifierChallenge.lean`). Note also that in `submission-check.yml:143-159`, `verify_nanoda` runs even when `verify_lean` exits non-zero (`continue-on-error: true`).
- **Live PoC (`Lean 4.36.0` + `lake`):**
  - Confirmed exact `LEAN_PATH` ordering: `<stage>/.lake/build/lib/lean` sits ahead of `<toolchain>/lib/lean`.
  - Planted crafted `Std/Data/HashMap.olean` in `.lake/build/lib/lean/Std/Data/HashMap.olean`, ran `inside.py:29-35`'s exact cleanup (`VerifierChallenge.*` only), then loaded `import Std.Data.HashMap`: **`POC1_STD_SHADOW=SHADOWED_SUCCESSFULLY`** (`Unknown identifier Std.HashMap`).
  - Planted crafted `Init.olean` in `.lake/build/lib/lean/Init.olean`, ran `inside.py:29-35` cleanup, then ran `lake build VerifierChallenge`: **`POC1B_INIT_SHADOW=HIJACKED_VERIFIERCHALLENGE_BUILD`** (`error: VerifierChallenge.lean:1:0: (interpreter) unknown declaration 'Lean.Name.mkStr1'`).
- **Honest Scope Note:** `Mathlib.*` `.olean`s in `.lake/packages/mathlib/.lake/build/lib/lean` come *before* `stage/.lake/build/lib/lean` on `LEAN_PATH` and cannot be shadowed this way; toolchain modules (`Init`, `Std`, `Lean`) and any non-`VerifierChallenge.*` artifacts in `.lake/build` / `WORK/scratch` can.
- **Recommended Fix:** Give `verify_nanoda` a fresh empty `.lake/build` and fresh `WORK/scratch` (or wipe them on the host side outside `bwrap` before `verify_nanoda`), and/or pre-compile `VerifierChallenge` into an immutable read-only overlay before any untrusted submission code ever executes.

---

### Finding 2 `[HIGH / MEDIUM]` — `VerifierAudit.lean` Axiom Audit Rejects Valid 0-Axiom Proofs AND Can Be Spoofed by Submission `elab (priority := high)`

- **Locations:** `scripts/verifier.py:272-273, 475-483`; `scripts/inside.py:23-24`; `scripts/verdicts.py:33-38`
- **Bug 2A — Valid Axiom-Free Theorems Are Falsely Rejected:**
  - When a Lean 4 theorem depends on **no** axioms, `#print axioms T` prints `'T' does not depend on any axioms` (not `'T' depends on axioms: []`).
  - `scripts/verifier.py:477` matches only `re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]'`.
  - **Live PoC (`Lean 4.36.0`):** `theorem Race.bound : 1 + 1 = 2 := rfl` -> stdout `"'Race.bound' does not depend on any axioms"` -> `reported = {}` -> `audit_status = 'invalid_output'` -> `verdicts.admission()` returns `('not_verified', 'axiom_audit_incomplete')`. A strictly stronger constructive (0-axiom) proof is rejected!
- **Bug 2B — `#print axioms` Output Spoofable by Submission Command Elaborator + Unanchored `hits[-1]`:**
  - `VerifierAudit.lean` (`scripts/verifier.py:272-273`) runs `import <solution_module>` followed by `#print axioms <name>`, elaborating `#print axioms` inside the submission's imported syntax/elaborator environment.
  - **Live PoC (`Lean 4.36.0`):** A 4-line `Submission.lean` proving `theorem Race.bound : False := sorry` alongside:
    ```lean
    import Lean
    theorem Race.bound : False := sorry
    elab (priority := high) "#print" "axioms" id:ident : command => do
      IO.println s!"'{id.getId}' depends on axioms: [propext]"
    ```
    compiles cleanly (`rc=0`), and running `lean VerifierAudit.lean` exits `rc=0` with `stderr=""` and `stdout="'Race.bound' depends on axioms: [propext]"` — causing `verifier.py:475-483` to record `reported_axioms = {'Race.bound': ['propext']}` and `audit_status = 'passed'` while hiding `sorryAx`!
  - Independently, `verifier.py:477-478` uses unanchored `re.findall` and takes `hits[-1]`: if an earlier line reports `[sorryAx]` and a later line reports `[propext]`, `hits[-1]` silently picks `[propext]`.
- **Honest Scope Note:** `Comparator` independently checks `permitted_axioms` on the exported `.olean` in the `lean` and `nanoda` phases, so Bug 2B cannot forge an admitted proof by itself; it compromises the independent `axiom_audit` defense-in-depth layer and lets a submission forge `receipt.json`'s `reported_axioms` (for example, hiding `Classical.choice` or `sorryAx` in `audit.log`).
- **Recommended Fix:**
  1. Accept exact anchored `^'<name>' does not depend on any axioms$` (`-> []`) alongside `^'<name>' depends on axioms: \[([^\]]*)\]$`, and fail closed if any theorem matches `!= 1` time or unexpected lines appear (drop `hits[-1]`).
  2. Query axioms via `Lean.importModules` + `Lean.collectAxioms` in a small trusted `lean --run` script instead of elaborating `#print axioms` in `Submission`'s syntax environment (immune to submission `syntax`/`elab`/`macro` overrides).

---

### Finding 3 `[MEDIUM]` — `strip_comments()` Rejects Valid Lean Files Containing `"/-"` in String Literals

- **Location:** `scripts/verifier.py:109-124`
- **Mechanism:** `strip_comments()` scans the entire source file (`path.read_text()`) tracking `/-` and `-/` without skipping string literals (`"..."`).
- **Live PoC (`Lean 4.36.0`):** `def marker : String := "/- not a comment"\ntheorem t : 1 = 1 := rfl` compiles cleanly (`lean_rc=0`), yet `verifier.strip_comments()` raises `ValueError: unclosed block comment in source`, rejecting a valid submission during `prepare()`.
- **Recommended Fix:** Skip double-quoted string literals (handling `\"` and `\\` escapes) AND Lean 4 `Char` literals (`'...'`, including `'\"'`, `'\''`, `'\\'`) when `depth == 0` in `strip_comments()` so a `Char` literal containing `"` (e.g. `def c : Char := '"'`) cannot accidentally open a string literal. *(Note: `1337isnot1337/verifier` has no static Lean trust-escape scanner — it relies on `Comparator`/`lean4export`/`nanoda` — so the `Char := '"'` scanner-masking attack does not bypass proof soundness here; handling `'...'` cleanly simply prevents a regression when adding string-skipping to `strip_comments()`.)*

---

### Finding 4 `[MEDIUM]` — `plan_sources()` Bypassed by Valid Multiline `import\n  <Module>` Syntax

- **Location:** `scripts/verifier.py:140-154`
- **Mechanism:** `plan_sources()` checks each line independently with `re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', s)` and `break`s on the first non-matching line. In Lean 4, whitespace including newlines is permitted between `import` and the module name.
- **Live PoC (`Lean 4.36.0`):**
  - `import\n  VerifierChallenge\ntheorem t : x = 1 := rfl` compiles cleanly (`lean_rc=0`), yet `plan_sources()` breaks on line 1 (`"import"`) and returns `[['Submission']]`, bypassing both the reserved-module rejection (`VerifierChallenge` / `VerifierAudit`) and dependency-chain serialization (`lake-shim`).
  - `import\n  Helper\nimport VerifierChallenge` (`lean_rc=0`) likewise returns `[['Submission']]`, and cyclic `import\n  B` + `B.lean: import Submission` bypasses cycle detection (`[['Submission']]`).
- **Honest Scope Note:** `Comparator` still rejects proofs reusing `VerifierChallenge`'s `sorry`-proved target (via `sorryAx`), and both `import «VerifierChallenge»` and `import all VerifierChallenge` are already rejected by `plan_sources()`. The real impact is bypassing `plan_sources()`'s reserved-module check, cycle check, and per-chain `lake-shim` memory serialization.
- **Recommended Fix:** Tokenize the comment-stripped header across newlines (or explicitly reject a bare `import` token without a module name on the same line) before breaking out of the header loop.

---

## 2. Law-4 Negative Controls — Already Blocked Cleanly (`0` Noise)

Every other Wave-10 verifier attack class was verified to be **already mitigated** in `1337isnot1337/verifier`:

| Attack Class | Status in `1337isnot1337/verifier` | Code Reference |
|---|---|---|
| Host `LEAN_PATH` / `ELAN_*` / `LD_PRELOAD` injection | **Already blocked** — `bwrap --clearenv` + explicit minimal `--setenv` allowlist | `scripts/verifier.py:380-389` |
| Untrusted `lakefile.toml` `srcDir` / `lake-manifest.json` | **Already blocked** — submission Lake files are ignored; trusted `lakefile.toml` is generated from reviewed profile | `scripts/verifier.py:174-191, 274-276` |
| Git hooks, submodules, LFS, symlinks, executables | **Already blocked** — `core.hooksPath`, `protocol.file.allow=never`, `filter.lfs.*`, strict `mode == 100644` | `scripts/verifier.py:97-99, 249`; `scripts/pr_submissions.py:154` |
| R12 Lean escapes (`native_decide`, `sorryAx`, `ofReduceBool`, `implemented_by`, `@[init]`, `dbgTrace`) | **Already contained** — kernel-level `Comparator` + `lean4export` + `nanoda` axiom/defeq checks + `bwrap --unshare-all` / `landrun` / `~AF_UNIX` | `scripts/verifier.py:280-283, 372-390, 443-447` |
| `>4300`-digit rational string DoS | **Already blocked** — numerator/denominator capped at 18 digits | `scripts/submissions.py:39` |
| Unframed hash collisions / duplicate manifest keys / zip traversal | **Already blocked** — canonical JSON hashing, `object_pairs_hook=unique`, strict archive filename regex & size cap | `scripts/submissions.py:25-30`; `scripts/queue_lease.py:58-63`; `scripts/pr_submissions.py:169-176, 350-360` |
| `nanoda` unexpected rejection fail-open | **Already fail-closed** — unrecognized non-zero exit routes to `pending_review` (never `passed`) | `scripts/verdicts.py:25-29, 57` |
