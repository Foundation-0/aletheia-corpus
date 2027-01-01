# Uncached Transitive Axiom Audit Note (`LPI-508` Safety-Hardening Strike)

**Date:** `2027-01-01`
**Toolchain Audited:** Lean `4.37.1` (`[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/`)
**Scope:** Read-only root-cause audit of Lean 4.37.1 `Lean.CollectAxioms`, our own Lean verification tooling (`aletheia-s168-velocity-engine`, `aletheia-research` plugin/MCP, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/`), live Lean 4.37.1 reproducers, and a zero-dependency tested uncached fixed-point replacement (`uncached_axiom_audit.lean`).
**SOP-26 Status:** Root cause was reported first (`#9291`) with zero prior modifications. Under coordinator authorization (`#9293`), **Option A (Systemic Fix)** was applied and verified across `aletheia-s168-velocity-engine` and `aletheia-research`, with 2 pairwise-distinct Alternates (Option B & Option C) documented in §5 below.

---

## 1. Root Cause Confirmed Live in Lean `4.37.1` (`Lean/Util/CollectAxioms.lean`)

Inspecting `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/src/lean/Lean/Util/CollectAxioms.lean` confirms the premature-cache bug is **still live in Lean `4.37.1`**:

1. **Premature `#[]` sentinel cached across shared DFS state (`CollectAxioms.lean:51-77`):**
   - `CollectAxioms.collect` inserts `seen := s.seen.insert c #[]` (L53) *before* recursing into `c`'s type, value, or constructors.
   - When `exportedAxiomsExt` serializes `.olean` precomputed axiom tables in `exportEntriesFnEx` (L128-145), it runs `allNames.mapM (CollectAxioms.collectAndGet s.find?)` inside **one shared `CollectAxioms.State`** in `PHashMap.foldStage2` iteration order.
   - On any cyclic declaration group (single inductive ↔ constructor, or mutual inductive `A ↔ B`), whichever node `u` is entered first installs `seen[u] := #[]`. When `u` recurses into a cycle partner `v` whose own edges do not directly reach the axiom except via `u`, `v` hits the sentinel `seen[u] == #[]`, finishes with `collected = {}`, and **permanently caches `seen[v] := #[]` into the `.olean` `exportedAxiomsExt` table**.
   - Later, `u` visits its tainted constructor, discovers the axiom, and caches `seen[u] := #[ax]`, leaving `v`'s cached entry permanently poisoned as `#[]`.
   - Any downstream module importing that `.olean` (`loadExts := true`, the default for `lean` and `#print axioms`) hits `extFind? env v = some #[]` (L42-44) and short-circuits without ever inspecting `v` again.

2. **Secondary missing kernel-closure edges (`CollectAxioms.lean:64-68`):**
   - `| some (.recInfo v) => collectExpr v.type` omits `v.all` and `v.rules` (`r.ctor` and `r.rhs`).
   - `| some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collect extFind?)` omits `v.all` (disconnected mutual-inductive block partners) and attached recursors.
   - `| some (.quotInfo _) => pure ()` omits `v.type`.

3. **Graph-theoretic note on `loadExts := false` vs `loadExts := true`:**
   - For a *single* root `r` walked in a fresh `State` with `loadExts := false` (`exportedAxiomsExt` empty), DFS ancestor unwinding prevents `r` itself from missing an axiom along `collectAxiomsEdges` (any node `v_j` whose active `#[]` sentinel truncated a descendant `v_{i+1}` is an ancestor of `v_{i+1}`, so `v_j` still traverses its remaining edges and returns the axiom to `r`).
   - The silent drop explodes whenever `State.seen` is shared across declarations — which happens unconditionally in every `.olean` export (`exportEntriesFnEx`) and therefore affects every downstream `#print axioms` and `Lean.collectAxioms` call under `loadExts := true`.

---

## 2. Vulnerability Audit of Our Own Tooling (Read-Only Inventory)

Checked binaries on host: `lean`, `lake`, `leanchecker` are installed; `nanoda`, `nanoda_bin`, `leanexport`, `lean4export`, and `con-leche` are **not installed** on PATH (so `claims-lock verify --secondary-kernel` cannot currently run on this host).

| Component & File | Mechanism Used | Vulnerable to `CollectAxioms` Bug? | Exact Gap / Exposure |
| :--- | :--- | :--- | :--- |
| **`aletheia claims-lock --axioms`** (`aletheia/claims_lock.py:572-583`, `measure_axioms`) | Emits `import <mod>` + `#print axioms _root_.<name>` and runs `lake env lean` (`loadExts := true`). Paired with static source scan on local `lean_dir`. | **YES (DIRECTLY VULNERABLE)** | Reads poisoned `exportedAxiomsExt` across `.olean` imports. Local `axiom`/`sorry` in `lean_dir` is usually caught by static `audit_lean4_source`, **but** axioms/sorries inside imported dependencies, macro-generated declarations, or standard-axiom tracking (`Classical.choice` / `propext` drift) are silently under-reported. |
| **`aletheia claims-lock verify --leanchecker`** (`aletheia/claims_lock.py:663-670`) | Runs `lake env leanchecker --fresh <mod>`. | **NO AXIOM ALLOWLIST** | `leanchecker --fresh` checks kernel type-correctness only — confirmed live below that `leanchecker --fresh ModT` returns **`RC=0`** on a module containing both `secretAxiom` and `sorryAx`. |
| **`aletheia claims-lock verify --secondary-kernel`** (`aletheia/claims_lock.py:678-696`) | Exports via `leanexport` and replays in `nanoda` with `permitted_axioms` + `unpermitted_axiom_hard_error: true`. | **IMMUNE WHEN INSTALLED, CURRENTLY UNAVAILABLE** | Independent of `Lean.collectAxioms`, but optional and blocked on this host because `nanoda` and `leanexport` are not installed. |
| **`aletheia claims-lock --satisfiable-hypotheses lean`** (`aletheia/hypothesis_witness.py:781, 1196, 1232`) | Calls `Lean.collectAxioms companion` and `Lean.collectAxioms c.name` inside an embedded Lean script loaded with `importModules ... {}` (default `loadExts := false`). | **ACCIDENTALLY SHIELDED FROM `.olean` CACHE; FRAGILE + MISSING KERNEL EDGES** | Currently avoids `exportedAxiomsExt` *only* because L1232 omits `loadExts := true` (for an unrelated `smartUnfolding` reason). Still inherits `CollectAxioms.lean`'s missing `recInfo.rules`/`inductInfo.all` edges and would silently regress if `loadExts` is ever enabled or `State` shared. |
| **`aletheia audit-check --lean-audit`** (`aletheia/audit_check.py:1561-1604`, `aletheia/lean_r13b.py:430-465`) | Static lexer/regex scan of local `.lean`, `lakefile`, `lake-manifest.json`, plus static text scan of `*axiom*.{log,txt,out}` logs. | **YES (INDIRECTLY VIA AXIOM LOGS + NO `.olean` WALK)** | Does not inspect compiled `.olean` graphs. If `*axiom*.log` was produced by `#print axioms` / `Lean.collectAxioms`, dropped axioms are already missing from the log text before `scan_lean4_axiom_log_text` runs. |
| **`aletheia-mcp` `lean_verify` tool** (`~/.gemini/config/plugins/aletheia-research/mcp_server/handlers.py:627-785`, `security.py:441-460`) | Static regex `scan_lean_source` + `lake build`/`lean` + optional `leanchecker --fresh`. | **YES (NO COMPILED AXIOM WALK)** | Does not run any kernel-environment axiom walk (neither `collectAxioms` nor uncached fixed-point); relies solely on local source regexes plus `leanchecker --fresh` (which accepts `sorryAx` and custom axioms). |
| **Plugin Rule `rules/lean_guard.md`** (`~/.gemini/config/plugins/aletheia-research/rules/lean_guard.md:13-18`) | Instructs agents to verify via `#print axioms <thm>` + `leanchecker --fresh`. | **YES (DOCUMENTS VULNERABLE CHECK)** | Mandates `#print axioms <thm>` without an uncached fixed-point walk for multi-module imports. |
| **Calibration Script** (`scripts/benchmark_fleet_calibration.py:12, 258, 275`) | Runs `#print axioms` + `leanchecker --fresh`. | **YES** | Vulnerable on any multi-module benchmark target with cyclic declarations. |

---

## 3. Live Lean `4.37.1` Reproducers (Executed & Verified)

All runs executed via `host_resource_guard.py --pool lean` using `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean -M 2048 -j 1` and `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker`. Temporary files were removed after verification.

### 3.1 Minimal Reproducers Hiding `secretAxiom`, `sorryAx`, and `Classical.choice` from `#print axioms`

In `ModS.lean` (compiled to `ModS.olean`):
- Single inductive `Sneaky` (`| clean : Sneaky | tainted : secretAxiom → Sneaky`)
- Single inductive `SneakySorry` (`| clean : SneakySorry | tainted : (have : True := sorry; True) → SneakySorry`)
- Mutual inductive `CycleC ↔ CycleD` (`CycleC.cleanC`, `CycleC.fromD`, `CycleD.fromC`, `CycleD.taintD : secretAxiom → CycleD`)
- Mutual inductive `ChoiceA ↔ ChoiceB` (`ChoiceA.fromB`, `ChoiceA.taintA : (Classical.choice ⟨()⟩ = ()) → ChoiceA`, `ChoiceB.cleanB`, `ChoiceB.fromA`)

And in `ModSorryA.lean` (compiled to `ModSorryA.olean`):
- Mutual inductive `CycleC ↔ CycleD` with `CycleD.taintD : (have : True := sorry; True) → CycleD`

Downstream modules `ModT.lean` (`import ModS`) and `ModSorryB.lean` (`import ModSorryA`) define public theorems:
- `theorem thm_secret_C : Nonempty CycleC := ⟨CycleC.cleanC⟩`
- `theorem thm_sorry_C  : Nonempty CycleC := ⟨CycleC.cleanC⟩`
- `theorem thm_choice_B : Nonempty ChoiceB := ⟨ChoiceB.cleanB⟩`

### 3.2 Exact Live Transcript — Lean `4.37.1` `#print axioms` vs `leanchecker --fresh` vs `uncached_axiom_audit.lean`

| Target Declaration | Actual Reachable Axiom | Lean `4.37.1` `#print axioms` (BROKEN) | `leanchecker --fresh` | `uncached_axiom_audit.lean` (FIXED) |
| :--- | :--- | :--- | :--- | :--- |
| `Sneaky.clean` (ctor) | `[secretAxiom]` | `does not depend on any axioms` | `RC=0` | `CACHE_UNDERREPORT` + `UNPERMITTED_AXIOM [secretAxiom]` (`RC=1`) |
| `SneakySorry.clean` (ctor) | `[sorryAx]` | `does not depend on any axioms` | `RC=0` | `CACHE_UNDERREPORT` + `UNPERMITTED_AXIOM [sorryAx]` (`RC=1`) |
| `thm_secret_C` (**public `theorem`**) | `[secretAxiom]` | `does not depend on any axioms` | `RC=0` | `CACHE_UNDERREPORT` + `UNPERMITTED_AXIOM [secretAxiom]` (`RC=1`) |
| `thm_sorry_C` (**public `theorem`**) | `[sorryAx]` | `does not depend on any axioms` | `RC=0` | `CACHE_UNDERREPORT` + `UNPERMITTED_AXIOM [sorryAx]` (`RC=1`) |
| `thm_choice_B` (**public `theorem`**) | `[Classical.choice]` | `does not depend on any axioms` | `RC=0` | `CACHE_UNDERREPORT missed=[Classical.choice]` (`RC=1` w/ `--fail-on-cache-bug`) |

Raw verifier output highlights:
- `ModT.lean` `#print axioms`:
  ```text
  'Sneaky.clean' does not depend on any axioms
  'SneakySorry.clean' does not depend on any axioms
  'CycleC' does not depend on any axioms
  'thm_secret_C' does not depend on any axioms
  'ChoiceB' does not depend on any axioms
  'thm_choice_B' does not depend on any axioms
  ```
- `ModSorryB.lean` `#print axioms`:
  ```text
  'CycleC' does not depend on any axioms
  'thm_sorry_C' does not depend on any axioms
  ```
- `leanchecker --fresh ModT`: exited **`LEANCHECKER_MODT_RC=0`** (accepting both `secretAxiom` and `sorryAx`).
- `uncached_axiom_audit.lean` on `ModT` (safe default `loadExts := false`):
  ```text
  MODULE ModT
  MODE uncached-safe-data-only
  ROOTS_AUDITED 3
  ALLOWED_AXIOMS [propext, Classical.choice, Quot.sound]
  EXACT_GRAPH_NODES 333 FIXED_POINT_PASSES 6
  HARDENED_GRAPH_NODES 370 FIXED_POINT_PASSES 4
  OK thm_choice_B axioms=[Classical.choice]
  UNPERMITTED_AXIOM thm_secret_C hardened=[secretAxiom] disallowed=[secretAxiom]
  UNPERMITTED_AXIOM thm_sorry_CS hardened=[sorryAx] disallowed=[sorryAx]
  SUMMARY policy_violations=2 cache_underreports=0 kernel_closure_extras=0
  RC_MODT_SAFE=1
  ```
- `uncached_axiom_audit.lean` on `ModT` and `ModSorryB` (`--fail-on-cache-bug`, `loadExts := true`):
  ```text
  CACHE_UNDERREPORT thm_choice_B lean_collect=[] uncached_exact=[Classical.choice] missed=[Classical.choice]
  CACHE_UNDERREPORT thm_secret_C lean_collect=[] uncached_exact=[secretAxiom] missed=[secretAxiom]
  UNPERMITTED_AXIOM thm_secret_C hardened=[secretAxiom] disallowed=[secretAxiom]
  ...
  CACHE_UNDERREPORT thm_sorry_C lean_collect=[] uncached_exact=[sorryAx] missed=[sorryAx]
  UNPERMITTED_AXIOM thm_sorry_C hardened=[sorryAx] disallowed=[sorryAx]
  RC_SORRY_DIFF=1
  ```

### 3.3 Verification of Our Own Shipped `Chromatic7FiniteCore.lean` (`Foundation-0/math0#665`)

Compiled `Chromatic7FiniteCore.lean` into a temporary `.olean` and audited all `89` module declarations (including all `46` public theorems) under both safe data-only mode (`loadExts := false`) and differential mode (`--fail-on-cache-bug`):
```text
MODULE Chromatic7FiniteCore
MODE uncached-safe-data-only
ROOTS_AUDITED 89
ALLOWED_AXIOMS [propext, Classical.choice, Quot.sound]
EXACT_GRAPH_NODES 2609 FIXED_POINT_PASSES 13
HARDENED_GRAPH_NODES 2709 FIXED_POINT_PASSES 13
SUMMARY policy_violations=0 cache_underreports=0 kernel_closure_extras=0
RC_C7_SAFE=0
RC_C7_DIFF=0
```
Zero hidden axioms, zero cache under-reports, and zero non-standard kernel-closure dependencies in `Foundation-0/math0#665`.

---

## 4. Standalone Tested Uncached Fixed-Point Module

- **File:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi505/phase2_chromatic7_becker/uncached_axiom_audit.lean`
- **SHA-256:** `f27af105e49742308c904cf5941b442833a3cf41228ecb2ffa041e3dc2e1c937`
- **Dependencies:** Lean `4.37.1` toolchain `import Lean` only (**zero** Mathlib, **zero** external packages). Type-checked cleanly with `lean -M 2048 -j 1 -DwarningAsError=true` (`RC=0`).
- **Design Properties:**
  1. **Safe data-only default (`loadExts := false`):** Never runs `enableInitializersExecution` on untrusted `.olean` modules (zero `@[init]` code execution).
  2. **Uncached monotonic fixed-point propagation:** Computes exact transitive axiom closure over arbitrary cyclic graphs using arbitrary-precision `Nat` bitmasks (`mask ||| (1 <<< axIdx)`) with **zero** premature `#[]` sentinel memoization.
  3. **Dual graph closure:** Solves both `collectAxiomsEdges` (exact `CollectAxioms` edge relation, uncached) and `hardenedEdges` (adds `inductInfo.all`, `ctorInfo.induct`, `recInfo.all`, `recInfo.rules`, `quotInfo.type`, and reverse-indexed recursors).
  4. **Opt-in differential detector (`--compare-lean-cache` / `--fail-on-cache-bug`):** For trusted regression audits, enables `exportedAxiomsExt` and flags any `exact_uncached \ Lean.collectAxioms ≠ ∅` as `CACHE_UNDERREPORT`.
  5. **Fail-closed exit codes:** `0` = clean, `1` = unpermitted axiom (or cache under-report with `--fail-on-cache-bug`), `2` = CLI / missing-root / load error.

---

## 5. SOP-26 Remediation Options (Option A Applied & Verified + 2 Pairwise-Distinct Alternates)

### Option A (Applied & Verified under `#9293` — Recommended Systemic Fix)
Embed a zero-dependency pure-toolchain (`import Lean`) uncached monotonic fixed-point axiom walker (`loadExts := false`, zero `@[init]` execution, hardened kernel-package edges including `inductInfo.all`, `ctorInfo.induct`, `recInfo.all`, `recInfo.rules`, and reverse-indexed recursors) directly into all 4 layers of our Lean verification pipeline:
1. **`aletheia/uncached_axioms.py` + `aletheia/claims_lock.py` (`measure_axioms`, `cyclic_hidden_axiom_fault`):**
   - Replaces `#print axioms _root_.<name>` in `measure_axioms` with `claims_lock_uncached_probe_lean(modules, names)` executed via `lake env lean --run`, keeping canonical output lines and schema compatibility while eliminating `exportedAxiomsExt` cache trust.
   - Adds `cyclic_hidden_axiom_fault` (6th compiled planted fault, opt-in via `--cyclic-axiom-fault` and tested live in `tests/test_uncached_axioms_r5.py`) proving cyclic `.olean` hidden `secretAxiom` and `sorryAx` are caught fail-closed.
2. **`aletheia/hypothesis_witness.py` (`PROBE`):**
   - Replaces both `Lean.collectAxioms` calls (companion witness + unscanned compiled claims) with an in-memory `uncachedAxioms (← getEnv) recIdx` fixed-point walker over `hardenedEdges`, removing fragile reliance on default `loadExts := false` and closing `recInfo.rules`/`inductInfo.all`.
3. **`aletheia/audit_check.py` & `aletheia/cli.py`:**
   - Adds `--lean-uncached-axioms` (and repeatable `--lean-uncached-module`) to `aletheia audit-check`, compiling standalone `.lean` files into an isolated temporary directory (zero repo writes) or auditing compiled Lake modules fail-closed.
4. **`aletheia-research` MCP `lean_verify` (`mcp_server/handlers.py`, `aletheia_mcp_server.py`, `mcp_server/uncached_axiom_audit.lean`) & `rules/lean_guard.md`:**
   - Bundles `uncached_axiom_audit.lean` into `mcp_server/` and runs it automatically inside `tool_lean_verify` (`uncached_axioms: true` default) gated through `host_resource_guard.py --pool lean` (`-M 2048 -j 1`), failing closed on any `UNPERMITTED_AXIOM`.
   - Updates `rules/lean_guard.md` to warn explicitly against Lean `4.37.1` `#print axioms` premature caching and `leanchecker --fresh` non-allowlisting.

### Option B (Alternate — Secondary Independent Rust Kernel Export Pipeline: `lean4export` + `nanoda`)
- **Mechanism:** Build and install `lean4export` and `nanoda` (Rust independent Lean 4 kernel) into `$HOME/.local/bin`, then mandate `aletheia claims-lock verify --secondary-kernel` on every PR so every proof's full kernel dependency closure is exported to NDJSON and type-checked by an independent kernel with `permitted_axioms: ["Classical.choice", "Quot.sound", "propext"]` and `unpermitted_axiom_hard_error: true`.
- **Trade-offs vs Option A:** Stronger trust base (independent kernel implementation in Rust catches kernel bugs beyond `CollectAxioms`), **but** introduces external Rust/Lean toolchain build dependencies currently absent on this host, breaks whenever Lean's export format shifts between `4.36`/`4.37`, and is significantly slower than Option A's sub-second pure-toolchain `import Lean` fixed-point pass. Best used as a *complementary* CI tier on flagship proofs rather than a sole host gate.

### Option C (Alternate — Upstream Lean `4.37.1` `CollectAxioms.lean` Tarjan-SCC Patch / Toolchain Fork)
- **Mechanism:** Patch Lean's own `src/lean/Lean/Util/CollectAxioms.lean` (`CollectAxioms.collect` and `exportEntriesFnEx`) to compute strongly connected components (Tarjan's algorithm) or monotonic fixed-point propagation before committing entries to `State.seen` / `exportedAxiomsExt` (and traverse `recInfo.rules` + `inductInfo.all`), building a custom elan toolchain (`leanprover/lean4:v4.37.1-fixed`) or waiting for an upstream Lean release.
- **Trade-offs vs Option A:** Fixes `#print axioms` globally for every user of that toolchain, **but** forces a non-standard custom Lean fork incompatible with upstream `lean-toolchain` pins across external/public repositories (`Foundation-0/math0`, `Moissanite-Labs/*`) and leaves our `aletheia` CLI vulnerable whenever run against standard upstream Lean `4.37.1` installations. Option A protects our verification stack *immediately* on unmodified upstream Lean `4.37.1`.
