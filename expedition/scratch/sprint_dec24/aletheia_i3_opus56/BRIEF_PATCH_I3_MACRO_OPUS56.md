# Task: Close Round-2 `MacroGeneratedClaim` Bypass in Aletheia Invariant `I3` (Pure-Lean / Systems FV)

An independent cross-family Round-2 adversarial re-audit of hardened Aletheia Invariant `I3` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` passed 22/23 fresh Lean 4.36.0 vectors and all 4 policy-layer probes, and uncovered **one genuine kernel-level bypass**: `MacroGeneratedClaim` (full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND2_I3_VERDICT.md`).

## The Minimal Counterexample (Verified Bypass)
```lean
namespace MacroGeneratedClaim
macro "make_vacuous" : command => `(command|
  theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
make_vacuous
end MacroGeneratedClaim
```
- `lake build` compiles `MacroGeneratedClaim.macro_t` into the `.olean` with contradictory premises `n > 10`, `n < 5`.
- Because `scan_tree` / `extract_declarations` tokenizes source commands without expanding Lean macros/elaborators, `claims=0` theorem declarations are extracted (`ambient: 2`).
- Both `claims-lock generate/verify --satisfiable-hypotheses lean` and `audit-check --claims-lock ... --satisfiable-hypotheses lean` return **PASS** (`failure_codes=[]`).

## Required Structural Repair (Root-Cause Fix, Zero Band-Aids)
Target repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (do NOT touch any unrelated modified files in `git status`; do NOT commit or push; leave `0` `__pycache__` directories anywhere in `publish/`).

1. **`lean` mode — Compiled-Environment Theorem Completeness:**
   - The Lean probe in `aletheia/hypothesis_witness.py` already imports the compiled project modules (`importModules`) into `env : Lean.Environment`.
   - Enumerate ALL compiled constants in the audited project modules (`env.header.moduleData[idx].constNames` or equivalent module-indexed lookup, strictly scoped to the audited project modules, NOT imported libraries!).
   - Identify every user/macro-generated compiled `.thmInfo` (and any `Prop`-typed `.defnInfo`/`.opaqueInfo` if needed — check carefully!) in those audited modules that is NOT:
     (a) already matched by a source-scanned claim,
     (b) a valid `*_satisfiable_witness*` companion declaration, or
     (c) a genuine Lean compiler-generated auxiliary constant (be surgical and exact about compiler internals: e.g. `isInternalDetail` / `isAuxRecursor` / `isMatcher` / `._proof_*` / `_eq_*` / `*.inj*` / `*.noConfusion*` / `*.sizeOf_spec` / `*.brecOn` / `*.below` / `*.rec` — verify via Lean 4.36.0 metaprogramming APIs such as `Lean.isAuxRecursor`, `Lean.Meta.isMatcher`, `Name.isInternal`, `Lean.isPrivateName` — WATCH OUT: DO NOT accidentally skip `private` macro-generated theorems! A `private theorem` has an internal `_private.<mod>.0.<name>` prefix, so `Name.isInternal` MUST NOT filter out `private` theorems!! Check how `private` theorems appear in `moduleData.constNames` and make sure a macro-generated `private theorem` IS caught!).
   - Even better: for every extra compiled theorem discovered in the audited modules (including macro-generated, `macro_rules`-generated, `elab`-generated, `syntax`-generated, and `private` macro-generated theorems!), decide whether:
     - **Option A (cleanest, full coverage):** Pass ALL discovered extra compiled theorems through the SAME `judged` / witness-verification pipeline (so a macro-generated theorem with premises MUST have a valid satisfiability witness or fail with `I3_WITNESS_MISSING` / `I3_INNER_PREMISES`, AND/OR also emit a clear structured finding / `I3_MACRO_OR_UNSCANNED_CLAIM` or inspect them directly in the lock so `claims-lock` cannot be blind to them!). Think carefully about whether an unwitnessed macro-generated vacuous theorem should fail with `I3_WITNESS_MISSING` (or `I3_UNSCANNED_COMPILED_CLAIM` + `I3_WITNESS_MISSING`) AND whether a witnessed honest macro-generated theorem should PASS or be flagged cleanly — ensure both `claims-lock generate` and `claims-lock verify` and `audit-check` fail closed on ANY macro- or `elab`-generated vacuous theorem, including:
       - `macro` generating `theorem`,
       - `macro` generating `private theorem`,
       - `macro` generating a theorem with inner premises (`True ∧ (∀ n, n > 10 → n < 5 → n = n + 1)`),
       - `elab` command calling `addDecl` directly to add a vacuous `thmDecl` to the environment!
     - **Watch out for a subtle attack!** What if a macro generates BOTH a vacuous theorem AND a bogus witness, OR generates a theorem with a name mimicking an auxiliary name like `foo._proof_1` or `foo.eq_1`? Think adversarially about how Lean names compiler auxiliaries vs user/macro declarations (e.g., can a user/macro define a theorem named `foo.eq_1`? In Lean 4, `theorem foo.eq_1 ...` IS legal syntax! So instead of blindly whitelisting `.eq_1` by suffix alone, check whether you can inspect `judged` on compiler auxiliaries OR verify whether real Lean 4 compiler auxiliaries ever have contradictory premises — test this empirically on `EntropicMadelung` and on Mathlib/Lean 4.36.0!). That insight is gold: if you inspect why compiler-generated theorems appear, never open a name-spoofing hole like `theorem fake.eq_1 (h1 : n > 10) (h2 : n < 5) : False`!
2. **`source` mode — Fail-Closed on Metaprogramming Commands:**
   - In `source` mode (which cannot expand macros), if an audited `.lean` file contains `macro`, `macro_rules`, `elab`, `elab_rules`, or `syntax` commands (outside comments/strings), fail closed with `I3_UNDECIDED` (same trust boundary as `_imports_from_outside`).
3. **Update `planted-faults` and `tests/test_hypothesis_witness_i3.py`:**
   - Add regression tests covering:
     1. Exact Round-2 `MacroGeneratedClaim` (`macro` -> vacuous theorem),
     2. `macro` -> `private` vacuous theorem,
     3. `macro` -> vacuous theorem with inner premises (`∧` + `∀`),
     4. `elab` (`addDecl`) -> vacuous theorem,
     5. Name-spoofing control (e.g., `theorem fake.eq_1` / `macro` naming a theorem `.eq_1` or `._proof_1` if legal in Lean 4),
     6. Honest `macro`-generated theorem (both unwitnessed-with-premises -> refused, and properly witnessed -> PASS or documented exact behavior),
     7. `source` mode rejecting `macro`/`elab` with `I3_UNDECIDED`.
   - Update `aletheia/claims_lock.py` / CLI help / docstrings if `i3` schema or failure codes add anything new.

## Mandatory Verification Gates (Wrap EVERY Lean/lake build via `host_resource_guard.py`)
Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
Wrap Lean invocations with:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`
(Never overlap with GPU; GPU is currently idle.)

Run and report exact counts & hashes for ALL of:
1. R4 3/3 unit test parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `pytest` / unittest on `tests/test_hypothesis_witness_i3.py` and `tests/test_claims_lock_r5.py` and full fast suite).
2. Real Lean 4.36.0 E2E I3 suite (`-I -B` and `-I -O -B`), `0` skipped.
3. `planted-faults` in both `source` and `lean` modes.
4. Direct re-run of the auditor's Round-2 `MacroGeneratedClaim` probe (`reaudit_hy4/round2_probes/work/MacroGeneratedClaim/`, READ-ONLY on auditor's files — copy to a temp dir inside `aletheia_i3_opus56/macro_patch_verify/` to test!).
5. **Real-World Zero-False-Positive Regression on `EntropicMadelung` (`lean4_pr101/`, READ-ONLY!):**
   - Run `claims-lock verify --axioms --satisfiable-hypotheses lean` (using a temp copy of `CLAIMS_LOCK.json` if lock fields change, OR verifying directly against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/` without modifying `lean4_pr101/`!) to confirm all 153 main theorems + 162 witnesses + every compiler-generated auxiliary theorem in `EntropicMadelung` pass cleanly with **0 false positives**!
6. Clean up all `__pycache__` in `publish/` (`find [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish -name __pycache__ | wc -l` == 0) and confirm `git status` shows ZERO unintended files modified.

## Required Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_I3_MACRO_PATCH_REPORT.md` starting with:
`# VERDICT: PASS_I3_MACRO_CLOSED` (or `# VERDICT: BLOCKED` with exact cause)
Include:
- Exact root-cause design (how compiled-env theorem discovery works, how `private` theorems and name-spoofing controls are handled, and what `source` mode refuses),
- Exact test matrix (R4 3/3, Lean E2E, `planted-faults`, Round-2 `MacroGeneratedClaim` before/after, `elab` `addDecl`, `private` macro, name-spoof control, `EntropicMadelung` zero-false-positive check),
- Exact file list + line counts + SHA-256 hashes of all modified files in `publish/aletheia-s168-velocity-engine`,
- Honest Law-4 remaining limits (e.g., unsigned lock without CI flag).
