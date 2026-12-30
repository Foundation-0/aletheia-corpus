# Pure Formal-Verification Strike: Aletheia Invariant `I3` (`satisfiable-hypothesis` witness + `contradictory_hyps` planted fault)

You are implementing and verifying **Aletheia Invariant `I3`** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` (`100%` pure formal verification / Lean 4 theorem-statement auditing — zero ML/RL/LLM).

## Context & Hygiene Rules
1. **Inspect existing uncommitted edits FIRST:** The repo `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` currently has uncommitted edits on branch `feat/claims-lock-and-planted-faults` (`aletheia/claim_witness.py`, `aletheia/claims_lock.py`, `aletheia/audit_check.py`, `tests/test_claims_lock_r5.py`, `tests/test_v21_claim_witness.py`, etc.). Inspect `git status` and `git diff` first and **preserve ALL existing work** (never `git reset --hard`, never `git checkout --`, never discard uncommitted files!).
2. **Do NOT `git push` or open a PR** in this run — leave the verified changes cleanly on disk (or summarize exact diff/test receipts for review first).
3. **Zero bare `assert`s in production code (`aletheia/*.py`)** so `-I -O -B` parity holds 100%; verify full **R4 3/3 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONPATH=.` inside `publish/aletheia-s168-velocity-engine`).
4. **Host hygiene:** `PYTHONDONTWRITEBYTECODE=1`, `0` `[REDACTED_SECRET:unix_home_path]` hardcoded paths in code/tests, `WEIGHTS=0`, `0` secrets. If invoking `lake build` or `lean`, wrap in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- ...`.

## Exact Technical Task (`Invariant I3` — Satisfiable-Hypothesis Witness + `contradictory_hyps` Planted Fault)
1. Audit how `aletheia/claims_lock.py`, `aletheia/claim_witness.py`, and `tests/test_claims_lock_r5.py` / `tests/test_v21_claim_witness.py` currently implement claim locking, vacuity detection, and planted-fault verification.
2. Design and implement **Invariant `I3` (Satisfiable-Hypothesis Witness Guard)**:
   - **Core Failure Mode Prevented (Ex-Falso Vacuity):** A Lean 4 theorem `theorem foo (x : Nat) (h1 : x < 0) : <arbitrary false conclusion>` or `(h1 : p) (h2 : ¬ p)` compiles cleanly with zero `sorry`, zero extra axioms, and passes purely syntactic statement checks, yet is **vacuously true** because its hypotheses are jointly unsatisfiable!
   - **Exact Operator (`I3`):**
     - Support locking/requiring an explicit **hypothesis-satisfiability witness** (e.g., a companion Lean witness theorem / `example` / `satisfiable_witness` proving `∃ <binders>, <conjunction of hypotheses>` — verified by Lean/claims-lock with zero `sorry` and zero extra axioms, AND structurally bound to the exact hypothesis telescope of the locked claim so the witness cannot witness a weaker/different premise!).
     - Catch BOTH:
       (a) **Missing satisfiability witness** when `I3` is enabled for a quantified/conditional claim (fail-closed!),
       (b) **Mismatched / weakened hypothesis witness** (witness drops or alters one of the claim's hypotheses -> fail-closed!), and
       (c) **Planted Fault `contradictory_hyps`**: Add a concrete `contradictory_hyps` planted fault to the planted-fault test harness (e.g., a theorem with mutually contradictory hypotheses like `(h1 : n > 10) (h2 : n < 5)` or `(h1 : P) (h2 : ¬ P)` proving an absurd conclusion via `omega`/`absurd` with zero `sorry`!) and verify that:
           - Without `I3`, syntactic / sorry-free Lean checking misses it, AND
           - With `I3` active, the verifier **deterministically rejects `contradictory_hyps`** (`fail-closed`, clear structured diagnostic naming `I3` / `contradictory_hyps`!), while **accepting** a genuine satisfiable theorem paired with its constructive hypothesis-satisfiability witness!
     - Test edge cases rigorously: typeclass/implicit binders `[DecidableEq α]`, `Prop`-only hypotheses vs data+Prop binders, multiple hypotheses, nested `∀`/`→`, `where`/`structure` premises, comments/strings containing keywords, and `-I -O -B` optimization parity!
3. Run the relevant pytest/unittest test suites (including existing tests so zero regressions!) under **R4 3/3** (`-I -B`, `-I -O -B`, `-I -B -W error`). Also run a real `lean` / `lake env lean` check if a Lean 4 toolchain is present locally (check `which lean lake`) so the planted fault `contradictory_hyps` and satisfiable witness are verified end-to-end against real Lean 4, not just mocked strings!
4. Write a concise, rigorous verification report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_REPORT.md`
   including:
   - Exact files modified/added + SHA-256 hashes
   - Exact design of `I3` (how witness telescope binding prevents weakened-premise spoofing)
   - Exact planted-fault matrix (`contradictory_hyps`, `weakened_witness`, `missing_witness`, `valid_witness`) + real Lean 4 check output
   - Exact R4 3/3 test suite pass counts (0 regressions!)
   - Exact verdict (`# VERDICT: PASS_I3_VERIFIED` or `# VERDICT: BLOCKED` with root cause).
