# Cross-Family Adversarial Bypass & SOP-27 Peel: Aletheia Invariant `I3` (`hypothesis_witness.py`)

You are an independent cross-family formal-verification auditor (`tencent/hy4.1-flash`, zero shared model family with `claude-opus-5-6`).

## Context
`claude-opus-5-6` implemented Aletheia Invariant `I3` (`satisfiable-hypothesis` witness guard + `contradictory_hyps` planted fault) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` (`aletheia/hypothesis_witness.py`, `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_hypothesis_witness_i3.py`, `tests/test_claims_lock_r5.py`) and reported `# VERDICT: PASS_I3_VERIFIED` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_REPORT.md`.

## Strict Rules
1. **READ-ONLY on `publish/aletheia-s168-velocity-engine/`:** Do NOT modify any file inside `publish/aletheia-s168-velocity-engine/`. Put any temporary adversarial `.lean` / `.py` test probes strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/` (cleaned or retained cleanly with `0` `__pycache__` and `WEIGHTS=0`).
2. If you run `lean` / `lake`, wrap in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 180 -- ...`.

## Adversarial Audit & SOP-27 T1-T4 Peel
Read `OPUS56_ALETHEIA_I3_REPORT.md`, `aletheia/hypothesis_witness.py`, and the `claims_lock.py` diff, then systematically try to **BREAK** `I3` in BOTH `source` AND `lean` modes across at least 6 adversarial bypass vectors:
1. **Lockfile downgrade / stripping attack:** Can an attacker edit a generated `I3` (`lean` mode) lockfile to remove the `satisfiable_hypotheses` field or downgrade `lean` -> `source`, or rename a claim so `verify` silently skips `I3`?
2. **Vacuous / classical / `Nonempty` / `Prop`-hiding spoofing:**
   - What if a claim puts a contradictory premise inside a `let` binder (`let x := ...`) or inside an `abbrev`/`def` imported from another file vs same tree?
   - What if a claim takes `(h : P)` where `P` is a type parameter `(P : Prop)` or `Type` — can a witness instantiate `P := True` while the claim is actually vacuously quantified over an empty structure/typeclass `[EmptyClass α]`?
   - What if a witness uses `Classical.choice` (`Classical.propDecidable` / `propext` / `Quot.sound`) vs an extra custom `axiom`? Does `lean` mode distinguish standard Lean axioms from custom/sorry axioms cleanly?
3. **Name-collision / namespace / private-theorem spoofing:** Can an attacker define a `private theorem foo_satisfiable_witness` or put `foo_satisfiable_witness` in an outer/sibling namespace to fool `source` or `lean` mode?
4. **Telescope reordering / dependent binder shadowing:** Can dependent binder shadowing `(x : Nat) (x : Int) (h : x < 0)` fool the alpha-equivalence / order checker in either `source` or `lean` mode?
5. **Real-world usability vs soundness (`T1–T4` False-Bedrock Sieve):** Examine Opus 5.6's 5 declared Limits (`autoImplicit` in `source` mode, `→ False` refutation theorems, inner premises `A ∧ ∀ x, P x → Q x`, existing trees like `studies/velocity-engine`). Classify each as **T1/T2/T3** (fixable prototype/ergonomic gap) vs **T4** (genuine mathematical/decidability boundary of Lean type theory / Gödel-Rice undecidability of semantic premise intent).
6. **Independent R4 + Lean E2E Reproduction:** Independently verify `hypothesis_witness.py` has `0` bare `assert`s, `0` hardcoded home paths, and independently run `tests/test_hypothesis_witness_i3.py` under `-I -B` and `-I -O -B`!

## Deliverable
Write your complete adversarial audit & SOP-27 T1–T4 peel report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_ALETHEIA_I3.md`
starting with `# VERDICT: PASS_HARDENED` (if 0 real bypasses found in `lean` mode), `# VERDICT: BYPASS_FOUND_FIX_REQUIRED` (listing minimal concrete counterexample(s)!), or `# VERDICT: PARTIAL_LIMITS_CLASSIFIED`.
