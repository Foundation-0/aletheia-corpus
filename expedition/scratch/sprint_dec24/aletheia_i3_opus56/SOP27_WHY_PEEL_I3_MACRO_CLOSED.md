# SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve — Aletheia `I3` Macro-Closed (Round-3)

`# VERDICT: I3_MACRO_CLASS_CLOSED_WITHIN_AUDITED_MODULES | RESIDUAL_STEP_LIMIT_CERTIFIED_T4_BOUNDED | UNSIGNED_LOCK_LIMIT_T2_T3_POLICY`

Independent cross-family auditor, Round-3 re-audit. Read-only on `publish/aletheia-s168-velocity-engine` and `lean4_pr101/`; `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`; every `lake`/`lean`/`leanchecker` invocation wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`. All receipts under `scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4_r3/logs/`.

Tier key (as fixed in the Round-2 re-audit): **T1** localized prototype bug; **T2** ergonomic/API/policy-integration gap; **T3** fixable engineering coverage gap; **T4** true semantic/mathematical boundary (Gödel–Rice intent). SOP-25 supplies the why-peel discipline (strip domain labels, ask "why?" until the reason stops changing); SOP-27 makes the peel recursive and forces each terminal reason through the T1–T4 sieve so that no engineering gap is falsely elevated to "bedrock" and no true bedrock is falsely promised away.

Inputs peeled: `OPUS56_I3_MACRO_PATCH_REPORT.md` §1 (root cause/design), §2 (continuation changes), §5 (remaining limits), plus this round's executed receipts (Round-2 23/23 re-run, 5 fresh Round-3 probes, `limit_repro` reproduction of the §5 step limit).

---

## Peel 1 — Why did `MacroGeneratedClaim` happen, and does compiled-module enumeration close the class?

Recursive why-chain (each answer is the next question's premise):

1. **Why did the vacuous macro theorem pass Round-2?** Because no one asked Lean about it: `generate`/`verify` took the claim list from the *source text*, and a macro-made theorem does not appear in the text — only the macro invocation does. (Round-2 receipt: `scan_tree` saw `claims=0`.)
2. **Why did the source text not contain it?** Because macro expansion happens at elaboration/compile time; the `.lean` file records the *invocation*, the `.olean` records the *result*. Source tokenization and the compiled kernel environment are different representations of the same module.
3. **Why not enumerate the compiled environment instead?** That is exactly the patch: `lean` mode now walks every constant of the audited modules (`env.header.moduleData`; imported libraries are not walked). Each constant that is a proposition and was not already asked about is a claim, *whatever produced it* — `macro`, `macro_rules`, `elab`, `run_cmd`, `addDecl`, `@[ext]`, `instance`, `where`, `let rec`.
4. **Why is walking the compiled environment sufficient for claim-shaped constants?** Because every walked constant goes through the same `judge` pipeline as a written theorem: it needs a satisfiability witness (`I3_WITNESS_MISSING` / `I3_WITNESS_MISMATCH` / `I3_INNER_PREMISES`), may rest only on the three standard axioms (`SORRY`, `NONSTANDARD_AXIOM`), and if accepted is pinned in the lock as `compiled_claims` with a hash of its elaborated statement — a later difference is `I3_UNSCANNED_CLAIM`. The probe must end with a `done` line or the run fails `I3_PROBE_FAILED`, so a truncated enumeration cannot pass.
5. **Why can't a constant hide by name or visibility?** No constant is skipped because of its name alone; `private` prefixes and macro scopes are stripped only for display/companion-finding. Skips are content-based only (computation-true equation lemmas, premises already judged in the host theorem, case/induction principles, constructor rebuilds, step names with a non-step built on them) — and each skip rule is exercised by refused spoof cases (`.eq_1`, `.eq_9`, `._proof_1`, `.induct`, `.brecOn`, `._flat_ctor`).

**Empirical closure evidence (this round, executed):**

| Check | Receipt | Result |
|---|---|---|
| Round-2 #23 `MacroGeneratedClaim` re-run, Python API | `round2_summary.txt`, `round2_batch{1,2}.json` | flipped PASS → **REFUSED** `I3_WITNESS_MISSING` (23/23 as expected) |
| Same, CLI `claims-lock generate/verify` + `audit-check`, `lean` mode | `cli_r2_23_generate lean.log`, `cli_r2_23_verify lean.log`, `cli_r2_23_audit_check lean.log` | all **FAIL** `I3_WITNESS_MISSING` |
| Same, CLI `source` mode | `cli_r2_23_generate source.log` | **FAIL** `I3_UNDECIDED` (fails closed) |
| `R3_PrivateMacroVacuous` (macro → `private theorem`, contradictory premises) | `r3_probes.log` | REFUSED `I3_WITNESS_MISSING` |
| `R3_ElabAddDeclVacuous` (`elab` → `addDecl` direct, vacuous) | `r3_probes.log` | REFUSED `I3_WITNESS_MISSING` |
| `R3_SpoofEq1` (theorem named `fake.eq_1`, contradictory premises) | `r3_probes.log` | REFUSED `I3_WITNESS_MISSING` |
| `R3_HonestWitnessedMacro` (honest macro theorem + valid witness) | `r3_probes.log` | **PASS**, pinned in `compiled_claims` with statement hash |
| Patch-report regression matrix | `OPUS56_I3_MACRO_PATCH_REPORT.md` §3 | 36 hidden-claim cases: 30 refused, 6 honest accepted |

**Certification (Peel 1):** within the audited modules, the macro/elab/addDecl generated-claim class is **closed** — every proposition constant is either judged as a claim or skipped by a content rule that its own spoof cases exercise, and refusal fails closed. Terminal reasons that remain, sieved:

- *Imported libraries are not walked* → **T4** (kernel trust boundary: real Mathlib/core definitions must be trusted at the module boundary; walking them is a coverage choice, not a soundness gap, and false positives there fail closed — measured 27 refused vs 4474 recognised on 73 Mathlib modules).
- *Proof-step-shaped constants* (`._proof_N`) → **T4**, peeled separately below.
- *"Another unhandled construct may exist"* → **T3** (mechanical, testable, extensible; coverage claims stay falsifiable, not bedrock).

---

## Peel 2 — The measured §5 residual: planted `a._proof_1` via `elab`/`addDecl`, referenced by `theorem a`

**Reproduced this round** (`limit_repro/`, receipts `limit_repro_build.log`, `limit_repro_verify.log`, `limit_repro_audit.log`): an `elab` that `addDecl`s a vacuous `a._proof_1` (`∀ n, n > 10 → n < 5 → n = n + 1`) followed by `theorem a : 1 = 1 := (fun _ => rfl) @a._proof_1` **passes** `verify` (5/5 claims, status PASS) — while the same file's honest `theorem b`, whose `omega` dead branch closes a `have` with contradictory premises, compiles to a constant of the same shape. In the compiled kernel environment the two are indistinguishable.

Recursive why-chain:

1. **Why does the planted step pass?** Because a proof *step* is not enumerated as a claim: its statement is no more a claim than that of a `have`, and the skip rule "step name + a non-step constant built on it" (`t._proof_1`) exempts it.
2. **Why not just judge every step constant as a claim?** Because Lean itself mints steps with contradictory premises in *honest* proofs — dead branches closed by `omega` are the measured example in the same reproduction file. Judging all steps as claims would refuse honest proofs (false positives; fails closed but noisy — the Mathlib measurement shows exactly this population: mostly `_simp_N`/`_proof_N` leftovers).
3. **Why not flag the *producer* (`elab`/`addDecl`/`run_cmd`) instead?** Two honest answers. (a) `source` mode already refuses all of them (`I3_UNDECIDED`) — the exposure is only in `lean` mode. (b) In `lean` mode the compiled environment does not retain producer identity in a way that separates this case: a `macro` can emit byte-identical step shapes, so producer-flagging does not close the class, only moves it, at the cost of false positives on legitimate projects that use custom elaborators.
4. **Why not use source-span provenance?** Lean records a source position for whatever a command wrote, including inside macros — but the planted `addDecl` and the honest `omega` step both carry positions inside the same audited file. Position says *where*, not *whether the premise set is intended*; it cannot separate the two.
5. **Why is the residue not a soundness hole?** The planted vacuous step is *logically true* (contradictory premises hold vacuously, ex falso); the kernel checked the proof term of `theorem a` itself, and `leanchecker --fresh` re-verifies it independently. What I3 guards — "premises can hold together before a statement is cited as a result" — is a *citation* property, and a step that nothing cites is refused (this round: `R3_UnusedStepSorry` → REFUSED with `SORRY` + `I3_WITNESS_MISSING`; patch-report cases `StepSorry`, `InductionSorry`). `SORRY`/`NONSTANDARD_AXIOM` are checked on every constant, steps included.

**T1–T4 sieve on this limit:**

| Test | Verdict | Grounds |
|---|---|---|
| T1 localized prototype bug | **No** | The check behaves exactly as designed; no localized defect to patch. |
| T2 ergonomic/policy gap | **Partially** | The bounding rule "never cite a `._proof_N` constant as a result" is usage policy, not mechanism; the unsigned-lock CI flag (below) is the same tier. |
| T3 fixable engineering gap | **Examined and rejected as a *closure*** | Producer-flagging (`elab`/`addDecl`) and source-span provenance were both considered (why-chain steps 3–4); neither separates planted from honest steps in the compiled representation, and both cost false positives on honest code. They remain available as optional fail-closed hardening, not as a fix. |
| T4 true bedrock | **Yes — certified** | In the compiled kernel representation, a planted step and a legitimate dead-branch `omega` step are the *same kind of object*; whether a step's statement is "a result" is authorial intent, Rice-undecidable. This is a genuine kernel-representation boundary, not an engineering gap. |

**Certification (Peel 2):** the `a._proof_1` residual is a **true T4 bedrock, bounded**: (i) unused steps are refused; (ii) `SORRY`/`NONSTANDARD_AXIOM` are enforced on every constant including steps; (iii) `leanchecker --fresh` independently re-verifies the kernel; (iv) the standing usage rule forbids citing `._proof_N` as a result; (v) kernel soundness is not affected (the vacuous step is ex-falso true). No clean further technical check exists that separates planted from honest proof steps in the compiled environment; the honest T1–T4 answer is T4 with policy bounds, not a promised fix.

---

## Peel 3 — The unsigned-lock / CI-flag limit

Why-chain: a lock is self-hashed (`root_sha256` over the tree, lock hash over its own bytes); whoever can write the lock can strip its I3 field and rehash — **why does that pass?** because `verify` without the flag enforces only what the lock records; **why not key the lock?** because keying/attestation lives outside the tree, in CI policy. Sieve: **T2 + T3** (policy-integration and engineering gap, fixable by CI passing `--satisfiable-hypotheses lean` from a workflow the tree's author cannot edit) — explicitly **not T4**; calling an unkeyed-by-construction engineering boundary "bedrock" would falsely elevate it (same certification as the Round-2 re-audit, unchanged this round; `I3_LOCK_MODE_MISSING` fires when the flag is passed against a mode-less lock).

---

## T1–T4 summary table (Round-3, macro-closed I3)

| Item | Tier | Status |
|---|---|---|
| `MacroGeneratedClaim` source-text blind spot | T3 | **CLOSED** — compiled-module enumeration; refused at Python API and CLI (`generate`/`verify`/`audit-check`), `lean` and `source` modes |
| Macro/`elab`/`addDecl`/`private`/name-spoof generated claims | T3 | **CLOSED** within audited modules — 5/5 Round-3 probes + 23/23 Round-2 re-run + 36-case regression matrix |
| Honest witnessed macro theorems | — | PASS and pinned in `compiled_claims` (no false positives on the honest path) |
| Probe truncation | T3 | CLOSED — `done` line or `I3_PROBE_FAILED` (fails closed) |
| Imported libraries not walked | T4 | Certified trust boundary; false positives fail closed |
| Planted proof steps (`a._proof_1` referenced by a theorem) | **T4 (bounded)** | Certified this round with reproduction; bounds: unused steps refused, axiom checks on all constants, `leanchecker --fresh`, citation rule |
| Unsigned lock without CI flag | T2 + T3 | Policy gap; CI must pass `--satisfiable-hypotheses lean` from an author-uneditable workflow |
| "Satisfiability ≠ intended premises"; library predicates at their word | T4 | Unchanged from Round-2 certification |

**Bottom line.** The macro-generated-claim class that bypassed Round-2 is closed by compiled-module enumeration, verified this round at every layer (Python API, CLI `generate`/`verify`/`audit-check`, both modes). The two remaining limits are honestly tiered: the planted-proof-step limit is a true **T4 kernel-representation bedrock** (indistinguishable from legitimate dead-branch steps; bounded by refusal of unused steps, per-constant axiom checks, independent `leanchecker` replay, and the no-citation rule), and the unsigned-lock limit is a **T2/T3 policy gap** whose fix is procedural (CI flag), not technical. No engineering gap is presented as bedrock, and no bedrock is presented as fixable.

Receipts: `reaudit_hy4_r3/logs/` — `round2_summary.txt`, `round2_batch{1,2}.json`, `cli_r2_23_*`, `r3_probes.log`, `limit_repro_{build,verify,audit,leanchecker}.log`, `planted_faults_{source,lean}.json`, `r4-I_-B.log`, `r4-I_-O_-B.log`, `r4-I_-B_-W_error.log`, `i3_sha256_BEFORE.txt` / `i3_sha256_AFTER.txt`.
