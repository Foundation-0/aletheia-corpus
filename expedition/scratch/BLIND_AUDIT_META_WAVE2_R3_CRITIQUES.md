# Blinded Tier-P1 Pre-Spend Audit Critiques — Meta API Wave-2 Batch Synthesizer (R3)

- **Date (UTC):** `2026-12-05`
- **Assignment:** `council-metaw2-r3` (`#6661`, `SOP-11`, `H4` 0-Claude, `$0.00` spend, `0` `chabi/*` reads)
- **Panel A:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only --timeout 600`, `rc=0`, `374.1s`, `8471` B log) -> **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 6`)
- **Panel B:** `vibe` (`mistral-large-4-0`, RO `--enabled-tools read_file --thinking low --max-turns 48 --time-limit 360`, `rc=0`, `85.3s`, `5` turns, `{'file_system.read_file': 22}` effects `{'completed': 22}`, `439256` B log) -> **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 2` notes)

---

## Panel A — Verbatim Critique (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

```text
I completed a read-only pass over the snapshot: receipt vs. code (both digests match the receipt), exact-fraction budget arithmetic on the staged manifest, and a line-level trace of every R3 delta path. I could not execute the test suite or Lean (this snapshot is read-only and shards are excluded), so live-gate claims are assessed from code + test source, not from a run.

VERDICT: BLOCK_SPEND

SEVERITY COUNTS: P0: 0 | P1: 1 | P2: 6

====================================================================
3. P0 / P1 FINDINGS
====================================================================

P0: None.

--------------------------------------------------------------------
P1-1 (residual of R2 P1-1 / P1-5): kernel "non-vacuity" audit is a
denylist that default-allows trivial tautologies; the reviewer-chosen
statement is unconstrained, so Track B can be filled with `rfl`
tautologies and still be reported verified.

Location: run_meta_wave2.py:3223-3272 (`checkNonVacuousCore`), default
allow at 3271-3272; static sibling at 2579-2695 (`_is_vacuous_true_prop`).

Concrete repros (all four pass static + kernel + #print axioms + leanchecker):

  R1  theorem w2_x_main (P : Prop) : P → P := fun h => h
      - static: arrow rule (2625-2635) only rejects `False → ...` or
        `... → True`; `_normalize_prop_expr` peels the arrow to `P`
        (2535-2546) -> not flagged.
      - kernel: forallTelescopeReducing (3231) absorbs BOTH `P` and the
        arrow binder, leaving body = the local `P`; not True/Unit, not
        And/Or/Iff/Exists -> `return true` (3272) -> "non-vacuous".
      - Note the inconsistency: `P ↔ P` IS rejected by the lhsW==rhsW
        check (3261-3264). `P → P` is the same reflexivity principle.

  R2  theorem w2_x_main : 1 = 1 := rfl
      - whnf `Eq 1 1`; isDefEq with True false (3240); no Eq branch ->
        default true. Same for `x = x`, `0 = 0`, `True = True`.

  R3  theorem w2_x_main : Nonempty Nat := ⟨0⟩
      - `Nonempty`/`PLift`/`Subtype`-of-True style Props are unhandled ->
        default true. (`∃ _ : Nat, True` is caught at 3266-3270, but the
        equivalent `Nonempty Nat` is not.)

  R4  theorem w2_x_main : ∀ i : Fin 0, False := fun i => i.elim0
      - `isVacuousFalseExpr` (3206-3220) only knows False/Empty/PEmpty;
        static binder regex (2615) also only matches False|Empty|PEmpty,
        so `Fin 0` (and `Subtype (fun _ => False)`) empty domains pass.

Why this is blocking (not cosmetic): the model authors the statement
itself — run_meta_wave2.py:1885-1888 only *asks* for "a non-trivial
mathematical statement (distinct from trivial `a + 0 = a`)"; there is no
machine check that the statement matches any requested problem. The only
programmatic non-triviality control is this predicate. A single-token
edit from the blocked `P ↔ P` to `P → P` (or to `1 = 1`) defeats it, and
the record is then marked `verified_lean_kernel` (4430-4434, 5272),
counted in `verified_all`/`overall_pass` (5303-5309, 5351-5352), and the
CLI exits 0 (5702). Track B worst case is $13.390862 of the $26.97, so
roughly half the spend can be spent on tautologies while the run reports
success. No cap breach; this is a data-integrity/"victory" failure, same
defect class R2 graded as P1 (P1-5).

Required fix (all of):
  1. Add an `Eq` branch to `checkNonVacuousCore`: if
     `b.isAppOfArity ``Eq 3` (or after whnf) and
     `isDefEq lhs rhs` -> return false; also reject `b` when the
     telescope's body is identical to the type of the last introduced
     binder (`A → A` / `∀ x : A, A`).
  2. Add a static rule in `_is_vacuous_true_prop` for `a = a` and
     `A → A` (top-level equality of normalized sides), mirroring the
     iff rule at 2646-2648.
  3. Treat empty domains generally: if a binder type is `Fin 0` or
     defeq `Subtype (fun _ => False)` / `False` / `Empty`, reject; and
     whnf-recognize `Nonempty`, `PLift True`, `Decidable True`.
  4. Keep the enumerated P2-8 forms (they are implemented), and add the
     above to t16 as negative controls.

====================================================================
4. P2 FINDINGS / RESIDUAL NOTES
====================================================================

P2-A  list_batches treats a MISSING `has_more` as final page.
      run_meta_wave2.py:1182 `raw_has_more = obj.get("has_more", False)`.
      A response without the field silently truncates reconciliation to
      page 1 even when a `last_id` is present. The claimed fix (bool type
      check + missing/empty/repeating cursor when has_more=True) is
      implemented (1183-1199), but the absent-field case is fail-open and
      is the one that can hide a committed batch from a state-less resume.
      Fix: require `"has_more" in obj and isinstance(..., bool)`.

P2-B  Remote spend from foreign/untagged waves is charged to the $28 total
      but not attributed per track.
      run_meta_wave2.py:4761-4762 (untagged uses possibly-empty r_track)
      and 4773-4775 (explicit foreign wave: `remote_other_total +=` with
      no by-track entry). The hard $28 cap still holds (4961-4977 checks
      the total), but the $14 sub-cap bookkeeping can understate one
      track by the unattributed amount. Low probability (requires an
      active foreign batch on the same account) and bounded by $28.

P2-C  Duplicate remote batch cost is recomputed from the live listing and
      not persisted, only its id.
      run_meta_wave2.py:4722-4736 persists `duplicate_remote_batch_ids`;
      4782-4784 saves state; the charge itself exists only in the
      per-run `remote_other_total`. If a previously detected duplicate
      later disappears from GET /v1/batches, a subsequent run plans the
      full $26.97 again without that historical charge and can overshoot
      the cumulative cap by the duplicate's cost. Persist the charged
      cost (e.g. `duplicate_remote_cost_usd_q`) and include it in
      `compute_committed_worst_case_breakdown`.

P2-D  `overall_pass` does not mean "all proofs verified".
      run_meta_wave2.py:5255-5274: a shard with >=1 accepted record is
      written as verified even when `failed_lean_count > 0`; 5303-5309
      only inspects shard status; 5350-5352 sets `verified_all` from that.
      Same in --verify-output-jsonl: 5660 `overall_ok = len(accepted)>0`.
      A 10-proof shard with 9 rejected proofs yields overall_pass=True and
      RC=0 (only `leanchecker_batch_audit.reason_code ==
      "OK_PARTIAL_ISOLATED"` and `rejected_counts` record the loss).
      Poison-pill isolation is desirable, but the global boolean should
      also require verified==candidate for Lean shards, or a distinct
      `overall_pass_partial` must gate RC.

P2-E  Over-strict meta audit and name-parse false rejections (wasted
      spend, fail-closed only).
      a) 3301-3307 audits EVERY non-compiler-generated theorem in the
         module, not just the record's targets. A valid proof that
         declares a scaffolding `theorem aux : True := trivial` (or
         `P → P`) is rejected wholesale with ERR_LEAN_VACUOUS_TRUE_META.
      b) `_root_.`-qualified declarations: 2826-2829 builds the expected
         name from the literal token, so `namespace A; theorem
         _root_.foo ...` yields expected `A._root_.foo` while Lean's
         constant is `foo`; Step 1 then raises
         ERR_LEAN_EXPECTED_THEOREM_MISSING (3288-3293) and/or the
         `#print axioms Wave2Cand_x.A._root_.foo` line fails to compile
         (3738-3740). Guillemet names are similarly refused at
         2698-2710. Both reject valid Lean.

P2-F  P2-9 coverage is partial (tests are genuine, but four claimed paths
      have no assertion).
      grep over test_meta_wave2.py returns 0 hits for
      ERR_FOREIGN_WAVE_ACTIVE_UNPRICED (code at 4777-4780),
      ERR_LEAN_EXPECTED_THEOREM_MISSING (3293/3383-3384), and for
      `reconcile_summary` / `duplicate_remote_batch_ids` /
      `foreign_wave_skipped_ids` (4627-4631, 5367). t12 step 5 proves the
      duplicate is charged only indirectly, by forcing a cap error
      (1171-1183); there is no resume test showing the duplicate id
      persists and no test for the completed-foreign skip log.
      (Everything else I trace — t06 488-495, t12 1099-1229, t13
      1253-1515, t14, t15, t16, t17 — exercises the real code, with the
      one acceptable mock being t15's monke

session_id: local-6a80f74666d10d5cda83bf7e2695e4466d7c782e90e4333aa9359d86047762c0
```

---

## Panel B — Verbatim Critique (`vibe` / `mistral-large-4-0`)

```text
All required slices read. Here is the audit verdict.

---

## 1. VERDICT

**CLEAR_FOR_LIVE_SPEND**

## 2. SEVERITY COUNTS

**P0: 0 | P1: 0 | P2: 2** (both residual notes, non-blocking)

## 3. P0 / P1 FINDINGS

**None.** Key traces:

- **P1-1 (internal-name bypass / non-vacuity):** `_has_reserved_internal_lean_name` (run_meta_wave2.py:2755-2766) checks dotted segments after stripping guillemets plus raw substrs; `audit_lean4_pure_init_static` (2952-2985) applies it to every theorem/lemma, every named decl head (`def`/`abbrev`/`inductive`/etc.), and every `namespace`, plus a whole-source token regex and guillemet scan — so `«_proof_bar»`, same-line `def ... theorem _proof_1`, `mutual`/`section` bodies are all caught. Kernel side: `#audit_module_nonvacuous` requires `>=1` expected source-parsed names, resolves them via `matchesExpectedName` (handles `_private.<Mod>.<n>.<Name>` mangling, nested namespaces via dotted qname built from the scope stack), and runs `withTransparency .default` `checkNonVacuousCore` on every declared thm and every remaining non-compiler-aux `thmInfo` — no string-skip bypass remains. `checkNonVacuousCore` handles `Not`/`And`/`Or`/`Iff`/`Exists`/`forallTelescopeReducing` with `whnf`+`isDefEq`, so `True ↔ True`, `P ↔ P` (via `lhsW == rhsW`), `¬False`, `False → P`, `∃ _, True`, `True ∨ P`, beta-redex `(fun _ : Unit => True) ()`, and def/abbrev aliases to `True` are all rejected; positive controls `¬(0=1)`, `∃ n, n+1=2` pass. Tests t16 exercise these against live Lean 4.36.0, including a direct `AuditMeta` probe bypassing the static gate.
- **P1-2 (duplicate `record_id` / positional indexing):** `verify_lean4_batch_victory` keys `passed_indices`/`failed_by_index`/`axioms_by_index`/`theorems_by_index` strictly by row index across all 3 stages + private fallback (4078-4515); `victory_audit` is mapped by candidate index in `verify_and_deduplicate_jsonl` (4440-4460). `ERR_DUPLICATE_RECORD_ID` is fail-closed within-shard, across shards in one call (the shared `seen_rids_by_track` set is mutated in place by each `verify_and_deduplicate_jsonl` call), and across resume runs via `_load_existing_verified_dedup_state` sibling files. t16 tests both `[good, broken]` and `[broken, good]` orders plus a direct batch call.

## 4. P2 FINDINGS / RESIDUAL NOTES

1. **run_meta_wave2.py:3220-3228 (`checkNonVacuousCore`) and 2600-2640 (`_is_vacuous_true_prop`):** `∀ x : Fin 0, P` and `∀ _ : (A → False), P` slip past both static and kernel audits — the binder check only matches literal `False`/`Empty`/`PEmpty` (static regex) or `whnf`/`isDefEq` to `False` (kernel); `Fin 0` is a structure, not defeq to `Empty`. These props are provable but vacuous. Residual only: out of the R2 P1-1 closure scope (internal-name + True-vacuity), requires deliberate adversarial theorem crafting, and leanchecker still kernel-checks the proof.
2. **run_meta_wave2.py:3200-3260:** `theorem foo : 0 = 0 := rfl` (reflexivity props like `Eq.refl`) passes both audits — `Eq 0 0` is neither `True` nor defeq-to-`True`. Same residual classification: trivially provable but not a logical-vacuity bypass of the audited class; the receipt never claimed to reject it and explicitly preserves `¬ (0 = 1)`.

## 5. R2->R3 CLOSURE MATRIX

| ID | Disposition | Line evidence |
|---|---|---|
| P1-1 | **CLOSED** | run_meta_wave2.py:2755-2766, 2840-2985, 3150-3260 (`_AUDIT_META_PREAMBLE`), 3330-3420; t16 static + live `AuditMeta` probes |
| P1-2 | **CLOSED** | run_meta_wave2.py:3581-4078 (index-keyed stages), 4300-4470 (`ERR_DUPLICATE_RECORD_ID`, cross-shard sets), 4700-4760 (sibling dedup); t16 orders 1/2 + row-index, t17 Track A |
| P2-1 | **CLOSED** | list_batches bool `has_more` + cursor guards, run_meta_wave2.py:1095-1125; t12 steps 4 |
| P2-2 | **CLOSED** | `_reconcile_remote_batches` dup-charge path, run_meta_wave2.py:4680-4700; t12 step 5 |
| P2-3 | **CLOSED** | `ERR_REMOTE_SHA_MISSING` / `ERR_REMOTE_BATCH_COST_UNACCOUNTABLE` / `ERR_REMOTE_UNACCOUNTABLE_BATCH` / `ERR_FOREIGN_WAVE_ACTIVE_UNPRICED`, run_meta_wave2.py:4650-4760; t12 step 6, t17 |
| P2-4 | **CLOSED** | `compute_spec_overrun_breakdown` (4575-4600) wired into both `execute_live_batches` (4905-4930) and `run_dry_run` (5440-5460), no double-count (spec keys excluded from `other_committed`); t13 2C |
| P2-5 | **CLOSED** | `acquire_output_dir_lock` in `run_dry_run` (5425) and `--verify-output-jsonl` (5660), `_remove_regular_file_nofollow` on failure paths (540-560, 4740-4790); t14, t15 stale-file |
| P2-6 | **CLOSED** | Phase-3 `_maybe_download_error_file` outside poll gate (5230-5245), `overall_pass = verified_all`, `main` RC=0 only on `overall_pass is True` (5700-5715); t06, t13 2B, t15 CLI RC=1 |
| P2-7 | **CLOSED** | `_LEAN436_LEAN_VER_RE` / `_LEAN436_LAKE_VER_RE` boundary regexes + `_is_pinned_leanchecker436_binary` sibling binding (2990-3060); t16 pin tests |
| P2-8 | **CLOSED** | all 10 Track A string fields screened (4100-4150); vacuous extensions in both static (2600-2700) and kernel paths; t16/t17 |
| P2-9 | **CLOSED** | t06, t12-t17 exercise real code paths with mock transports + live Lean; no self-defeating mocks found (t15's `execute_live_batches` monkeypatch is scoped to a single RC check and restored in `finally`) |

Budget arithmetic in the manifest matches the receipt exactly ($26.969704 = 3371213/125000 ≤ $28.00; Track A $13.578842, Track B $13.390862, both ≤ $14.00), and all fail-closed budget gates execute before any HTTP call.
```
