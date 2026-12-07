# `WC_SPEC_PORTAL_HARDEN_RECEIPT` — `P382`/`P385`/`P390` Pre-Big-Run-2 Hardening & Round-03 31B Preregistration (`Foundation-0/wc-spec`)

- **Worker:** `spec-portal-harden` (`profiles/engineer.md`)
- **UTC Timestamp:** `2026-12-03T10:59Z`
- **Execution Regime:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` model weight loads, `0` GPU launches)
- **Target Repo:** `Foundation-0/wc-spec` (`isPrivate == true` verified pre-push, branch `main`)
- **Commit SHA:** `da10ac90b46d583d3fd9c813f1fd157d0c470613` (fast-forward from `c783929a9e89`, `7` files changed, `+1,910 / -15` lines)
- **Issue `#1` Link-Only Comment:** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7376052893` (`6` lines, SHA-pinned clickable links)

---

## 1. Hardening Deliverables Shipped (`7` Files)

| Unlock / Deliverable | Path | Key Verified Properties |
|---|---|---|
| **`P385` Zero-Escape `moduleData` Audit** | `src/wc_spec/anti_goodhart_gate.py` | Strengthened `AntiGoodhartGate` with char-by-char nested-comment (`/- ... -/`), regular/raw (`r#"..."#`), interpolated (`s!"{...}"` `interp_stack`), char-literal (`'\''`), guillemet (`«...»`), NFKC & hidden-Unicode (`Cf`/`Mn`/`Mc`/`Me`) Pure-`Init` Lean lexer (`lex_lean_pure_init_source`), complete public+private `ModuleDataSnapshot` (`hasData && importAll`, `constNames == constants.map name`) & exact-line `#print axioms` audit blocking `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `axiom`, `sorryAx`, and `Classical.choice` (`HALT_ZERO_ESCAPE` escalation). Domain-valid R5 suite (`run_r5_zero_escape_audit_suite`): **`18/18` escapes caught (`0%` FN)**, **`0/3` healthy FP**, plus live Lean `4.36.0` `#print axioms` verification (`clean` PASS, `Classical.choice` + `sorryAx` REJECT). Preserves v3 `6/6` proxy/KL Goodhart R5 suite bit-identically. |
| **`P382` `graph_init_guard` & Structured `K=2` Repair** | `src/wc_spec/lean_prompts.py` | Added fail-closed `check_graph_init_guard` (`UNREACHABLE_COST = 1e9`, empty-preamble detection for local `QRat`/`BTree`/`Vec2`/`Mat2` types, forbidden `import Mathlib`/`Lean`, unclosed `namespace`/`section`, preamble escapes, AND-OR subgoal signature drift) + `parse_lean_diagnostic` + `build_structured_k2_repair_plan` / `build_structured_k2_repair_messages` extracting live Lean `4.36.0` `unsolved_goals` (`case` + `⊢`), `unknown_identifier` (`Unknown constant` + Mathlib tactic detection), and `type_mismatch` (`ih` generalization + `has type`/`expected`), injecting targeted Pure-`Init` replacements, `ANTI_MATHLIB_HALLUCINATION_GUARD`, and `T2–T4` AND-OR `have`-subgoal decomposition hints. Preserves `rstation_p40` v3 prompts bit-identically. |
| **`P390` Non-Destructive Anti-Doom Guard** | `src/wc_spec/riccati_halt.py` | Added `AntiDoomTacticGuard` + `RiccatiHaltController.evaluate_repl_turns_guarded` catching true degenerate repetition loops (`>= 8x` intra-line token/span spam, `>= 6x` consecutive no-op lines, `>= 8x` numbered `have` clone spam, `>= 16` char spam, multi-line tactic cycles, and `K=2` verbatim turn stagnation -> `TRUNCATE_AND_ZERO_REWARD` / `ANTIDOOM_LOOP_HALT`) without penalizing legitimate repeated Pure-`Init` tactics (`intro`, `cases`, `induction`, `omega`, `rfl`, `constructor`, `simp`, `exact`) across multi-branch `T2–T4` proofs; formal Lean `R = 1.0` always takes precedence. R5 regression suite (`run_r5_antidoom_regression_suite`): **`0/5` (`0%`) false triggers** on valid multi-branch `T2–T4` proofs, **`7/7` (`100%`) catch** on degenerate loops. |
| **Round-03 31B Stage-3 Preregistration** | `experiments/round_03_gemma31b_stage3/PREREGISTRATION.md`, `experiments/INDEX.md`, `README.md` | Locked `EXP-HALO-STAGE3-31B` (`LOCKED_PRE_EXECUTION`) for `google/gemma-4-31B-it` incorporating `/corpus_stage3/` (`8,459` zero-leak base theorems `7b629851...`, `300` train-only `T2–T4` tasks, teacher & `K=2` repair traces), `GaugeWhitenedActGRA`, hardened `AntiGoodhartGate`, `graph_init_guard` `K=2` repair, `AntiDoomTacticGuard`, zero-copy `P3`, `rstation_p40`, `G1–G10` kill gates, and `weft-loom` artifact contract (`SHA-256[:16] = 32cc8646c6a0743d`). |
| **Hardening Test Suite** | `tests/test_spec_portal_harden.py` | End-to-end deterministic CPU + live Lean `4.36.0` suite covering all 3 hardening modules + Round-03 preregistration contract (`0` bare asserts, `-I -O -B` and `-I -B -W error` clean). |

---

## 2. Full Verification Matrix (`35/35` 5-Mode Bit-Identity + Readiness + `audit-check`)

All `7` suites verified **5/5 bit-identical** under `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, Lean `4.36.0` Release), preserving `30/30` existing Round-01/02/02b/v3 parity + adding `5/5` new hardening parity:

| Suite / Gate | Modes | Status | Stdout SHA-256 (`16`-hex) |
|---|---|---|---:|
| `tests/test_spec_v1.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (v3 preserved) | `072399255ba65f4b` |
| `tests/test_spec_synth_v2.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (`74` files) | `5df328ece897d038` |
| `tests/test_spec_converge_v3.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (v3 preserved) | `de9b202d2af1e907` |
| `tests/test_spec_portal_harden.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (`digest: 56a482bf...`) | `5b4a1a49f884b372` |
| `experiments/round_01_day1_sft_baseline/verify.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (v3 preserved) | `d780ce74b7c1d518` |
| `experiments/round_02_day2_offline_grpo_p4_repl/verify.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (v3 preserved) | `497cfdbec7e25711` |
| `experiments/round_02_scale_ladder/verify.py` | `3x -I -B`, `-I -O -B`, `-I -B -W error` | **5/5 BIT-IDENTICAL PASS** (v3 preserved) | `0573ba7ef2f77fe4` |
| `scripts/check_submission_readiness.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | **PASS** (`74` files, `1,090,283 B`, max `128,413 B`, `0` errors) | — |
| `aletheia audit-check $HOME/Projects/wc-spec --safety-scan --include-host-hygiene` | CPU-only | **PASS** (`74` files, `39` `.py`, `7` `.json`, `0` findings/leaks/CRLF/pycache/asserts/symlinks) | — |

---

## 3. Law-4 Scope Disclosure

- Strictly CPU-only hardening, preregistration, and live CPU Lean `4.36.0` verification (`0` GPU launches, `0` model weight loads, `0` fabricated Stage-3 metrics). Live Modal `1x H200` execution of `EXP-HALO-STAGE3-31B` (`google/gemma-4-31B-it` over `/corpus_stage3/`) remains queued for Big Run 2.
