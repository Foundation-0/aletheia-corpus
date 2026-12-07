# Brief: `spec-portal-harden` — Fold `P382`/`P385`/`P390` Unlocks into `Foundation-0/wc-spec` Pre-Big-Run-2

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<300K` (`rg -n` + `<=120L` slices). Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`, zero model weight loads).

## Mission
Harden `$HOME/Projects/wc-spec` (`main@c783929a9e89`, `isPrivate=true`) with the 3 highest-EV `Portals 382–392` unlocks BEFORE Big Run 2 (`google/gemma-4-31B-it` Stage-3) launches, while preserving `100%` of Round-01/02/02b/v3 tests and `30/30` 5-mode bit-identity!

## Read-Only Reference Reports
- `$HOME/Projects/expedition/scratch/PORTAL_382_385_REPORT.md` (specifically `P382 superhuman` `graph_init_guard` / AND-OR subgoals and `P385 erdos-pinned-distances` `moduleData` / zero-escape audit)
- `$HOME/Projects/expedition/scratch/PORTAL_390_392_REPORT.md` (specifically `P390 KLM-1.6-Chat` `antidoom` BFCL collapse warning)

## Deliverables (Clean, Minimal, Verified in `$HOME/Projects/wc-spec`)
1. **`P385` Zero-Escape `moduleData` Audit Upgrade (`anti_goodhart_gate.py`):**
   - Strengthen `AntiGoodhartGate` with strict Pure-`Init` constant/environment checks (block `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `axiom`, `sorryAx`, `Classical.choice` leakage via `#print axioms` + source-level lexer guards that cannot be bypassed by nested comments `/- ... -/` or strings).
   - Add domain-valid `R5` adversarial tests covering EVERY new bypass class (`0%` FN, `0%` FP on valid Pure-`Init` proofs).
2. **`P382` `graph_init_guard` & Structured Goal-State `K=2` Repair (`lean_prompts.py`):**
   - Add lightweight `graph_init_guard` / error-structured `K=2` repair prompt builder that extracts the exact Lean compiler diagnostic (unsolved goal state, unknown identifier, type mismatch) and injects targeted Pure-`Init` lemma hints + explicit anti-Mathlib/anti-hallucination guard for `T2–T4` multi-step proofs.
   - Verify with deterministic unit tests (`3x -I`).
3. **`P390` Anti-Doom Tactic Regression Guard:**
   - Implement a non-destructive loop/repetition check for `Riccati K=2` rollout/decoding that catches true degenerate token-spam loops WITHOUT penalizing legitimate repeated Pure-`Init` tactics (`intro`, `cases`, `induction`, `omega`, `rfl`, `constructor`, `simp`, `exact`).
   - Add explicit `R5` regression test proving `0%` false triggers on valid multi-branch proofs (`T2–T4`) and `100%` catch on true degenerate repetition loops!
4. **Stage-3 Preregistration (`experiments/round_03_gemma31b_stage3/PREREGISTRATION.md`):**
   - Draft the locked Round-03 `google/gemma-4-31B-it` Stage-3 preregistration (incorporating `/corpus_stage3/`, `GaugeWhitenedActGRA`, hardened `AntiGoodhartGate`, `graph_init_guard` `K=2` repair, `P390` anti-doom guard, zero-copy `P3`, `rstation_p40`, exact kill gates, and `weft-loom` artifact contract).
5. **Verify, Push & Signpost:**
   - Run full existing + new test suite via `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), keeping `30/30` 5-mode bit-identity green.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-spec --safety-scan` (`0` findings, `0` leaks, `0` host paths).
   - Verify `gh repo view Foundation-0/wc-spec --json isPrivate` (`true`), push to `main` (standalone `git -C ... push`), and post ONE crisp **5-8 line** link-only update on `Foundation-0/wc-spec#1`.
6. **Receipt & Handoff:** Write `$HOME/Projects/expedition/scratch/WC_SPEC_PORTAL_HARDEN_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA + test counts + receipt SHA-256) AND `swarm_wait(since=5879)` in the same turn.
