# PREREG-S254-M1-M6 — Aletheia Clean-Room Micro-Model Fleet (Track S254 / EXP-Q122, Stage M1a)

Date: 2026-12-01 · Author: qwen-code (single autonomous researcher, CPU-only, `CUDA_VISIBLE_DEVICES=""`) · Status: PREREGISTERED — FROZEN before any M1 training.

## 0. Fleet-wide invariants (apply to every M1..M6)
- Strict build order M1 → M6; no later model starts before the prior model's kill gates are adjudicated.
- Every model CPU-only at inference: `0` GPU contention, `0` VRAM, guard-yield protocol (`ALETHEIA_RESOURCE_GUARD_ACTIVE`) honored; training CPU-only or guarded GPU with `host_resource_guard.py` preconditions.
- Tier-0 formal invariants are NEVER replaced by neural inference: `hooks/hygiene_core.py` H1–H4, K-06 resource guard, SHA-256 receipts, JSON verdict re-derivation, `aletheia audit-check`/`mutate`/`gate-v2`, `lake env lean` + `#print axioms`, NO-LICENSE/`isPrivate` gates stay symbolic and veto every neural output.
- Clean-room Apache-2.0: all training data anonymized numeric/derived from own logs (no third-party weights; desert-ant-labs source-available assets are architecture-reference only, zero weight reuse).
- Honest Law-3 null baselines for every model: majority-class, shuffled-label, and keyword/template nulls at matched parameter/latency budget, seed 42, disjoint chronological splits; a model that does not beat its nulls is FALSIFIED and the symbolic baseline stays production.
- Kill gates KG-1..KG-4 (fleet-wide): KG-1 statistical power & data integrity (enough runs/positives, leak-free chronological split, `3x -I` parity); KG-2 held-out metric floors vs nulls; KG-3 latency/size caps on this CPU (i9-11900H); KG-4 zero Tier-0 bypass / zero false gate accepts / zero raw-path or secret emission. Any KG fail ⇒ kill or falsify, logged in `verification/AUDIT_LOG.md`.
- Verification: R1 `aletheia audit-check --safety-scan` + `aletheia mutate`; R2 blinded confirmation by two non-Claude external CLIs; `0` Claude-on-ML; `3x -I -B` selftests, `0` bare asserts.

## M1 `aletheia-homing-cx` (Stage M1a data → M1b train)
- Budget: ~50K–250K params, <=1.0 MiB INT8, <0.5–2.0 ms pure-stdlib CPU inference (`0` PyTorch/NumPy at runtime).
- Architecture: continuous-time SO(2) ring-phase + gated vector path integrator over live worker telemetry.
- Targets: early-warning `P(stall / RC=53 / RC=55 / timeout / error)` + `homing_state` ∈ {CONVERGING, ORBITING, DRIFTING, UNCERTAIN}.
- Data: leak-free numeric trajectory dataset (`m1_homing_cx/build_dataset.py`), T=20 causal prefix bins, strict chronological 65/15/20 split, terminal footers stripped before slicing.
- Wiring: `ext_worker_run.py` + `aletheion-worker-radar` (advisory only; Tier-0 timeout/turn guards remain authoritative).
- Nulls: majority-class + per-feature logistic threshold + shuffled-label at matched budget. KG-1: >=200 runs and >=30 positives else augment/expand sources before training; KG-2: early-prefix (<=40%) AUC >= null + 0.05; KG-3: p95 < 2.0 ms stdlib; KG-4: zero footer-token leakage (R5 negative control).

## M2 `aletheia-vacuity-radar`
- Budget: ~15M–23M i8, <=20 MiB, <15 ms CPU.
- Pre-council code/diff span detector: 12 adversarial vacuity classes + explicit CLEAN/UNCERTAIN abstention head.
- Data: `AUDIT_LOG.md` catches + `aletheia mutate` mutants + prover escapes (own Apache-2.0 artifacts).
- Nulls: lexical keyword detector + majority. KG-2: >=5 pp F1 over null, 0 false-CLEAN on trap set; KG-4: abstention calibrated, Tier-0 `audit-check` veto intact.

## M3 `aletheia-operator-fingerprint`
- Budget: ~15M–20M i8, <=20 MiB, <10 ms CPU.
- Domain-stripped contrastive mathematical operator embedder, adversarially anti-aligned to Law-5 vocabulary smuggling (SOP-19 & SOP-22).
- Nulls: hashed-n-gram lexical embedder + random-projection control. KG-2: >=5 pp smuggling F1 over lexical null; KG-4: `aletheia gate-v2` remains the accept authority.

## M4 `aletheia-steelman-lens`
- Budget: ~20M i8, <=22 MiB, <20 ms CPU.
- Dual-head (claim, excerpt) classifier: PROTOTYPE_FRICTION vs REAL_OBSTRUCTION + SCOPE_INFLATION head.
- Data: own steelman/interpose ledger pairs, anonymized. Nulls: keyword/template + shuffled-pair. KG-2: >=10 pp macro-F1 over null; KG-4: advisory only, PI rulings never automated.

## M5 `aletheia-lean-triage`
- Budget: ~10M–20M i8, <=18 MiB, <10 ms CPU.
- Lean 4 goal-state router paired with existing local `ahrazzle/aletheia-prover-0.5b`; every proposed tactic kernel-checked (`lake env lean` + `#print axioms`, `0` false accepts).
- Tracks: S244/S246/S250 + `discopy-next` `discolean/`. Nulls: random tactic ordering + prover-only. KG-2: >=15% goal-closure lift; KG-4: kernel is sole accept authority.

## M6 `aletheia-harness-oracle`
- Budget: ~5M–15M i8, <=15 MiB, <5 ms CPU.
- Multi-CLI router + turn/timeout/batch-script predictor + semantic H4 risk scorer, strictly vetoed by Tier-0 `hooks/hygiene_core.py`.
- Data: M1 trajectory corpus + harness outcome ledger. Nulls: static policy table + majority. KG-2: >=10 pp routing accuracy over table; KG-4: any H4 bypass ⇒ hard stop.

## Stage M1a deliverables (this commit)
`m1_homing_cx/build_dataset.py` (stdlib-only, `3x -I`, `0` bare asserts, `O_NOFOLLOW` safe reads) → `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/data/trajectories.jsonl` + `m1_homing_cx/dataset_manifest.json` + `m1_homing_cx/test_build_dataset.py`. No training yet; M1b starts only after KG-1 adjudication of the mined corpus.
