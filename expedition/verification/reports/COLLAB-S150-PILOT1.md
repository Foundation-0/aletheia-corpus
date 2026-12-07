# Collaboration Report — `COLLAB-S150-PILOT1` (Live 3-Topic × 3-Round × 7-Seat Adaptive Seminar, Arm A+ with SEAT-0)

- **Queue Item:** Track S150 Pilot 1 (`#3645`, Variation A `scholars`, chair `aletheia`)
- **Timestamp (UTC):** `2026-11-26T12:15:00Z`
- **Public artifacts:** `track-s150-trans-historical-socratic-seminar/live_pilot1/` (`9` files: per-topic `*_session.json`, `*_turns.json`, `*_SUMMARY.md`) — `0` home-path leaks; every file passes `assert_clean_public_text(check_model_pollution=True)`; `aletheia audit-check track-s150-trans-historical-socratic-seminar --strict-unseeded` **PASS** (`19` files, `15` JSON, `0` leaks, `0` JSON errors).
- **Prompt hygiene:** all `63` seat prompts were model/vendor/harness-agnostic (seat role, topic, prior-round transcript with referee verdicts, live interposition hits, strict schema); provenance is recorded only here.

## 1. Results

| Topic | Turns | PASS / CEX | Max depth | Repairs | Cross-seat | Hist→SEAT-0 / SEAT-0→Hist | G2 | G5 | `transcript_sha256` |
|---|---|---|---|---|---|---|---|---|---|
| 1 `Foundation-0/continuum` | 21 | 16 / 5 | 3 | 5 | 9 | 2 / 3 | PASS | PASS | `33895402c91b5328404f46788d37e5fab2db4a251df7069f48cd071a5effcfd9` |
| 2 `Foundation-0/aletheion` | 21 | 16 / 5 | 3 | 8 | 8 | 2 / 1 | PASS | PASS | `a2ef42a15ac872fdc923dab3a8c96565d18767458661baffb2880c5769a6c13b` |
| 3 `Foundation-0/cave-expedition` | 21 | 19 / 2 | 3 | 7 | 13 | 1 / 7 | PASS | PASS | `afff3a9cb98987772e51f30d92036b09f70b128246c4771b9848aef792df7aca` |
| **Total** | **63** | **51 / 12** | 3 | **20** | **30** | 5 / 11 | 3/3 | 3/3 | |

Final chair syntheses (R3 SEAT-0, all `PASS_WITNESS`): Topic 1 — Fricke-discriminant two-signature unification (`kappa = nrd(gh-hg)`, definite `kappa = 2D >= 0` vs split transpose pairs `kappa <= 0`, mod-16 SO(3) parity transfer); Topic 2 — CRT -> coprime traversal -> hysteresis valve -> tree-checksum self-auditing telemetry certificate with bounded-chatter laws; Topic 3 — Schur/GL(Z)/GF(2)/Eulerian unified congruence certificate (refuting an earlier unconditional block-drop claim with `M = [[3,3],[3,4]]`). All novelty graded N1.

## 2. Seat Provenance Matrix (external record only)

| Seat | Primary route | Failovers used |
|---|---|---|
| SEAT-0 (chair) | `claude 2.1.332 -p --strict-mcp-config --tools ""` | T1 R3: first run timed out (`RC=124`), rerun; T1 R3 & T2 R1: resumed same session to add/flatten mandatory `epistemic_web_interpositions` (content unchanged) |
| SEAT-1 | `qwen4-max` via `opencode run -m opencode-go/qwen4-max` | T3 R1: native `qwen` hit `--max-wall-time` -> OpenCode; T3 R2/R3: OpenCode Go weekly quota -> native `qwen -m qwen4-max --approval-mode plan --max-wall-time 420/600` |
| SEAT-2 | `opencode-go/gpt-6-luna` | T3 R3: OpenCode Go weekly quota -> `vibe --model zai-glm-5-3`; JSON syntax error re-emitted via `vibe --resume` (content unchanged) |
| SEAT-3 | `vibe --model deepseek-v4-1-flash-1017` | T3 R1: tool-attempt turn-limit -> rerun with explicit no-tools prefix |
| SEAT-4 | `vibe --model mistral-large-4-0` | T3 R1: same as SEAT-3 |
| SEAT-5 | `opencode-go/kimi-k3.1-pro` | T3 R3: OpenCode Go weekly quota -> `commandcode -m moonshotai/kimi-k3.1-pro` |
| SEAT-6 | `grok -m grok-4.7-build-fast --reasoning-effort low` | — |

Transport-only normalizations (logged by the referee harness): Python-literal `True`/`False` converted to JSON booleans in T2 R2 SEAT-5 and T3 R2 SEAT-5; no semantic edits to any turn.

## 3. Method Notes

- Every turn passed `validate_seminar_turn` (schema + anti-theater + AST sandbox) and `run_isolated_referee` (`python3 -I -B`, pure int/Fraction, zero floats) before entering the session DAG; `evaluate_seminar_session` recomputed all verdicts.
- Round-N prompts were generated from Round-(N-1) refereed turns (claims, minimal counterexamples, verdict hashes) plus live `--interpose` hits from the epistemic RAG graph.
- Harness gotchas learned during the pilot were folded into `docs/EXTERNAL_HARNESS_DELEGATION_MANUAL.md` (Claude cwd-scoped `--resume`, no `--bare` under OAuth, Vibe/Grok explicit no-tools prefix, OpenCode Go 5-hour and weekly quotas, qwen4-max routing).
