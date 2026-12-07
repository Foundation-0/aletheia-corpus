# Stage M5b — `aletheia-lean-triage` Train / Ablate / Quantize / Verify (SEALED)

Track S254 / EXP-Q122 · CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP/MKL_NUM_THREADS=4`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` · `WEIGHTS=0` / `ELF=0` in `expedition/` (all weights + predictions live only under `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/`). Every number below matches `STAGE_M5_VERDICT.json` (schema `m5-lean-triage-stage-m5b-v1`, generated `2026-12-01T21:13:34Z`). `build_lean_corpus.py` and all shared ledgers were **left untouched**.

## Data integrity (fail-closed)
- Corpus SHA-256 `c68cfd677ebe0421552be95a25fdf5a78839b9cb5bf67f069f4adeb2411ee0d9` · **16,537** theorems from 1,261 Lean files / 108 track groups.
- **25 R5 proof-term-leaked `goal_text` rows quarantined** (16 train / 0 val / 9 test) → retained **10,524 / 2,882 / 3,106**. Builder is frozen, so the leak is quarantined at load time and recorded in `r5_quarantine.json`, not patched.
- Track-group **and source-file** splits strictly disjoint (enforced at load time, re-derived in `test_24`): both the builder file identity `(track_group, file)` and the bare relative path have **zero** train/val/test overlap, and each of the **1,261** files maps to exactly one split. Vocab / TF-IDF / scalers / B0 thresholds fit on **train only**; `route_tau` calibrated on **train** promoted probs. Zero test tuning.
- B0 replication against `dataset_manifest.json` is **exact** on the full 16,537 rows. Manifest B0 test numbers (tier F1 0.379133) are on the pre-quarantine n=3115 split; the retained-test B0 below is recomputed on n=3106.

## Held-out test table (n=3,106 · id-aligned · macro-F1 over all classes, zero-support=0)

| Model | `proof_tier` macro-F1 | tier AUROC | `tactic_family` macro-F1 | family AUROC | `proof_lines` MAE (log1p) | params |
|---|---|---|---|---|---|---|
| `B0_length_heur` | 0.378136 | 0.565334 | 0.202220 | 0.586190 | 0.853071 | — |
| `B1_tfidf_linear` | 0.477328 | 0.684283 | 0.314251 | 0.731128 | 0.710016 | 20,490 |
| **`B2_dense_mlp` (PROMOTED, seed 137)** | **0.502318** | 0.706237 | 0.327358 | 0.740688 | 0.692640 | **239,242** |
| `B2_dense_mlp_int8` (shipped) | 0.501479 | 0.706200 | 0.326803 | 0.740613 | 0.692638 | 239,242 |
| `M5_ergo_micro_moe` (best seed 137) | 0.495508 | **0.724689** | **0.342353** | 0.733272 | **0.688739** | 278,034 |
| `R5_null` (same-arch shuffled-label) | 0.287940 | 0.506853 | 0.146459 | 0.509291 | 0.865161 | 239,242 |

AUROC = one-vs-rest rank statistic. `proof_lines` target is `log1p(lines)`; MAE in log1p units. B0 probs are one-hot. Route head: TRIVIAL/MEDIUM → `ROUTE_PROVER_05B`, HARD → `ESCALATE_FRONTIER`, max tier prob < `route_tau` → `UNCERTAIN`.

**Promotion (zero cherry-picking):** winner = argmax of `val` mean(tier, family) macro-F1 across all 7 fits. `B2_dense_mlp` seeds 42/137/2026 → 0.428290 / **0.439764** / 0.438883; `M5_ergo_micro_moe` → 0.432308 / 0.438745 / 0.417413; `B1_tfidf_linear` → 0.413788. Promoted **B2 seed 137** at 0.439764.

**Training:** `epochs=16`, `batch_size=64`, seeds `[42, 137, 2026]`, Adam lr 2e-3 / wd 1e-4, per-epoch val checkpoint selection; B1 = LBFGS (50 iter, strong-Wolfe) on train-fit char-3 + token TF-IDF (2048). Total wall **41.64 s** (B1 2.30 s · B2+M5×3 seeds 32.12 s · R5 null 3.89 s), end-to-end 42.43 s.

**M5 architecture (as specified, implemented and ablated):** Ergo-inspired non-gated `ReLU²` micro sigmoid-MoE — 8 routed micro-experts (192→48→192), top-2 **sigmoid** routing with `sqrt(2)` scale, aux-loss-free `router_bias` load balancing (non-gradient, +0.01·(1/8 − load) per step), 1 shared `ReLU²` expert, **per-expert output RMSNorm** before the residual sum. 278,034 params.

## Honest findings (Law-3)
1. **The Ergo MoE did not win.** B2 dense MLP took val by **0.001019** (0.439764 vs 0.438745) — inside seed noise. The MoE is competitive, not superior, at this corpus scale.
2. **On held-out test the MoE beats the promoted model on 4 of 6 metrics**: family macro-F1 (0.342353 vs 0.327358), tier AUROC (0.724689 vs 0.706237), lines MAE (0.688739 vs 0.692640) and route macro-F1 (0.452533 vs 0.430928). B2 wins tier macro-F1 (0.502318 vs 0.495508) and tier accuracy (0.6394 vs 0.5953). The val-argmax rule was honoured anyway — **no test-based re-promotion**.
3. **Abstention is effectively dead.** `route_tau` landed on the grid floor **0.35**, so `UNCERTAIN` fires on only **0.45%** of test rows (B2) and coverage-accuracy ≈ accuracy (0.6843 vs 0.6813). Since max softmax prob ≥ 1/3, tau ≤ 1/3 would make the route unreachable entirely. The shipped router is a near-hard 2-way classifier, not a calibrated abstainer.
4. **Absolute quality is modest** — tier macro-F1 0.50, family macro-F1 0.33 on 6 families. Lift over the length heuristic is real (+0.124 / +0.125) but this is a triage prior, not a proof oracle.
5. **R5 null collapses correctly**: tier macro-F1 0.287940, AUROC 0.506853 (≈ chance). Its raw accuracy 0.5670 is majority-class (HARD) collapse — macro-F1 is the honest statistic, and it is 0.214 below the promoted model.
6. 25 goal rows still carry proof-term leakage from the frozen M5a builder; they are excluded from every fit and every metric. Fixing the builder is deferred and out of scope here.

## Kill gates
- **KG-1 (lift): PASS.** tier F1 lift vs B0 **+0.124182** (≥0.05 ✓) · family F1 lift **+0.125138** (≥0.05 ✓) · lines MAE 0.692640 ≤ B0 0.853071 ✓ · promoted beats B0 on val ✓.
- **KG-2 (footprint): PASS.** INT8 **0.347750 MiB** (364,642 B ≤ 4 MiB ✓) · CPU **p50 0.3939 ms / p99 0.8257 ms** (<3 ms ✓) · INT8↔FP32 label agreement **0.999034** (≥0.98 ✓) · max abs prob err **tier head 0.006319 / family head 0.007218**, joint max **0.007218** (both heads ≤0.05 ✓ — the frozen verdict's `max_abs_err` field is **tier-head only**, see scope note below) · train wall **41.64 s** (≤60 ✓) · **GPU 0** ✓.
- **KG-3 (verification / R5): PASS.** corpus SHA verified ✓ · track disjoint ✓ · B0 manifest replication exact ✓ · corrupted-SHA **fail-closed** ✓ · null collapses (0.287940 < 0.45 and < promoted − 0.10) ✓ · live CLI smoke verified by `test_lean_triage.py` ✓.

## Verification (all PASS)
- `test_lean_triage.py` — **25/25 ×3 `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) OK, **0 bare `assert`s**. Covers exact id-aligned re-derivation of the shipped **INT8** and **FP32** checkpoints ≤1e-4, INT8↔FP32 agreement **and per-head (tier + family) max prob error**, verdict metric + KG recomputation from the aligned predictions, honest val-argmax promotion, R5 null collapse, quarantine / track / **source-file** disjointness, **independent R5 signature oracle**, `route_tau` semantics, live CLI `--lean-file` / `--stdin` / `--self-test`, corrupted-SHA + **config-only tamper** + meta/config joint-swap + oversized/missing-input fail-closed, and `WEIGHTS=0`/`ELF=0`.
- `test_build_lean_corpus.py` — **17/17 ×3 `-I`** OK (builder unchanged).
- `audit-check track-s254-aletheia-micromodels/m5_lean_triage --safety-scan` — **status=PASS**; syntax/bare-assert/leak/safety/path/pycache findings all **0**.
- `sha256sum -c SHA256SUMS` in the export dir — **5/5 OK**.
- Live CLI `--self-test`: 3 theorems parsed, prob sums 1.0, routes valid, p50 0.4983 ms / p99 1.3652 ms, model SHA `695ffb20…`.

## Artifacts (`$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/`)
| File | Bytes | SHA-256 |
|---|---|---|
| `model_int8.json` | 364,642 | `695ffb20ad02271c6c84c2d182e87af282f9623cdfb0b8875cf49e63a34695e6` |
| `model_fp32.json` | 6,204,937 | `d947d8dcccc7b80908c0caf0ea3b194b9626938309eebf8c247815e71d08c1c4` |
| `config.json` | 65,485 | `aa5d718bf072b71d73905c2ba5833defad069559d3921cfe8782a8a055022ad7` |
| `test_predictions_aligned.jsonl` | 7,022,966 | `a2d248ab374ce03feea217ad4279d17de411a773af77aef2215fd93784ab3d3e` |
| `data/lean_triage_corpus.jsonl` | 15,995,385 | `c68cfd677ebe0421552be95a25fdf5a78839b9cb5bf67f069f4adeb2411ee0d9` |

INT8 scheme: per-row symmetric weights-only INT8 (biases / norms / router_bias FP32). Loader SHA-256 verifies **`config.json` itself** against `SHA256SUMS` before parsing it, cross-checks the checkpoint hash against **both** `config.json` and `SHA256SUMS`, and the embedded meta against config — so a joint checkpoint+config swap **and** a config-only vocab/IDF/scaler tamper both fail closed; `O_NOFOLLOW`, capped reads.

## Blinded audit closure (`M5_BLIND_AUDIT_SUMMARY`, ZERO retrain)

Every P1/P2 finding closed **without retraining and without altering any exported artifact**: `config.json`, `model_int8.json`, `model_fp32.json`, `test_predictions_aligned.jsonl`, the corpus and `SHA256SUMS` are byte-identical (`sha256sum -c` **5/5 OK**), and `STAGE_M5_VERDICT.json` is untouched. Only trainer/loader/test/report code changed.

- **P1 — `config.json` hash never verified at load (`load_model`).** Fixed: `config.json` is now SHA-256 verified against `SHA256SUMS` *before* it is parsed, so tampering with `vocab` / `idf` / `num_mean` / `num_std` — i.e. **outside** the 6 cross-checked meta keys — fails closed instead of passing silently. `test_23` proves this at both the loader and the **live CLI** (`--model-dir`, rc≠0, `fail_closed=true`, no `theorems` emitted, no raw home path). The report's joint-swap claim is now literally true. `test_05` re-signs `SHA256SUMS` after its meta tamper so it still exercises the meta/config cross-check itself rather than short-circuiting on the new hash gate.
- **P2 — file-level split disjointness unverified.** Fixed: `load_corpus` now asserts disjointness of the builder file identity `(track_group, file)` **and** of the bare relative path across all three split pairs, alongside the existing track-group check. `test_24` re-derives it independently: **0** overlaps on all three pairs, **1,261** files each owned by exactly one split, matching `dataset_manifest.n_files`. Track ⇒ file holds; a bare relpath alone does *not* imply a track (the same relpath recurs under different tracks), which is why the pair is the canonical file identity.
- **P2 — `max_abs_err` scope overstated.** The recorded **0.006319** is the **tier-head-only** max abs prob error, not an all-heads bound. Measured live from the shipped checkpoints on the retained test split: **tier 0.006319016**, **family 0.007218003**, **joint max 0.007218003** (both ≤0.05). `test_09` now bounds **both** heads and cross-checks the frozen verdict's legacy `max_abs_err` against the live tier value; the trainer emits explicit `max_abs_err_tier_probs` / `max_abs_err_fam_probs` keys going forward. Because retraining is out of scope, the frozen verdict keeps its legacy tier-only field and it is labelled as such here and in KG-2.
- **P2 — R5 quarantine completeness self-certified.** Fixed with an **independent oracle** (`test_25`) that never calls `r5_leak`, `FORBID` or its `\bby\b` regex: (i) **structural `:=`-absence** over all 16,537 goals — **0** occurrences, confirming the builder's depth-0 signature split held; (ii) a proof-marker scan over the **builder's own tokenizer** (`by` / `sorry` / `admit` / `sorryAx` tokens), whose flag set is a **subset** of the 25 quarantined ids (20 of 25) and touches **zero** retained rows; (iii) a **feature replay** `goal_features(goal_text) == features` on every row — **0** mismatches, proving the shipped features were computed from the shipped signature alone. The quarantine is therefore *conservative* (heuristic ⊇ independent oracle) rather than self-certified. The 25 leaked rows remain quarantined; the frozen builder is still not patched.

Residual honest caveat: the independent oracle is a different implementation over the same goal text, not a re-parse of the original Lean sources (the corpus ships no proof bodies or source hashes), so it bounds *retained-goal* leakage rather than re-deriving the builder's cut from source.

**Advisory only.** The Tier-0 Lean kernel remains the sole accept authority; nothing here accepts a proof.
