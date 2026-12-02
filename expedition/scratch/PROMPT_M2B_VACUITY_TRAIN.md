# Task: Stage M2b — Train, Ablate, Quantize (<=20 MiB INT8), & Verify `aletheia-vacuity-radar`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** Run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch training (`peak RAM < 2.0 GiB`). Keep `WEIGHTS=0` inside `$HOME/Projects/expedition/` (store ALL model binaries in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Zero raw `/home/` paths in any file. Do NOT modify shared ledgers yet.

## 1. Load Track-Grouped M2a Corpus & Verify Zero Leakage
Load `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/data/vacuity_corpus.jsonl` (`1,658` examples: `train=1015 / val=368 / test=275`, `133` track groups, strictly zero track overlap, Python + Lean 4, `CLEAN` + `V01..V12`, `naive regex obfuscated recall = 0.099`).
Assert (with explicit fail-closed check, zero bare `assert`s) that `track_group` sets of `train`, `val`, and `test` are strictly disjoint and fit ALL vocabularies/scalers/tokenizers strictly on **`train` ONLY**!

## 2. Train & Honestly Ablate 4 Models (`track-s254-aletheia-micromodels/m2_vacuity_radar/train_vacuity_radar.py`)
Design for **genuine obfuscated-vacuity detection** (catching aliased variables `a = x; check(a == x)`, indirect `float` / `getattr`, empty-iterator `all()`, comment-buried Lean escapes, self-throwing R5 controls, dead-mutant oracles) PLUS **per-line suspect span localization** AND **explicit `CLEAN / UNCERTAIN` abstention head**!
Compare 4 models on strictly held-out track-grouped `test` (`275` snippets — reporting BOTH `overall` AND the hard `ast_mutant_obfuscated` slice AND `real_audit_catch` slice!):
1. **`B0_regex`** (deterministic regex/keyword null baseline — reproduces `0.099` obfuscated recall).
2. **`B1_tfidf_linear`** (strong classical baseline: char 3–5 + code-token 1–2 TF-IDF + L2 logistic/SVM, snippet-level).
3. **`B2_struct_mlp`** (AST/structural code-feature MLP, `<300K` params: AST node-type histograms, Python alias-graph / identifier-equality / exception-flow / exact-Q-vs-float co-occurrence / Lean tactic-header structural descriptors + line features).
4. **`M2_vacuity_radar`** (Compact **Hybrid Multi-Scale Code-Token Dilated-CNN + Structural-AST Line-Span Encoder**, `~1M–6M` params, `<= 10 MiB` INT8 quantized, `<15 ms` CPU inference!):
   - Jointly encodes **each line** via:
     (a) learned subword/code-token + char-trigram embeddings through multi-scale 1D convolutions (kernels `k=1,3,5`), PLUS
     (b) explicit compact structural AST/syntax-role line descriptors (so aliased equality, float ops inside exact-Q context, empty-list guards, bare asserts, reflection calls, Lean meta keywords are structurally visible even under renaming/obfuscation!),
   - Aggregates across lines via a 2-layer bidirectional dilated-Conv / lightweight self-attention context encoder (captures cross-line alias flow like `a = x` on line `i` followed by `a == x` on line `i+1`!),
   - Outputs:
     - **Snippet-level 13-class logits** (`CLEAN` + `V01..V12`) + calibrated `p_vacuous = 1 - P(CLEAN)`
     - **Per-line suspect probability `p_line(i)`** (exact span localization — IoU / Top-3 line hit rate on positive test snippets!)
     - **Explicit abstention / confidence score** (`CLEAN`, `SUSPECT`, `UNCERTAIN` — calibrated strictly on `val`!).
   - Run 3 seeds (`[42, 137, 2026]`) for `M2_vacuity_radar` to report mean ± std!

## 3. Strict Law-3 Kill Gates (`KG-1..KG-4`)
- `KG-1` (Obfuscated & Overall Lift): On held-out `test`, promoted model beats `B0_regex` obfuscated recall (`0.099`) by `>= +0.40` (target `>= 0.70` obfuscated recall at `>= 0.85` precision!) AND beats or matches `B1_tfidf_linear` on macro-F1 / obfuscated F1 + delivers `>= 0.65` Top-3 line-span hit rate on positive snippets! (Honest reporting: if `B1` or `B2` wins on any metric, state clearly without hiding!)
- `KG-2` (Tiny CPU Footprint): Quantized INT8 checkpoint `<= 20 MiB` on disk (`$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`), `WEIGHTS=0` in `expedition/`, CPU p99 inference latency `<= 20 ms` per snippet (`target <= 15 ms`), `0` GPU, INT8 vs FP32 parity verified (`max_abs_err <= 0.05` / `>= 98%` label agreement).
- `KG-3` (Verification & R5 Controls): `3x -I` PASS (`0` bare `assert`s), `aletheia audit-check --safety-scan` PASS, PLUS real domain-valid R5 controls:
  - Shuffled-label null collapses macro-F1 to near-chance (`< 0.15`) and fails `KG-1`.
  - Corrupted checkpoint SHA fails fail-closed.
  - Known clean verified script vs injected obfuscated `V01` (`alias_eq`) & `V05` (`float_in_Q`) & `V10` (`lean_sorry`) live CLI smoke check!

## 4. Clean Inference CLI & Final Artifacts
- Write `track-s254-aletheia-micromodels/m2_vacuity_radar/vacuity_infer.py` (clean CPU CLI: accepts `--file <path>` or `--diff <git-diff>` or `--stdin`, loads INT8 weights with SHA-256 + `O_NOFOLLOW` verification, emits strict JSON with `verdict`, `top_class`, `p_vacuous`, `confidence`, `suspect_lines` (top-k line numbers + scores), `latency_ms`, `model_sha256`).
- Write `track-s254-aletheia-micromodels/m2_vacuity_radar/test_vacuity_radar.py` (`3x -I` PASS with R5 controls!).
- Write `STAGE_M2_VERDICT.json`, `STAGE_M2_REPORT.md`, and `scratch/M2B_VACUITY_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
  - Exact 4-model test table (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`) covering overall F1/AUROC, **obfuscated recall/F1**, **real_audit_catch recall**, and **line-span Top-3 hit rate**.
  - Model params, INT8 size (`MiB`), CPU p50/p99 latency (`ms`), INT8 agreement, `KG-1..KG-3` verdicts, `3x -I` + `audit-check` results, and SHA-256s.
