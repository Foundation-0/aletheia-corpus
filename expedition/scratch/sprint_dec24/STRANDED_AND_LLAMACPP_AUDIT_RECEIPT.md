# Stranded work and Nanbeige runtime audit · 2026-12-25

## Local work

- **SUPERSEDED** · `fc_fast_push` `78373380` adds 158 lines to `936.lean` for the three abc-conditional non-powerfulness results. The same branch has a rewritten open PR at `0aecc43b`, and math0 merged proofs of all three results. [formal-conjectures #10793](https://github.com/google-deepmind/formal-conjectures/pull/10793) · [math0 #190](https://github.com/Foundation-0/math0/pull/190)
- **GENUINELY_STRANDED (partial)** · `solved_conjectured_1337/repo` `5b4563d3` formalizes Fast JL boosting across 13 files (+1,498/−5). The core shipped, but the tighter `five_step_grid_le_993` bound and the rational `five_step_rat_wall` lemma were absent from the checked upstream work. [math0 #290](https://github.com/Foundation-0/math0/pull/290) · [solved-conjectures #2709](https://github.com/1337isnot1337/solved-conjectures/pull/2709)
- **GENUINELY_STRANDED (Dec 11 artifacts)** · `wc-showcase` `0d014bb` updates `README.md` and `data/dec10_sprint.json` and adds `data/wc_multimodal_highn_dec11.json` and `docs/WC_MULTIMODAL_HIGHN_APPENDIX.md`. Open #9 supersedes the 63,124-event summary with 198,660 events. The two added files are absent from `main` and the checked PRs. [wc-showcase #9](https://github.com/Foundation-0/wc-showcase/pull/9)
- **PARTIALLY COVERED** · `aletheia-s168-velocity-engine` is ahead 2 / behind 53 on its tracked branch. Of 18 dirty files, 8 match live `main` (`7b5b459`), 1 more exactly matches #173, 7 differ from the PR versions on overlapping paths, and 2 are outside those PR file lists. [#171](https://github.com/Foundation-0/aletheia/pull/171) · [#173](https://github.com/Foundation-0/aletheia/pull/173) · [#174](https://github.com/Foundation-0/aletheia/pull/174)
  - #174 is open and revises both guards and `tests/test_sop12_guard_r5.py`. All three differ from the dirty copies. The local `tests/test_law2b_rescue_guard_r5.py` differs from `main`, and `tests/test_fast_paths_lpi318.py` has a revised counterpart under `tests/test_fast_paths.py` in open #173.
  - All 18 files match local snapshot `d1b5dad`. Open #171 carries rebased equivalents of the two ahead commits. Recent local history is `26f3c71`, `e7fbbec`, `8154236`, `49abcba`.

## Nanbeige4.3-3B

- **SOURCE SUPPORT PRESENT · RUNTIME NOT READY.** The checkout at `scratch/lpi206_ml_campaign/batch_c_deep_sources/llama.cpp` under `~/Projects/expedition` is tag `b13562`, commit `d0a75b311e636c2aee571ba7ef0b555a60370523`.
- The `nanbeige` architecture has a model loader in `src/models/nanbeige.cpp`. Its `NanbeigeForCausalLM` converter reads `num_loops`, which is `2` in the cached 4.3 config. CUDA backend source is present, `GGML_CUDA` defaults to `OFF`, and no compiled CUDA backend was found.
- No `llama-cli`, `llama-server`, `llama-speculative`, `llama-bench`, `llama_cpp` wheel or install, or vLLM/SGLang install was found in `$PATH`, `~/.local/bin`, `~/Projects`, `~/.cache`, or `~/.venvs/aletheia-gpu`.
- HF snapshot `1839e48bbb22c1991b1b7ff53122a26d981fc82d` has the base README, config and shard index. Both safetensors shards and a Nanbeige GGUF are absent from the hub cache. Dflash2 has a config cached, and derivative snapshots contain metadata or source files.

Read-only checks used `CUDA_VISIBLE_DEVICES=""`. No GPU calls, inference, builds, pushes, destructive Git commands, or weight downloads.
