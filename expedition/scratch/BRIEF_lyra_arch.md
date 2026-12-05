# Brief: Portal Family P432 — `luka0x12/Lyra` Architecture & Checkpoints Full Excavation + Independent Verification

## Scope & Target Portals (ALL public; zero CAPTCHA bypass; STRICT `WEIGHTS=0` — NO weight downloads!)
1. `https://github.com/luka0x12/Lyra`
2. `https://huggingface.co/luka0x12/Lyra-326M-base`
3. `https://huggingface.co/luka0x12/Lyra-326M-Instruct`

## Hard Guardrails
- Load worker profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `engineer.md` if needed; check `profiles/`).
- **STRICT `WEIGHTS=0` (NEVER download `.safetensors`/`.bin`/`.pt`/`.gguf` weights — inspect HF API JSON, `README.md`, `config.json`, `tokenizer_config.json`, file tree, and remote safetensors metadata headers ONLY!), CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.**
- **NEVER print, echo, or commit any secret** (if using `$HOME/Projects/expedition/tools/tavily_client.py`, never log or display `chabi/tavily.txt`).
- **License Check First:** Inspect `luka0x12/Lyra` and both HF repos' licenses immediately. If `license:null` or restrictive, quarantine strictly (zero code copying; clean-room math/analysis only).
- **Keep context `<350K`:** use `rg -n`, `<=120L` slices, scratch parsers; never dump huge files to stdout.
- **No bare `assert`s** in verification scripts; run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Required Protocol Steps
1. **Full Repo, Branch, Open-PR, HF Metadata, Author-Graph & Nested-Link Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Inspect `luka0x12/Lyra` via `gh api` / shallow clone in `/tmp/luka_lyra` (delete `/tmp/luka_lyra` when done or keep clean): read full repo tree, architecture files, training/inference/eval scripts, license, ALL non-`main` branches, ALL open PRs vs `main`, commits, issues (`SOP-9`).
   - Inspect HF API metadata, `README.md`, `config.json`, `generation_config.json`, `tokenizer_config.json`, discussions/PRs for `luka0x12/Lyra-326M-base` and `luka0x12/Lyra-326M-Instruct` (`WEIGHTS=0`!).
   - Enumerate `luka0x12`'s full public GitHub portfolio (`isPrivate==false`, repos/branches/PRs) AND full public HF portfolio (`models`, `datasets`, `spaces`, `collections`) (`SOP-10`, `SOP-18`).
   - Trace nested outbound links (`depth 1 -> 2`, cycle-safe, public-only; use `tools/tavily_client.py` if needed) and save the link DAG inside the report.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `Law 5`):**
   - Strip Lyra's naming/marketing down to exact mathematical operators (parameterization, attention/recurrence/state-space/routing/MLP/norm/positional encoding/precision/training objective/data mix).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "luka0x12 Lyra 326M Architecture" --text "<stripped primitives>" --json` and record all 7-pillar interposition hits (including `bayt-al-hikma` / `aletheia-corpus` `SOP-16`).
3. **Exact-Operator Audit, Steelman, Bug/Gap Hunt & Prior-Art (`Laws 2, 2b, 3, 4, 5`):**
   - Verify exact parameter count (`326M` claim vs analytical formula from `config.json` and code — check tied/untied embeddings, active vs total params, FLOPs/token, KV/state memory per token, `sm_120` roofline fit).
   - Audit EVERY architectural equation and implementation detail for real bugs, subtle discrepancies (e.g., `config.json` vs `modeling_*.py`, causal mask leaks, RoPE/position bugs, norm/eps/dtype precision drift, initialization scaling, KV-cache bugs, training/instruct chat-template bugs, eval contamination/methodology caveats, `SOP-23` upstream PR opportunities).
   - Classify novelty honestly (`N0`/`N1`/`N2`, oracle type, scope) — do not guess from titles.
4. **Independent `$0` CPU Verification & Grand-Convergence Cross-Pollination (`Law 3` + `SOP-22`):**
   - Write an independent zero-shared-code `$0` CPU verification script under `$HOME/Projects/expedition/scratch/verify_lyra_arch.py` (pass `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s):
     (a) Exact integer (`int`/`fractions.Fraction`) parameter & memory & FLOP accounting matching `Lyra-326M` `config.json` + exact numerical stress tests of Lyra's core mechanism (conditioning, stability, gradient/jerk smoothness, PTQ4/E8 sensitivity, length extrapolation, determinism/ULP drift).
     (b) Direct controlled `$0` CPU comparison / fusion check against our verified Grand Convergence operators (`scratch/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md`, `scratch/GRAND_CONVERGENCE_FUSION.md`): `Depth-Jerk`, `Weaver` braided skip, `E₈/BW16+H64` lattice PTQ, `Cataglyphis S¹/T^k` `O(1)` ring, `Hodge-Curl+Snowflake` attention, `Boundary PostTrain-KN`, `DetReduce-Core` Fix A, and `Qwen4-35B-A3B` (`P428`).
     (c) `SOP-22` Forward-Unlock (`U-1..U-5`): identify exact compositional upgrades (what Lyra gives us, AND what our operators fix/upgrade in Lyra).
5. **Deliverable & Hygiene Gate:**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_LYRA_ARCH_EXCAVATION.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_LYRA_ARCH_EXCAVATION.md --safety-scan --include-host-hygiene` and verify `PASS` (`0` leaks, `0` host paths, `PYCACHE=0`).
   - Print `sha256sum` of report & script.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) + `swarm_wait(since=<latest_seq>)` in the same response.
