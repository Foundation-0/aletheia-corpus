# Scout Brief: `scout-w29-ml-ink` — Wave-29 Excavation (`MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold`, `pCwOrM/fractal-neural-synthesis` Delta, `https://tsotchke.net/`)

## 0. Strict Rules & Context Hygiene
- **STRICTLY READ-ONLY CPU SCOUT:** ZERO GPU, ZERO PyTorch weight loading, ZERO edits to shared cartography ledgers (`VALUE_CAPTURE_LEDGER.json`, `UNIFIED_OPERATOR_ATLAS.md`, `AUDIT_LOG.md`, `frontier_portals.md`, `epistemic_rag.sqlite`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **Public Boundary (`SOP-9/10/18`):** Verify `isPrivate == false` on EVERY GitHub repo before inspecting/citing. ZERO CAPTCHA/paywall bypasses (if `tsotchke.net` or any outbound link hits a CAPTCHA/403/bot-wall, stop on that URL and record it honestly!).
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `$HOME`/relative paths only — ZERO `unix_home_path` leaks!).

## 1. Targets to Excavate Deeply (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-16`, `SOP-22`)
1. **`https://github.com/MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold` (HIGHEST PRIORITY FOR `Silqing` / `SiliStack`!):**
   - Verify `isPrivate == false`, inspect `main` HEAD SHA, license, ALL non-`main` branches & open PRs (`SOP-9`), and ALL public repos in `MiaAI-Lab` + symmetric Hugging Face org/author check (`SOP-10/18`).
   - Read actual source/kernel/math files (NOT just README!): extract the exact mathematical/systems operator behind **TensorFold** for Inkling-2-Mini (tensor folding / KV/weight packing / activation layout / Triton or CUDA or FP4/FP8/SM121 DGX Spark tricks / LoRA or recurrent/looped layers / measured tok/s & accuracy claims).
   - Separate DGX Spark (`sm_121` / Grace Blackwell unified memory) hardware-specific mechanics from exact algebraic/memory-layout operators that transfer to our RTX 3080 `sm_86` `Silqing-2.0`/`Silqing-3.0` & `SiliQuant`/`SiliKernels`/`Weft` stack (explicit Law-5 transfers vs obstructions `⧇`)!
2. **`https://github.com/pCwOrM/fractal-neural-synthesis` DELTA (`demos/linkedin_community_benchmarks` + `figures`):**
   - Check our prior coverage (`rg -n "fractal-neural-synthesis|pCwOrM" "$HOME/Projects/expedition/cartography/frontier_portals.md"` bounded!) and diff against live `HEAD`!
   - Inspect ALL new commits, `demos/linkedin_community_benchmarks/` (actual benchmark code, datasets, metrics, baselines, reproducibility!), `figures/` (manifest/captions/scripts generating them), non-`main` branches, open PRs, and any new public repos under `pCwOrM` (+ symmetric HF check).
   - Apply Law 2 Steelman + Law 4 honest scope accounting (`N0`/`N1`/`N2`, check for benchmark apples-to-oranges or genuine operator wins).
3. **`https://tsotchke.net/` (+ Nested Outbound Links `depth 1 -> 2` + Author Portfolio):**
   - Fetch public HTML/RSS/sitemap/posts cleanly (`curl -fsSL` or `search_web` — ZERO CAPTCHA bypass; report any blocked pages honestly).
   - Extract key research articles/projects/outbound links (`depth 1 -> 2`, cycle-safe), enumerate `tsotchke`'s public GitHub + Hugging Face portfolios (`isPrivate == false` verified), and distill concrete technical operators (Law-5 domain-stripped!).

## 2. Mandatory Turn-0 Interposition & Forward-Unlock Ranking
1. Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Wave-29 ML TensorFold Fractal Tsotchke" --text "<domain-stripped primitives>" --json` (`SOP-19`, across ALL 7 pillars + `SOP-16` `Bayt al-Ḥikma` heritage check, Law 5 `OWN_TERMS_FIRST`).
2. Score top `U-1..U-5` Stage-1 falsifiable experiments (`EXP-Q115a..e`) via pure-$\mathbb{Q}$ Smith `EV/cost` (`tools/forward_unlock_explorer._score_path_smith_pure_q`, `fractions.Fraction`, `0` floats, strictly monotonic order!) with concrete `< 10 min` kill gates (`KILL_IF`).

## 3. Deliverables & Verification
1. Write cycle-free link DAG JSON to `$HOME/Projects/expedition/scratch/WAVE29_ML_DAG.json` (verify Kahn topological sort `cycle_free_verified == true`).
2. Write comprehensive Law-4 excavation report to `$HOME/Projects/expedition/scratch/WAVE29_ML_TENSORFOLD_FRACTAL_TSOTCHKE.md`.
3. Verify BOTH files via `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <PATH> --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` leaks, `0` CRLF).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` summarizing TensorFold exact mechanism, `fractal-neural-synthesis` delta, `tsotchke.net` top findings, top `EXP-Q115*` ranked unlock, and both file SHA-256s) + `swarm_wait` in the same final turn.
