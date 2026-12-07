# Worker Brief: `p242-math-eval-scout` — Wave-23 Math, Crypto, & Pretraining Eval Geometry Portal Excavation (`P242e..g`) + Full Cross-Pollination (`Moissanite-Labs` + `Foundation-0`)

## Mission & Strict Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
- **CPU-ONLY DEEP EXCAVATION.** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), NEVER invoke Claude, NEVER bypass any CAPTCHA/gate. Keep RAM `< 1.0 GiB` and worker context `< 300K` (`rg -n`, `<= 120L` slices, `gh ... 2>/dev/null`).
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere. Store any downloaded PDF/HTML strictly under `$HOME/.cache/p242-math-eval/` (NEVER put raw PDFs/images inside `expedition/`!).

## Three Target Portals (`P242e..g`) — Full-Text Excavation (`SOP-18`, Zero Titles-From-Memory!)
1. **`P242e` (`https://arxiv.org/html/2611.32063v1`):**
   - Fetch full HTML text (and abstract/equations/code links!), verify exact title, authors, theorems/algorithms, linked GitHub/HF repos (`SOP-18` depth `1 -> 2`!), and extract coordinate-free mathematical primitives (`Stage A -> Stage B`).
2. **`P242f` (`https://eprint.iacr.org/2026/3020.pdf`):**
   - Download public IACR ePrint PDF to `$HOME/.cache/p242-math-eval/iacr_2026_3020.pdf` and extract full text via `pdftotext` or Python `pypdf`/`fitz` (honest status report if unreachable).
   - Extract exact mathematical definitions, theorems, lattice/coding/cryptographic/algebraic bounds, complexity exponents, linked code repos, and exact-operator bridges (or Law-5 obstructions!) into **`SiliQuant`** (`A_16`, `Had.16.3`, `SECDED(72,64)`, `Murmur3-fmix32` IRIS), **`Foundation-0/math0`**, **`quotient-lp-bounds`**, **`incentre-lattices`**, **`point-charges`**, **`fractals`**, **`aletheia`**, and **`bayt-al-hikma`** (`SOP-16`)!
3. **`P242g` (`https://anpaure.github.io/pretraining-index/` + `https://pbs.twimg.com/media/HYKghg5XgAAJHLV?format=jpg&name=large` + PI's DCLM MCF-vs-Logprob Note):**
   - Fetch `https://anpaure.github.io/pretraining-index/` (AND inspect its backing GitHub repo `anpaure/pretraining-index` + `anpaure`'s public GitHub portfolio per `SOP-9`/`SOP-10` — verify `isPrivate == false`!).
   - Inspect the PI's exact methodological insight:
     > *"in pre-training eval land if you eval MMLU, you can look at either the accuracy or look at the logprob on the right answer, the latter being 'smoother' (and less subject to 'multi choice format' benchmaxing...). here it's kinda the reverse you want to approximate logprob with MCF question. might be interesting to correlate with the logprob on the right answer in your case, makes me think of this plot in the dclm paper, x axis being 'logprob on the entire answer' y axis is 'logprob on the letter of the right answer only'"*
   - Check the public image `HYKghg5XgAAJHLV` metadata/accessibility honestly (zero gate bypass; inspect with `read_file` if downloaded cleanly into `$HOME/.cache/p242-math-eval/`!) AND verify exact DCLM (DataComp-LM) MCF-letter-logprob vs full-answer-logprob methodology!
   - **Direct Mathematical & Engineering Transfer (`Moissanite-Labs` + `Foundation-0`):**
     - **`Foundation-0/aletheia` & `cave-expedition` (`CS-04` Substitution Shadow):** Formalize the exact divergence between **full-answer logprob** (`L_ans`) and **MCF single-letter logprob** (`L_MCF`) as a quantitative `CS-04` benchmaxing/format-overfitting detector (`R^2`, Spearman $\rho$, and calibration slope between `L_ans` & `L_MCF`)!
     - **`Moissanite-Labs/silitrain` (Zero-Backprop ES) & `siliquant` (`SiliQwen 2.0` / `SiliGemma` / `Silqing`):** Explain why smooth full-answer logprob vs discrete accuracy/MCF directly determines ES gradient-free SNR (connecting right back to `Track S190`'s Exp A Step-0 SNR!) AND propose a falsifiable experiment (`EXP-Q100`) testing **full-answer logprob vs MCF-letter logprob vs uniform token-weighted NLL** on our quantized flagships (`SiliQwen 2.0` vs `SiliQwen 1.0` vs Dense BF16) to detect any hidden format-collapse or quantization-induced MCF distortion!

## Mandatory Cross-Pollination (`Moissanite-Labs` + `Foundation-0` + `SOP-16`)
- Save recursive outbound link DAG (`depth 1 -> 2`, cycle-safe) to `$HOME/Projects/expedition/scratch/p242_math_eval_link_dag.json`.
- Produce `$HOME/Projects/expedition/scratch/PORTALS_P242_MATH_EVAL.md` with:
  1. Exact provenance, titles, authors, SHAs, licenses, and `N0`/`N1`/`N2` novelty tags.
  2. **Moissanite-Labs Cross-Pollination Matrix** (`SiliQuant`, `SiliTrain`, `SiliLoop`, `SiliQwen 2.0`, `SiliGemma`, `Silqing`, `SiliSphere`).
  3. **`Foundation-0` Cross-Pollination Matrix** (`math0`, `quotient-lp-bounds`, `incentre-lattices`, `point-charges`, `fractals`, `continuum`, `cave-expedition`, `aletheia`, and **`bayt-al-hikma`** `SOP-16`!).
  4. Top `2–3` ranked falsifiable experiments (`EXP-Q100a..c`, pure-$\mathbb{Q}$ Smith `EV/cost`, explicit kill gates!).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_P242_MATH_EVAL.md" --safety-scan --include-host-hygiene` -> `PASS (0 leaks)`! (Do NOT edit `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` directly to avoid write races with `p242-silicon-moe-scout`.)

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_P242_MATH_EVAL.md` + link DAG paths & SHA-256s, exact titles/core findings of `arXiv:2611.32063v1`, `IACR 2026/3020`, `pretraining-index`, top M-Labs & Foundation-0 transfers, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
