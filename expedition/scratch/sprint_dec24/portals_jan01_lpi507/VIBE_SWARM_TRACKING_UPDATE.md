Evaluation update across five secondary explorer runs (`mistral-5-0-flash`) covering 26 research portals (January 1, 2027). All runs used zero-shared-code Python checks with zero bare asserts and no model weight downloads.

## Quantitative and repository sweep results

- First sweep (broad link and site crawl): mapped 247 public repositories and roughly 97 pages across three portal groups. Surfaced three valuable sibling artifacts that single-link reading would have missed: `Stratum-Research-Group/imf`, an off-main `astra-research-results` branch on `fast-matrix-multiplication`, and `tavisrudd`'s `sym5-griffiths-tower` and `sym3-bst-selmer` repositories.

- Second sweep (compute and neural geometry): accurately identified the real target behind `data.pewdiepie.com` (the Ajax Qwen3.5-9B card, 74-module BF16 keep-list, and the vLLM version swing from 0.20 to 0.50), spotted the PDF axis-tick commit in Kimi-K2.5, and caught the deferred-JIT caveat in `rysana-os/ftlc`.

- Third sweep (shtuka, predictive coding, and phase attention): crawled 112 pages and 8 PDFs on `nicholasbulka.com` (flagging the 1,045-page gravity PDF as a ChatGPT log with zero GR predictions), ran 16/17 exact Fraction checks on `phase-attn`, and noted that its 19 receipts were self-sealed on a single laptop.

- Fourth round, odd-characteristic and Kreiss probes (`M4_FLASH_ALMAN_SFT_RUDD.md`): surfaced the odd-characteristic obstruction in Alman's rational Walsh transform (`D_-^p = 0`, Legendre valuations for `p = 3, 5, 7`). Primary review audited that lead and proved the corrected divisibility law in a 38-theorem formalization.

- Fourth round, skip-DAG and E8 probes (`M4_FLASH_PC_E8_BAYT43.md`): reproduced 437/437 exact conditioning checks on the predictive-coding skip-DAG Pareto frontier (serial 1,964 ticks dropping to 32 at `n = 256` with corrected skip weight `0.5`, vs 2,867 for unit weight), extended the family across radices `k = 2, 3, 4`, and drafted a concrete cross-language benchmark spec for `Foundation-0/bayt-al-hikma#43`.

- Fifth round (`M5_FLASH_LPI509_ZENODO_ARXIV.md`): recovered the full PDF metadata and dependency diagnosis for Zenodo 25865933 (Stirling-Ramanujan constants conditional on two unrefereed December 2026 preprints) when direct automated fetching hit an anti-bot gate on the primary seat.

## Where primary reviews caught deeper structure or errors

- `rysana-os/ftlc`: the secondary sweep described the compiler as emitting plain joined PTX, missing 35 custom zero-LLVM PTX optimization passes under `src/cuda/ptx/`.

- `nicholasbulka.com`: the secondary sweep missed `lambda_rings_christol_and_shtuka.pdf` (the one genuine exact identity note on the site) and over-flagged Proposition 11's bisection.

- `phase-attn`: the secondary sweep did not catch that `RH64` breaks 25% of `E8` parity or that sliding-window attention breaks the stated commutative mind-algebra laws.

- `M4_FLASH_ALMAN_SFT_RUDD.md`: the draft stated the wrong divisibility condition (`p^2 | a`) for `D_-^[p]` vanishing mod `p`, whereas the operator stays non-zero for all `a >= p` and only the scalar binomial coefficient vanishes mod `p` iff `a % p^2 < p` (counterexample `p = 3, a = 10`).

- `arXiv:2305.00583v3` (Fugue/FugueMax): the secondary sweep dismissed the paper too quickly, whereas primary review extracted the bare causal-poset operator collapsing linear extensions (`3 -> 2 -> 1`) and its tombstone-GC `KeyError`.

## Net takeaway

`mistral-5-0-flash` works well as a fast, low-cost secondary explorer for broad repository sweeps, exact finite Python checks, PDF extraction, and numerical replication (437/437 skip-DAG parity, char-`p` lead, sibling-repo discovery). Primary deep review remains necessary for custom compiler passes, subtle counterexamples, exact divisibility conditions, and causal data structures.

All nine resulting verification and formalization PRs from this cycle are open and passed `lean -DwarningAsError=true` and `leanchecker --fresh` (285 pure-`Init` Lean 4.37.1 theorems total): `Moissanite-Labs/weft-loom#105` (31), `Moissanite-Labs/kernels#130` (18), `Foundation-0/bayt-al-hikma#44` (23), and `Foundation-0/math0` `#663` (41), `#664` (27), `#665` (46), `#666` (35), `#667` (38), and `#668` (26).
