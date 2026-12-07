# Worker Brief: `p243-math-colony-scout` — Wave-23b Portals (`P243a..e`: `finite_response.pdf`, Zenodo `24620019` & `24417767`, `colony.technology`, & Petersen Snark `P(G,t)` / `n = 7349018265530947712856`) Cross-Pollination (`Moissanite-Labs` + `Foundation-0`)

## Mission & Strict Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
- **CPU-ONLY DEEP EXCAVATION & EXACT PURE-$\mathbb{Z}/\mathbb{Q}$ MATHEMATICAL ANALYSIS.**
- **NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), NEVER invoke Claude, NEVER bypass any CAPTCHA/gate.** Keep RAM `< 1.0 GiB` and worker context `< 300K` (`rg -n`, `<= 120L` slices, `gh ... 2>/dev/null`).
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere. Cache downloaded PDFs/HTML strictly under `$HOME/.cache/p243-math-colony/` (NEVER put raw PDFs inside `expedition/`!).

## Five Target Portals (`P243a..e`) — Full-Text & Recursive Link Excavation (`SOP-18`)
1. **`P243a` (`https://akilansank.com/finite_response.pdf`):**
   - Download PDF cleanly to `$HOME/.cache/p243-math-colony/finite_response.pdf` (also check `https://akilansank.com/` root/author links per `SOP-10`/`SOP-18`!) and extract full text (`pdftotext`/`pypdf`). Extract exact title, authors, theorems, definitions, linked GitHub/code repos, and raw mathematical operators (`Stage A -> Stage B`).
2. **`P243b` (`https://zenodo.org/records/24620019`) & `P243c` (`https://zenodo.org/records/24417767`):**
   - Query Zenodo public REST API (`https://zenodo.org/api/records/24620019` and `https://zenodo.org/api/records/24417767` — clean JSON metadata + direct public file links!) and inspect full text / PDFs / code / datasets attached to BOTH records + author portfolios (`SOP-10`/`SOP-18`, zero gate bypass; report honestly if any record is private/unavailable!).
3. **`P243d` (`https://colony.technology/`):**
   - Fetch full HTML + outbound links (`depth 1 -> 2`: docs, whitepapers, GitHub org repos verified `isPrivate == false`, HF repos if any!) cleanly (zero CAPTCHA bypass). Strip marketing language strictly (`Law 5` `OWN_TERMS_FIRST`) down to exact distributed/consensus/hardware/agentic/systems primitives!
4. **`P243e` (Exact Combinatorial & LP-Gap Puzzle Given by PI):**
   ```
   n = 7349018265530947712856
   P(G, t) = t(t-1)(t-2)(t^7 - 12t^6 + 67t^5 - 230t^4 + 529t^3 - 814t^2 + 775t - 352)
   χ′_f(G) = 3 < 4 = χ′(G)
   ```
   - Run a **100% pure-$\mathbb{Z}/\mathbb{Q}$ (`0`-float!) exact Python verification**:
     a. Verify $P(G, t)$ is exact match to the **Petersen graph $P_{10}$** chromatic polynomial (compute $P(P_{10}, t)$ directly from scratch via deletion-contraction / independent-set partition on the explicit 10-vertex, 15-edge Petersen adjacency matrix — ZERO hardcoded polynomial matching!).
     b. Verify $\chi'_f(P_{10}) = 3 < 4 = \chi'(P_{10})$ directly via exact matching polytope LP (`Fraction` dual Farkas certificate proving $\chi'_f = 3$ via 5-fold fractional cover + exhaustive exact backtracking proving NO 3-edge-coloring exists, so $\chi' = 4$!).
     c. **Decode `n = 7349018265530947712856` mathematically:**
        - Test if $P(P_{10}, k) == n$ for an integer $k$ (compute `round(n**(1/10))` neighborhood exactly in `int`!).
        - Check `n` factorization, binary/hex representation, UTF-8/ASCII bytes, `2^k` neighbors, number of $k$-colorings, Petersen snark / Cayley / Tutte evaluations, AND check whether `n` appears in `P243a..d` (`finite_response.pdf`, Zenodo `24620019` / `24417767`, `colony.technology`)!
     d. **Exact Cross-Pollination (`Foundation-0` + `Moissanite-Labs`):**
        - **`Foundation-0/quotient-lp-bounds`** (`1-cochain Farkas peeling` / matching-polytope LP vs IP integrality gap `4/3` — direct exact benchmark & `EXP-Q96` synergy!).
        - **`Foundation-0/math0`** & **`incentre-lattices`** & **`continuum`** (snark / odd-cycle `Z_2` frustration / non-3-edge-colorable cubic obstruction — direct link to signed-graph frustration, `Silqing` Kirchhoff routing, and `SiliQuant` discrete lattice rounding integrality gap!).
        - **`Foundation-0/bayt-al-hikma`** (`SOP-16` heritage exact check — honest transfer or `EXACT_LAW5_OBSTRUCTION`!).

## Deliverables & Verification
- Save recursive outbound link DAG (`depth 1 -> 2`, cycle-safe) to `$HOME/Projects/expedition/scratch/p243_math_colony_link_dag.json`.
- Produce `$HOME/Projects/expedition/scratch/PORTALS_P243_MATH_COLONY.md` containing:
  1. Exact provenance, titles, authors, SHAs/DOIs, licenses, `N0`/`N1`/`N2` tags for ALL `P243a..e`.
  2. Exact pure-$\mathbb{Z}/\mathbb{Q}$ proof receipt for `P(P_10, t)`, `χ'_f(P_10) = 3 < 4 = χ'(P_10)`, and the exact decoding of `n = 7349018265530947712856`!
  3. **Symbiotic Cross-Pollination Matrix:** Both **Moissanite-Labs** (`SiliQuant`, `SiliLoop`, `SiliTrain`, `SiliKernels`, `HoloSphere`, `OptiFab`) AND **`Foundation-0`** (`cave-expedition`, `continuum`, `math0`, `quotient-lp-bounds`, `incentre-lattices`, `point-charges`, `fractals`, `bayt-al-hikma`, `aletheia`) with exact operators OR explicit Law-5 obstructions!
  4. Top `2–3` ranked falsifiable experiments (`EXP-Q101a..c`, pure-$\mathbb{Q}$ Smith `EV/cost`, explicit kill gates!).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_P243_MATH_COLONY.md" --safety-scan --include-host-hygiene` -> **`PASS (0 leaks)`**! (Do NOT edit `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` directly to avoid write races with `p242-*` scouts.)

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_P243_MATH_COLONY.md` + link DAG paths & SHA-256s, exact titles of `P243a..d`, exact decoding of `n = 7349018265530947712856` & Petersen proof, top M-Labs & Foundation-0 convergences, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
