# Exhaustive Law-4 Literature Sweep: Erdos Odd-Girth >= 7 Bipartization Conjecture (`D_2(G) <= N^2 / 49`) & C_5-Density Threshold (`#C_5 <= N^5/60000 => D_2 <= N^2/25`)

We need a **decisive, exhaustive Law-4 prior-art audit** before claiming priority on TWO theorems:
- **Theorem A:** Every finite graph `G` on `N` vertices of odd girth `>= 7` (i.e., `{C_3, C_5}`-free) satisfies `D_2(G) <= N^2 / 49` (every edge density, sharp for balanced `C_7` blow-ups). This is literally the `k = 3` case of **Erdos (1986) Conjecture 14.12** ("every graph on `(2k+1)n` vertices of odd girth `>= 2k+1` can be made bipartite by deleting at most `n^2` edges", cited on `erdosproblems.com/23` and in `arXiv:1306.5167`).
- **Theorem B:** Every finite triangle-free graph `G` on `N` vertices with `#C_5(G) <= N^5 / 60000` satisfies `D_2(G) <= N^2 / 25` (every edge density).

## Mandatory Verification Targets (15-20 focused searches + arXiv API / PDF fetches, finish in <= 200s):
1. **Check ALL papers citing EFPS 1988, Erdos 1986 ("Two problems in extremal graph theory"), Erdos-Gyori-Simonovits 1992 ("How many edges should be deleted to make a triangle-free graph bipartite?"), and Balogh-Clemen-Lidicky 2021 (`arXiv:2103.14179`)** for ANY mention of:
   - `odd girth >= 7` / `odd girth 7` / `odd girth at least 7` / `girth >= 7` + `bipartite` / `bipartization` / `max-cut` / `MaxCut`
   - `C_5-free` / `{C_3, C_5}-free` / `pentagon-free` + `bipartite` / `max-cut` / `n^2/49` / `1/49`
   - `C_7` blow-up + `bipartite` / `max-cut` / `n^2/49`
   - General `2k+1` / `(2k+1)^2` Erdos odd-girth bipartization conjecture!
2. **Check specific extremal graph theory / flag-algebra authors** who work on Erdos #23 / Max-Cut / odd girth:
   - **Balogh, Clemen, Lidicky** (any follow-up 2021-2026 papers after `2103.14179`)
   - **Lidicky, Pfender** / **Grzesik, Janzer, Nagy** / **Pikhurko** / **Norin** / **Sudakov** / **Fox, Himwich, Mani** (`2102.10220`) / **Furedi** / **Gyori, Simonovits** (`1992`) / **Balla, Janzer, Sudakov** / **Raty, Sudakov, Tomon** / **Wu, Yepremyan** / **Glock, Janzer, Joos** / **Kral, Volec** / **Liu, Ma, Wu** / **Zeng, Hou**!
3. **Check `erdosproblems.com/23` AND recent 2025-2026 forum/blog/arXiv updates** (search `"erdosproblems" "23"` and `"odd girth" "bipartite" "49"` and `"bipartite" "1/49"` and `"max-cut" "odd girth" "7"` and `"C_5-free" "max cut"` and `"C_5-free" "bipartite"`).
4. **Check `arXiv:2203.15764`** ("10 Problems for Partitions of Triangle-free Graphs" — fetch PDF/HTML properly!) and **Erdos-Gyori-Simonovits 1992** (check exact theorem statements via web/scholar/arXiv citations).
5. **Check if any Max-Cut lower bound for `{C_3, C_5}`-free graphs** (like `MaxCut >= m/2 + ...`, e.g. Shearer, Alon, Carlson-Kolla-Li-Trevisan, Balla-Janzer-Sudakov, Glock-Janzer-Sudakov) implies `D_2(G) <= N^2/49` (NOTE: `MaxCut >= (1/2 + c) m` only gives `D_2 <= (1/2 - c) m`; check whether ANY known theorem bounds `D_2` by `N^2/49` or better!).
6. **Check Theorem B (`#C_5` threshold -> `D_2 <= N^2/25`):** search `"five-cycles" "bipartite" "25"`, `"C_5" "bipartite" "n^2/25"`, `"pentagons" "bipartite" "25"`, `"C_5" "max cut" "triangle-free"`.

## Deliverables (write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/`):
1. `ODD_GIRTH7_EXHAUSTIVE_SUMMARY.md` (<= 35 lines): final Law-4 classification (`N0` / `N1` / `N2_OPEN_CONJECTURE_SOLVED`) for Theorem A and Theorem B, listing EVERY single paper checked and the exact best previously known bound for odd-girth `>= 7` `D_2(G)`.
2. `ODD_GIRTH7_EXHAUSTIVE_FULL.md`: full log of every query run, every paper checked, exact quotes, and any remaining unchecked sources.

Use plain ASCII punctuation (no em dashes or en dashes).
