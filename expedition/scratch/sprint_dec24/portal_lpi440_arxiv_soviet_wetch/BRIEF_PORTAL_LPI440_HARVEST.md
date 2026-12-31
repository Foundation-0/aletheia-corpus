# Turn-0 Lossless Portal Excavation, Author-Graph & Bare-Operator Interposition Brief (`LPI-440`)

## Working Directory
- CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch`
- Create subdirectories: `raw_t0/`, `nested/`, `github_justinwetch/`, `interpose/`.

## Target Portals (4 URLs — Harvest ALL Losslessly!)
1. **Portal A (arXiv paper):** `https://arxiv.org/html/2601.06793v2` (if HTML 404s or truncates, also fetch `https://arxiv.org/abs/2601.06793v2` and PDF text via `pdftotext` if needed).
2. **Portal B (Historical AI essay):** `https://hiddensovietai.com/who-invented-alpha-perceptron-vs-lecun`
3. **Portal C (Kernel engineering writeup):** `https://www.justinwetch.com/blog/anthropic-kernel-challenge`
4. **Portal D (Author GitHub Portfolio — SOP-9 & SOP-10):** `https://github.com/justinwetch`
   - Enumerate ALL public repos (`isPrivate == false` via `gh api users/justinwetch/repos --paginate` or `gh repo list justinwetch --visibility public --limit 100 --json ...`).
   - For every high-signal public repo (especially any kernel/ML/math/compiler/benchmark repo), enumerate ALL non-`main` branches and ALL open PRs (`SOP-9`), inspect READMEs, license, and key source files!

## Mandatory Rules & Gates
1. **Public-Only / Zero CAPTCHA Bypass:** Use standard `curl -fsSL` / `gh api` only. If any page is gated by a CAPTCHA/anti-bot wall, record `BLOCKED_ANTIBOT` and stop on that URL — NEVER bypass.
2. **Lossless T^0 Coverage (`LPI-346`):**
   - Save raw fetched text/HTML for Portals A, B, C and raw JSON repo/branch/PR metadata for Portal D in `raw_t0/`.
   - Also check `$HOME/Projects/expedition/scripts/lossless_coverage_gate.py --help` and run `harvest` on the raw T^0 sources if applicable (record command + output).
3. **Nested-Link Excavation (`SOP-18`):**
   - Extract high-signal outbound links from Portals A, B, C (GitHub repos, arXiv papers, datasets, benchmarks, historical primary sources) to depth 1-2 (cycle-safe, max 12 high-signal links, save link DAG to `nested/LINK_DAG.json`).
   - Note any license / prior-art / code links.
4. **Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`):**
   - For EACH of Portals A, B, C, and D's top repos: strip marketing/domain labels (`Stage A`) down to **raw mathematical/algorithmic/hardware operators** (`Stage B`: exact data structures, schedule/packing/tiling/register-allocation/VLIW/SIMD primitives, recurrence/learning rules, proofs, complexity bounds).
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare operators>" --json` (NO `--rag-db` flag!) for each portal and save JSON outputs in `interpose/`.
   - Explicitly check **H4 routing tag** for each portal (does it touch ML/inference/kernels/RL -> route deep dive to `gpt-6.3-astra` / `mistral-5-0-flash`, ZERO Claude! Or is any portal 100% pure math/history -> `H4`-clean?).
   - For Portal B (`hiddensovietai.com`), also cross-check historical lineage rigorously (`OWN_TERMS_FIRST`, verify primary historical dates/authors/equations — Ivakhnenko/Lapa/Rosenblatt/Fukushima/LeCun/etc. — with zero mythologizing).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/PORTAL_LPI440_HARVEST.md` (`<= 120` lines) containing:
1. Executive table of all 4 portals (URL, HTTP status, title/authors/date, raw T^0 path + SHA-256, `H4` tag, bare-operator distillation, top RAG interposition hits from `portal_ingest_interpose.py`).
2. `github.com/justinwetch` full public repo + non-default branch + open PR inventory table (marking license and top technical highlights).
3. Nested link DAG summary (top outbound repos/papers/datasets discovered at depth 1-2).
4. Concrete Law-5 convergence & obstruction candidates (what exact operators transfer cleanly to our pillars — `SiliKernels`/`weft-loom`/`SphereMap`, `math0`/`quotient-lp`, `aletheia`, `bayt-al-hikma` — vs what is superficial/orthogonal), plus recommended next frontier strike(s) with falsifiable kill gates and routing (`gpt-6.3-astra` for kernel/ML/H4-restricted, `claude-opus-5-6` for pure math only).
5. `SHA256SUMS.txt` covering `PORTAL_LPI440_HARVEST.md` and all `raw_t0/*`, `nested/LINK_DAG.json`, and `interpose/*` files (`sha256sum -c SHA256SUMS.txt` exit `0`, zero `__pycache__`).
