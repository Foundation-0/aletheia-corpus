# Staged Upstream Contribution Candidates — `Einsia/InsightPro` (GitHub & Hugging Face)

> **STATUS: STAGED ONLY — DO NOT POST AUTOMATICALLY.**
> Verified against public GitHub repo `Einsia/InsightPro` (`private: false`, commit `4dd79077d5bda7c8b88e2f15f1848ea10024d3f3`), public Hugging Face dataset `Einsia/InsightPro` (`private: false`, `gated: false`, commit `66e1382506c460f959f8cc75cfd41277f09de978`), public live API `https://insightpro-api.einsia.ai`, and `arXiv:2611.40962v1` (2026-12-01/02).
>
> **Deduplication Check (Open GitHub Issues #1–#5 by `rpinho`):**
> Existing open issues cover data defects in `papers.parquet` / `problems.parquet` (#1: 304 malformed arXiv IDs / CVF DOI suffixes; #2: mismatched title vs. arXiv/abstract; #3: truncated titles; #4: problems already solved by linked papers; #5: spaces inserted inside words). None of the 5 candidates below duplicate Issues #1–#5; Candidate 1 identifies and fixes the **code-level API/index root cause** behind Issue #1's live propagation.

---

## Candidate 1 (HIGH — Live-Verified API & Index Root Cause of Malformed arXiv IDs)

- **Target:** Hugging Face `Einsia/InsightPro` — `api/library_api_index.py:23-25` (used by `api/library_api.py:189` and `snapshot/api_index.db` builder).
- **Bug:**
  ```python
  def arxiv_id(value):
      match = re.search(r'(\d{4}\.\d{4,5}|[a-z][a-z.\-]+/\d{7})(?:v\d+)?', str(value or ''), re.I)
      return match.group(1).lower() if match else None
  ```
  1. `\d{4}\.\d{4,5}` does not validate the arXiv `YYMM` calendar format (`MM` in `01..12`, new-style IDs starting `0704`) and has no boundary against DOI prefixes (`10.\d{4,9}/...`).
  2. Consequently, 300 IEEE/CVF DOI page-number suffixes (e.g., `2021.00454` from `10.1109/ICCV48922.2021.00454`, `2020.00645` from `10.1109/CVPR42600.2020.00645`) pass `arxiv_id()` verbatim, get indexed into `idx.papers.arxiv`, and are served as valid arXiv matches by the live public API.
- **Live Verification (2026-12-02 UTC):**
  - `GET https://insightpro-api.einsia.ai/api/v1/papers/by-arxiv?id=2021.00454` → **`HTTP 200`**, `"ok": true`, returns `Score-Based Point Cloud Denoising` (ICCV 2021, month `21` impossible on arXiv).
  - `GET https://insightpro-api.einsia.ai/api/v1/papers/by-arxiv?id=2020.00645` → **`HTTP 200`**, `"ok": true`, returns `Hyperbolic Image Embeddings` (CVPR 2020, month `20` impossible on arXiv).
- **Proposed Fix:**
  Reject DOI strings (`10.\d{4,9}/`) and validate `YYMM` calendar bounds (`0704` onward, `MM` in `01..12`) with strict token boundaries:
  ```python
  _NEW_ARXIV = r'(?:07(?:0[4-9]|1[0-2])|(?:0[8-9]|[1-9]\d)(?:0[1-9]|1[0-2]))\.\d{4,5}'
  _OLD_ARXIV = r'[a-z][a-z.\-]+/\d{7}'

  def arxiv_id(value):
      text = str(value or '').strip()
      if not text or re.search(r'\b10\.\d{4,9}/', text):
          return None
      match = re.search(rf'(?<![A-Za-z0-9.])({_NEW_ARXIV}|{_OLD_ARXIV})(?:v\d+)?(?![A-Za-z0-9.])', text, re.I)
      return match.group(1).lower() if match else None
  ```
  Plus rebuild `snapshot/api_index.db` and add unit tests asserting `arxiv_id('2021.00454') is None` and `arxiv_id('10.1109/ICCV48922.2021.00454') is None`.

---

## Candidate 2 (HIGH — Benchmark Aggregation & Scale Discrepancy vs. Paper Specification)

- **Target:** GitHub `Einsia/InsightPro` — `benchmarks/shared/paper_report.py:29-59, 108-136` and `benchmarks/evaluate.py:82-92, 151-155`.
- **Verified Discrepancies vs. `arXiv:2611.40962v1`:**
  1. **Flat item-weighted mean vs. equal-weighted domain mean (§3.1, §3.3, Table 1):**
     - The paper specifies: *"For each judge and each metric, we first compute the mean score within each domain, then average these means equally over domains. The external IdeaScientist metrics use the same aggregation rule."*
     - In `benchmarks/shared/paper_report.py`, `reconstruction()` (L88–103) explicitly groups rows by `domain` and reports `domain_mean` beside `historical_target_mean`, whereas **`generation()` (L29–59) and `is_benchmark()` (L108–136) never group by `domain`**—they pool all scores across all 38 domains into a single flat list. When native failures are non-uniform across domains (e.g., Appendix B Table 8: `CycleResearcher` 155/190 and `IdeaScientist` 106/190 on `GLM-5.3-Flash`; `SciAgents` 12/190 and `ResearchAgent` 8/190 on `GPT-6 Astra`), flat `successful_mean` diverges from equal-weighted domain mean.
  2. **Missing 0–100 rescaling in `is_benchmark()` (Appendix C.5, Table 1/3/4):**
     - Appendix C.5 specifies mapping the 6 IS quality dimensions and IS literature novelty from `1–10` to `0–100` before reporting. Neither `benchmarks/run.py:185-188`, `benchmarks/shared/paper_report.py:125-133`, nor `benchmarks/evaluate.py:153-154` rescales the `1–10` scores (whereas `benchmarks/evaluate.py:80` explicitly applies `Interesting.score / 20` for Generation `N`).
  3. **`REPORT.md` policy mismatch (`benchmarks/evaluate.py:89`):**
     - `generation_report()` renders `full_mean` (which counts `confirmed_native_zero` as `0` and prints `pending` if any slot is missing), whereas Paper Table 1 & Appendix B.2 report averages over successfully generated ideas excluding native failures (`successful_mean`).
- **Proposed Fix:**
  Add `domain_mean` (equal-weighted mean of per-domain means) alongside item-weighted `successful_mean` / `full_mean` in both `paper_report.generation()` and `paper_report.is_benchmark()`, expose the exact `0–100` scaling formula used for Table 1 in `is_benchmark()` (with regression tests in `tests/test_paper_benchmarks.py`), and document which column (`domain_mean` vs. `full_mean`) corresponds to Table 1.

---

## Candidate 3 (MEDIUM — Release & Provenance Integrity Checks Bypassed Under `python3 -O`)

- **Target:** GitHub `Einsia/InsightPro` — `scripts/check_release.py:28-47`, `tools/web_search.py:89`, `system/runtime/multi.py:144,146`.
- **Bug:**
  - `scripts/check_release.py` (invoked by `.github/workflows/offline.yml` and `tests/test_release.py`) implements all 9 SHA-256 checksum, prompt-hash, context-hash, and manifest checks as bare `assert` statements (lines 28, 30, 31, 35, 37, 38, 40, 42, 47). Running `python3 -O scripts/check_release.py` (or setting `PYTHONOPTIMIZE=1`) strips every check and prints `{"ok": true, ...}` even when prompts, contexts, or release-manifest files are modified.
  - `tools/web_search.py:89` (`assert sha(text.encode()) == meta['source_text_sha256']`) skips reading-cache integrity verification under `-O`.
  - `system/runtime/multi.py:144,146` (`assert phase == 'respond'`, `assert discussion_receipt['session'] == session`) skips session-binding verification under `-O`.
- **Proposed Fix:**
  Replace bare `assert` integrity checks with explicit `if not (...): raise ValueError(...)` guards and add a `python3 -O` check in `tests/test_release.py`.

---

## Candidate 4 (MEDIUM — SSRF via Loopback/Private Hosts & Unvalidated Redirects in Standalone `tools/web_search.py`)

- **Target:** GitHub `Einsia/InsightPro` — `tools/web_search.py:45-58`.
- **Bug:**
  `tools/web_search.py` is documented as the standalone copy-paste tool for agent runs outside `bwrap`/`api_gate.py`. Its `download(url)` guard only checks:
  ```python
  if urlsplit(url).scheme != 'https' and not url.startswith(OPENALEX + '/'):
      raise ValueError('An HTTPS public source is required')
  ```
  1. It does not reject loopback (`localhost`, `127.0.0.0/8`, `::1`), RFC1918 private, or link-local/cloud-metadata (`169.254.169.254`) addresses over `https://`.
  2. Default `urllib.request.urlopen()` follows `301/302/307/308` redirects automatically without re-checking the redirect destination's scheme or resolved IP, permitting an `https://` redirect to `http://127.0.0.1:...` or `http://169.254.169.254/...`.
- **Proposed Fix:**
  Resolve hostnames via `socket.getaddrinfo`, reject any non-global IP (`ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_multicast or ip.is_reserved or ip.is_unspecified`), and install a custom `HTTPRedirectHandler` that re-validates scheme (`https` only) and resolved IPs on every hop.

---

## Candidate 5 (LOW — Missing Repository License on GitHub & Omission of `DeepSeek-V4.1-Flash-1017` from Paper Tables 4 & 8)

- **Target:**
  1. GitHub `Einsia/InsightPro` root (`license: null` in GitHub API).
  2. `arXiv:2611.40962v1` Section 4.5 Table 4 and Appendix B Table 8.
- **Verified Facts:**
  1. While `THIRD_PARTY.md` and `system/baselines/*/upstream-notices/` preserve upstream licenses for CoI (Apache-2.0), IdeaScientist (CC-BY-NC-4.0), and offline baselines, Einsia's own original code (`system/`, `benchmarks/`, `tools/`, `scripts/`) has no root `LICENSE` file (unlike sibling Einsia repositories such as `AI4AI-Bench`, `Frontier3D`, `ProgramBench-Pro`, and `RoboUniverse-10K` under Apache-2.0/MIT). (Note: the HF dataset card already transparently acknowledges *"A dataset-wide reuse license has not yet been specified."*)
  2. Paper Table 1 evaluates **5** generation models (`GPT-6 Astra`, `Qwen3.8-27B`, `DeepSeek-V4.1-Flash-1017`, `GLM-5.3-Flash`, `Qwen3.8-Flash-Next`), whereas Table 4 (Raw-paper RAG ablation) and Appendix Table 8 (Native failures per method and generation model) report only **4** models, omitting `DeepSeek-V4.1-Flash-1017` without a footnote explaining the missing column/block.
- **Proposed Action:**
  Add a root `LICENSE` clarifying reuse terms for InsightPro's original scripts/harness (while preserving `THIRD_PARTY.md` exclusions for bundled baselines and third-party paper texts), and add the `DeepSeek-V4.1-Flash-1017` native-failure counts (Table 8) and RAG ablation row or footnote (Table 4) in v2 of the manuscript.
