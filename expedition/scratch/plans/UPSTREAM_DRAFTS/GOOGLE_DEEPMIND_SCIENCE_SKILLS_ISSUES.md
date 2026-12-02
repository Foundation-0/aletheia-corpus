# Staged Upstream Issue Drafts for `google-deepmind/science-skills` (DISK ONLY — DO NOT AUTO-POST!)

> **HOLD FOR EXPLICIT USER REVIEW:** Per repository hygiene policy, these drafts are staged **strictly on disk** and have **NOT** been posted to `google-deepmind/science-skills`.  
> **Target Repository:** `https://github.com/google-deepmind/science-skills` (`Apache-2.0` + `CC-BY-4.0`, pinned commit `370f8f33e5bb27dffe8289ea9bdec436686613ce`, tag `v1.4.0`).  
> **Upstream Contribution Policy:** Per `CONTRIBUTING.md`, external pull requests are disabled (`HTTP 404`) and the maintainers request **GitHub Issues** for script bugs, security issues, API breakages, and documentation drift. All 6 defects below were verified directly against the pinned source tree and are distinct from existing open issues `#13`, `#15`, and `#16`.

---

## Draft Issue 1 (Security): `mmseqs2_search.py` tarball extraction omits symlink/hardlink checks (TarSlip)

**Suggested Title:** `Security: mmseqs2_search.py tarball extraction lacks symlink/hardlink checks (TarSlip)`

**Body:**
In `skills/protein_sequence_similarity_search/scripts/mmseqs2_search.py` (lines 256–260, commit `370f8f33e5bb27dffe8289ea9bdec436686613ce`), remote `.tar.gz` results downloaded from the ColabFold/MMseqs2 server are extracted after checking only path prefixes:

```python
if member.name.startswith("/") or ".." in member.name:
```

This guard does not reject symbolic links (`member.issym()`) or hard links (`member.islnk()`) inside the archive, nor does it pass Python 3.12+'s safe `filter="data"` argument to `tar.extractall(...)`. A crafted or compromised remote archive containing a relative symlink pointing outside the extraction directory followed by a regular file through that symlink can write files outside the target directory (classic TarSlip symlink traversal).

**Suggested Fix:**
- Reject any archive member where `member.issym() or member.islnk() or member.isdev()` (or check `not (member.isfile() or member.isdir())`), AND verify `os.path.realpath` containment after resolving the destination path.
- On Python 3.12+, additionally pass `filter="data"` to `tar.extractall(...)`.

---

## Draft Issue 2 (Bug): `download_paper.py` and `download_paper_source.py` exit with code `0` on HTTP 404

**Suggested Title:** `Bug: literature_search_arxiv download scripts return exit code 0 on HTTP 404`

**Body:**
In `skills/literature_search_arxiv/scripts/download_paper.py` (lines 98–112) and `skills/literature_search_arxiv/scripts/download_paper_source.py` (lines 85–93) at commit `370f8f33e5bb27dffe8289ea9bdec436686613ce`, `HttpError` `404` responses are caught, logged to `stderr`, and then the function returns normally with process exit status `0`.

This breaks automated callers/agents checking exit status (`$? == 0`) to confirm download success, and contradicts `skills/workflow_skill_creator/SKILL.md` Rule 3 (*"Exit with code 1 on errors"*).

**Suggested Fix:**
- Call `sys.exit(1)` (or return a non-zero exit code from `main()`) on HTTP `404` and other unrecoverable HTTP/network download failures.

---

## Draft Issue 3 (Bug — extends `#13`): `search_arxiv.py` emits empty stdout on 0 hits and uses plaintext `http://`

**Suggested Title:** `Bug: search_arxiv.py prints empty stdout (invalid JSON) on 0 hits and uses plaintext http://`

**Body:**
Related to `#13` (which notes that `search_arxiv.py` emits multiple concatenated JSON objects inside the `for entry` loop), inspecting `skills/literature_search_arxiv/scripts/search_arxiv.py` at commit `370f8f33e5bb27dffe8289ea9bdec436686613ce` reveals two additional distinct defects:

1. **Empty stdout (invalid JSON) on zero results (lines 149–158):** When an arXiv query returns `0` entries, the script emits nothing to `stdout` instead of a valid JSON object (e.g., `{"status": "success", "results_count": 0, "papers": []}`), causing downstream `json.loads()` callers to crash.
2. **Plaintext HTTP endpoint (line 37):** `search_arxiv.py` queries `http://export.arxiv.org/api/query?` over unencrypted HTTP, unlike sibling script `download_paper_source.py` (line 34), which uses `https://`.

**Suggested Fix:**
- Collect all parsed entries into a list and emit a single valid JSON object once after the loop (resolving both `#13` and the 0-hit empty-stdout bug).
- Switch line 37 to `https://export.arxiv.org/api/query?`.

---

## Draft Issue 4 (Bug): `europepmc_api.py` sends a broken 404 GitHub URL in the HTTP `referer` header

**Suggested Title:** `Bug: europepmc_api.py sends broken 404 URL in HTTP referer header`

**Body:**
In `skills/literature_search_europepmc/scripts/europepmc_api.py` (lines 47 and 52, commit `370f8f33e5bb27dffe8289ea9bdec436686613ce`), the HTTP `referer` header is set to:

`https://github.com/google-deepmind/science-skills/tree/main/literature-search-europepmc`

That URL returns HTTP `404` because it omits the `skills/` directory prefix and uses hyphens instead of underscores. The live skill path in this repository is:

`https://github.com/google-deepmind/science-skills/tree/main/skills/literature_search_europepmc`

**Suggested Fix:**
- Update the `referer` header URL on lines 47 and 52 to `https://github.com/google-deepmind/science-skills/tree/main/skills/literature_search_europepmc`.

---

## Draft Issue 5 (Docs/Template Drift): `cli_script_template.py` diverges from `workflow_skill_creator/SKILL.md`

**Suggested Title:** `Docs/Bug: workflow_skill_creator cli_script_template.py diverges from SKILL.md requirements`

**Body:**
Comparing `skills/workflow_skill_creator/SKILL.md` against `skills/workflow_skill_creator/references/cli_script_template.py` at commit `370f8f33e5bb27dffe8289ea9bdec436686613ce` shows three concrete mismatches:

1. **Missing PEP 723 inline script metadata:** `SKILL.md` (line 139) specifies standalone execution via `uv run`, yet `cli_script_template.py` lacks a `# /// script` header declaring its dependencies.
2. **In-process-only rate limiting:** `SKILL.md` (line 144) mandates cross-process file-lock rate limiting so parallel agent invocations respect upstream API limits, whereas `cli_script_template.py` implements only an in-process `self.last_request_time` timestamp.
3. **Missing parent-directory creation in `write_output` (line 151):** Writing to `--output nested/dir/out.json` raises `FileNotFoundError` when `nested/dir` does not already exist (no `os.makedirs(parent, exist_ok=True)` guard).

**Suggested Fix:**
- Add a PEP 723 `# /// script` header block, switch the rate limiter to a cross-process file lock (e.g., `fcntl`/`msvcrt` or `polite-http`), and guard `write_output` with `parent = os.path.dirname(path); if parent: os.makedirs(parent, exist_ok=True)`.

---

## Draft Issue 6 (Portability & License Metadata): AlphaGenome `uv run` CWD dependence, `predictingthepast` `makedirs` edge case, and `SKILL_LICENSES.md` omissions

**Suggested Title:** `Bug/Docs: AlphaGenome uv run CWD failure, predictingthepast makedirs guard, and missing entries in SKILL_LICENSES.md`

**Body:**
Auditing all 40 skills at commit `370f8f33e5bb27dffe8289ea9bdec436686613ce` surfaced three small portability/packaging gaps:

1. **AlphaGenome CWD portability:** `skills/alphagenome_atlas_website_links` and `skills/alphagenome_variant_impact_score` depend on a skill-local `pyproject.toml` without `--project` flags or PEP 723 `# /// script` metadata, so invoking `uv run path/to/skills/alphagenome_.../scripts/...` from any working directory outside the skill directory fails with `ModuleNotFoundError`.
2. **Unguarded `os.makedirs(dest_dir, exist_ok=True)` in `predictingthepast`:** `skills/predictingthepast/scripts/run_inference.py` (line 335) calls `os.makedirs(dest_dir, exist_ok=True)` without checking `if dest_dir:`, raising `FileNotFoundError: [Errno 2] No such file or directory: ''` when passed a bare output filename in the current directory (same empty-dirname class as `#16`).
3. **Omissions in `SKILL_LICENSES.md`:** `SKILL_LICENSES.md` omits `predictingthepast`, `alphagenome_atlas_website_links`, and `alphagenome_variant_impact_score`, all of which interact with external services/data.

**Suggested Fix:**
- Add PEP 723 `# /// script` blocks (or explicit `--project` invocation instructions) to the two AlphaGenome skills; guard line 335 of `predictingthepast/scripts/run_inference.py` with `if dest_dir:`; and add the three missing skill entries to `SKILL_LICENSES.md`.
