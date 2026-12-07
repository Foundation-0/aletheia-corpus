# AUDIT-AL-CI-LEAN4: Independent Clean-Room Security & Supply-Chain Sign-Off of `publish/aletheia-ci-lean4-setup/` (`04a606ef`)

- **Auditor:** `peer-weaver` (independent non-author; strictly read-only on target repo; zero GitHub writes; isolated `0o700` scratch snap deleted post-run)
- **Date (UTC):** `2026-11-24`
- **Target:** `publish/aletheia-ci-lean4-setup/` (`Foundation-0/aletheia`, branch `ci/install-lean4-v436-in-evidence-tracks`, `HEAD = 04a606ef4283dbe5f3856acc912ae7242a91a130`, `.github/workflows/aletheia-ci.yml` `+34/-1`)
- **Verdict:** **`VERIFIED`** — `0` CRITICAL, `0` HIGH, `0` MEDIUM, `0` LOW defects. Both upstream supply-chain pins (`leanprover/lean4` `v4.36.0` `lean-4.36.0-linux.tar.zst` size & SHA-256 + `actions/cache@v4.3.0` 40-char commit SHA) match live GitHub API metadata byte-for-byte; zero CodeQL/`CYA-GAP`/shell injection hazards exist; triple `safety-scan` & `audit-check` pass with `0` findings; `tests/run_all.py` passes `168/168 OK ×3`; and `git merge-tree --write-tree` passes `20/20 RC = 0` against `origin/main` and all `19` open `aletheia` PRs.

---

## 1. Git Identity, Scope & File Hygiene (`100.0%` PASS)

- **Branch & Commit:** `ci/install-lean4-v436-in-evidence-tracks`, `HEAD = 04a606ef4283dbe5f3856acc912ae7242a91a130`, `PARENT = e750006f6bd81f61718eb6195c7ef788f857fef8` (`origin/main`), `TREE = 375e5b3327ca81f1263873200e27892de694a633` (`COMMITS_AHEAD = 1`, `DCO = 1/1`, `DIRTY = 0`, `REPO_PYC = 0`).
- **Strictly Minimal Diff (`1` file changed, `+34/-1`):**
  - `.github/workflows/aletheia-ci.yml`: `168` L, `6,972` B, `pure_ascii = True`, `crlf = False`, SHA-256 `9090506361292fe94790cbb6b2addb8fd134b922a197839b2895e2a125bcba26`.
  - `yaml.safe_load` parsed cleanly; `bash -n` returned `RC = 0` (`err = ''`) across all `3` `evidence-tracks` `run:` blocks.

---

## 2. Independent Supply-Chain & SHA Pin Verification (`100.0%` Exact Match)

Verified directly via read-only `gh api` against upstream GitHub releases & refs:

1. **Lean `4.36.0` Release Asset (`gh api repos/leanprover/lean4/releases/tags/v4.36.0`):**
   - Asset: `lean-4.36.0-linux.tar.zst`
   - Upstream size: **`607,649,028` B** (exact match)
   - Upstream digest: **`sha256:2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`** (exact match to `LEAN_TARBALL_SHA256` and cache key prefix `2b7ab1ed`)
   - Download URL: `https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst` (exact match)
2. **First-Party Cache Action (`gh api repos/actions/cache/git/ref/tags/v4.3.0`):**
   - Ref type: `commit`
   - Upstream commit SHA: **`0057852bfaa89a56745cba8c7296529d2fc39830`** (`2025-09-24T13:47:33Z`, `Merge pull request #1655 from actions/Link-/prepare-4.3.0`) -> exact match to `actions/cache@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0`.

---

## 3. CodeQL / `CYA-GAP` & Shell Security Audit (`0` Findings)

Line-by-line review of all `+34/-1` lines in `.github/workflows/aletheia-ci.yml`:
- **Least Privilege:** Top-level `permissions: {contents: read}` preserved; no job-level write escalation on `evidence-tracks`.
- **Zero Script Injection (`CodeQL Analyze (actions)`):** Zero `${{ ... }}` expressions appear inside any `run:` block (`expr_interp = False` on all steps); `runner.tool_cache` and `runner.temp` are bound exclusively via `env:`.
- **Fail-Closed Download & Extraction:** Enforces `set -euo pipefail`, `[ "$(uname -m)" = "x86_64" ]`, `curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-delay 5` to `$TMP_ARCHIVE` (zero `curl | sh`), verifies `sha256sum -c -` strictly BEFORE `tar --zstd -xf --strip-components=1 -C "$LEAN_DIR"`, removes only the temporary archive (`rm -f "$TMP_ARCHIVE"`, zero `rm -rf $VAR`), exports `$LEAN_DIR/bin` via `$GITHUB_PATH`, asserts `"$LEAN_DIR/bin/lean" --version | grep -Fq "version 4.36.0"`, and adjusts job timeout `15 -> 20` min.

---

## 4. Official Verification Gate Receipts (`100.0%` PASS)

| Gate | Result | Exact Receipt |
|---|---|---|
| **Triple `aletheia safety-scan`** (`v2.1`, `fast-mutate`, `fix-lean-gates-v2`) | **PASS (`3/3`)** | `rc = 0`, `clean: true`, `finding_count: 0` on all `3` |
| **Triple `aletheia audit-check --strict-ancestors --safety-scan`** | **PASS (`3/3`)** | `status = PASS`, `crlf_count = 0`, `leak_count = 0`, `safety_findings_count = 0` on all `3` |
| **`tests/run_all.py` ×3** (`-I -B`, `-I -O -B`, `-I -B -W error`, in `0o700` snap) | **PASS (`3/3`)** | **`168/168 OK` ×3** (`rc = 0`) |
| **Read-Only `git merge-tree --write-tree`** | **PASS (`20/20`)** | `RC = 0` vs `origin/main` (`e750006f`) + ALL `19/19` open PRs (`#31,#32,#34,#35,#53..#67`) |
| **Clean-Room & Target Hygiene** | **PASS** | `snap_exists = False`, `PW_SNAPS = []`, `REPO_PYC = 0`, `REPO_DIRTY = ''` |
