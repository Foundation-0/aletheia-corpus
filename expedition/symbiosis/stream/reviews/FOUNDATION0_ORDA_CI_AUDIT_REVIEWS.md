# Clean-Room Review Packet: 5 `Foundation-0` Audit, CI & License PRs (`@orda-aska`)

- **Audit Date:** `2026-11-22`
- **Scope:** Clean-room, read-only audit of five open PRs by `@orda-aska` across `Foundation-0/bayt-al-hikma`, `Foundation-0/cave-expedition`, and `Foundation-0/continuum`. Zero GitHub writes performed.
- **Tooling:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`, `git merge-tree --write-tree`, live 3-mode isolated execution (`-I -B`, `-I -O -B`, `-I -B -W error`), and canonical `gh api licenses/apache-2.0 --jq .body` comparison.

## Executive Summary & Merge Matrix

| PR | Head Commit | Base Commit | Files (`+L/-L` or size) | `audit-check` | Pairwise `merge-tree` | Recommended Verdict |
|---|---|---|---|---|---|---|
| `Foundation-0/bayt-al-hikma#10` | `ae0a502a` | `c08544ff` | `1` added (`317` L, `11,034` B) | `PASS` | `RC=0` (`main`, `#11`) | **`REQUEST_CHANGES`** |
| `Foundation-0/bayt-al-hikma#11` | `3b97a037` | `c08544ff` | `1` added (`33` L, `992` B) | `PASS` | `RC=0` (`main`, `#10`) | **`APPROVE`** *(2 non-blocking nits)* |
| `Foundation-0/cave-expedition#11` | `c32a6327` | `cc7e521e` | `1` modified (`202` L, `11,358` B) | `PASS` | `RC=0` (`main`, `#12`) | **`APPROVE`** |
| `Foundation-0/cave-expedition#12` | `95d97b66` | `cc7e521e` | `1` added (`18` L, `469` B) | `PASS` | `RC=0` (`main`, `#11`) | **`REQUEST_CHANGES`** |
| `Foundation-0/continuum#8` | `0c134c81` | `1c9a9efa` | `3` added (`453` L, `22,649` B) | `PASS` | `RC=0` (`main`) | **`REQUEST_CHANGES`** |

All five repositories are public (`isPrivate=false`), all five PRs are `OPEN`, `draft=false`, `MERGEABLE`, with `0` prior reviews and `0` prior comments as of `2026-11-22`.

### Exact File Inventory & Digests

| PR | Path | Lines | Bytes | SHA-256 |
|---|---|---|---|---|
| `bayt-al-hikma#10` | `verification/outside-audit-20261122/AUDIT.md` | `317` | `11,034` | `15c81e6a8ff1920ab94e16665be14d3c99efa95ef10c58f2bb996c5de383343a` |
| `bayt-al-hikma#11` | `.github/workflows/verify.yml` | `33` | `992` | `865e936810c3f9d75aa257fa0ae07bcbb9b6b7d225899ec5d162185af8dac4fd` |
| `cave-expedition#11` | `LICENSE` | `202` | `11,358` | `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c` |
| `cave-expedition#12` | `.github/workflows/verify.yml` | `18` | `469` | `87fc4d6ca519f18df191936cc85c2755f37a541d92c59f97d5477f5fd0ea8760` |
| `continuum#8` | `audits/2026-11-22/README.md` | `263` | `15,750` | `e31678408156debcc9b8a9cea67b19649c650596182f36ec13ab2fa5031bd727` |
| `continuum#8` | `audits/2026-11-22/checks/check_exact_identities.py` | `146` | `5,307` | `71cb658049f38e38898f690efbde54b75beb1b5fa8e5b9cd17cff3d529aa0f18` |
| `continuum#8` | `audits/2026-11-22/checks/check_probe_shadow.py` | `44` | `1,592` | `0a4b3b8c26b947eebde3bdc104c7b158e22f550eec2f99c9be8a0597d0d5adbc` |

---

## 1. `Foundation-0/bayt-al-hikma#10` (`ae0a502a`) — `REQUEST_CHANGES`

- **PR Title:** `docs(verification): outside audit of main at c08544f`
- **Head / Tree / Base:** `ae0a502a124d0cc3589c8b7c4fd7f1985fcaf07e` / `df126c5d0620617352b239386bf68c749f60f3eb` / `c08544ffc735c003c39bf2745eb2b27b0b226721`
- **Live Verification:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`; `verify_all_standalone.py` exits `0` across `-I -B`, `-I -O -B`, and `-I -B -W error` with bit-identical `962`-byte stdout (`SHA-256: 1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f982393d5dc6b4ec7ff208af1`, `SHA-1: 5880d83a5a4a3d4767436f7979f8d70472a9ed1b`); `12` `.py` files confirmed on `c08544f`; `W=10` lift discrepancy (`root=1.876457` vs `rasm=1.876153`, `+0.000304`) confirmed verbatim from `arabic-continuum/arabic_continuum_certificate.json`; `GHA_DIFF=0`; `merge-tree` with `main` and `#11` clean (`RC=0`).

### Ready-to-Post GitHub Review Body (`REQUEST_CHANGES`)

> **Verdict: `REQUEST_CHANGES`** (on head `ae0a502a`)
>
> Thank you for this thorough outside audit of `main` at `c08544f`. The core technical findings are well-founded and independently confirmed: `verify_all_standalone.py` passes cleanly across all three isolated modes, the `12`-file Python count and issue links (`#7`, `#8`, `#9`) check out, and the `W=10` lift nuance (`root = 1.876457` vs `rasm = 1.876153`, difference `+0.000304`) reproduces directly from `arabic-continuum/arabic_continuum_certificate.json`. The `N0` framing and explicit claim-class taxonomy (`exact`, `sampled`, `reference replay`, `anchor`) are clear and disciplined.
>
> Four concrete hygiene and factual issues need repair before committing this report to `main`:
>
> 1. **`BH10-01` [HIGH] Internal orchestration/bus metadata committed to a public repository (`verification/outside-audit-20261122/AUDIT.md:13`, plus PR description):**
>    - Line 13 reads `Auditor seat: amp-vela (Divan Bus claim seq 1735). This file is the repo copy of the audit.` (and the PR body cites `by seat amp-vela`).
>    - Internal agent seat names and coordination-bus claim sequence numbers should not be published in committed repository records.
>    - **Minimal fix:** Remove the seat/bus identifiers from line 13 (and update the PR description) to use neutral public provenance (date, target commit, automated/independent audit method).
>
> 2. **`BH10-02` [MED] Unreproducible local temp paths and self-contradictory "nothing was pushed/posted" claim (`AUDIT.md:313-315`):**
>    - Line 313 states `Nothing was pushed, posted or merged during this audit.`, which directly contradicts lines 19–21 and 24 (Issues `#7`, `#8`, `#9` filed and commit `1015b8a` pushed to `site/github-pages`) as well as this PR itself.
>    - Line 315 directs readers to local ephemeral directories (`bayt-audit-mainlead` and `bayt-audit-independent` under the auditor's temporary directory) that do not exist in this repository or on any other machine.
>    - **Minimal fix:** Remove line 315 (or commit any standalone independent checker scripts beside `AUDIT.md`) and narrow line 313 to state accurately that `main` itself was not modified.
>
> 3. **`BH10-03` [MED] Factually inaccurate `LICENSE` diagnosis in `F9` (`AUDIT.md:247`):**
>    - Line 247 states `GitHub reports the licence as "Other" though the file is Apache-2.0 text.`
>    - On `main` at `c08544f`, `LICENSE` is `134` lines / `7,249` bytes (`SHA-256: 48924d78ccda6fcca6b49cef3774d1c840a0ccb6c38098145d9394087fcf7f12`) — byte-identical to the shortened Apache-2.0 paraphrase that `Foundation-0/cave-expedition#11` replaced with the verbatim `202`-line / `11,358`-byte Apache-2.0 text (`c95bae1d...`). GitHub reports `"Other"` precisely because the file is a shortened paraphrase missing full standard text and appendix, not verbatim Apache-2.0.
>    - **Minimal fix:** Correct line 247 to report that `LICENSE` is a shortened paraphrase (`134` lines / `7,249` B) and recommend replacing it with the verbatim Apache-2.0 text.
>
> 4. **`BH10-04` [MED] Silently truncated `40`-hex digest without algorithm label (`AUDIT.md:44`):**
>    - Line 44 prints `All three stdout hashes match: 1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f.` with no algorithm name and no truncation marker. Because it is `40` hex characters long, it reads as a SHA-1 digest (actual stdout SHA-1 is `5880d83a5a4a3d4767436f7979f8d70472a9ed1b`), whereas it is actually the first `40` hex characters of the `64`-hex SHA-256 digest (`1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f982393d5dc6b4ec7ff208af1`, verified on the `962`-byte stdout across all three `-I` modes).
>    - **Minimal fix:** Print the complete `64`-hex digest and label it explicitly as `SHA-256`.

---

## 2. `Foundation-0/bayt-al-hikma#11` (`3b97a037`) — `APPROVE`

- **PR Title:** `ci: run offline verifier in 3 isolated modes` (`Fixes #7`)
- **Head / Tree / Base:** `3b97a0376f4d90e7144a5c4b0b9cd6bb8fc085db` / `ac61f40e86407e59911fbbd4eaa1c7b2536f9fbf` / `c08544ffc735c003c39bf2745eb2b27b0b226721`
- **Live Verification:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`; valid YAML (`33` L, `992` B); explicit `permissions: contents: read` (`L10-11`); zero `${{ ... }}` expression interpolation in `run:`; triggers `pull_request`, `push` (`main`), `workflow_dispatch`; live 3-mode parity matches exact `SHA-256: 1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f982393d5dc6b4ec7ff208af1` (`RC=0` x3); `merge-tree` with `main` and `#10` clean (`RC=0`).

### Ready-to-Post GitHub Review Body (`APPROVE`)

> **Verdict: `APPROVE`** (on head `3b97a037`)
>
> Clean, focused workflow that directly closes `#7`:
> - Explicit least-privilege `permissions: contents: read` (`L10–L11`), zero `${{ ... }}` script-injection surface, and triggers on `pull_request`, `push` (`main`), and `workflow_dispatch`.
> - Runs `verify_all_standalone.py` across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) under `set -eu` and enforces exact `sha256sum` stdout parity across all three modes (reproduced live: `1d1e22ad6a983e66b1a81f4679f56f1c0dc7593f982393d5dc6b4ec7ff208af1`, exit `0`, stdlib only).
> - Cleanly merges alongside both `main` and `#10` (`git merge-tree RC=0`).
>
> **Non-blocking hardening nits (fine for a follow-up):**
> 1. Pin `actions/checkout` and `actions/setup-python` to full `40`-hex commit SHAs (with `# v4` / `# v5` version comments) instead of floating major tags, and optionally add `timeout-minutes: 10` and quote `"on":` (avoiding YAML 1.1 boolean-key coercion in generic parsers).
> 2. Write the three mode stdout files under `"${RUNNER_TEMP}"` rather than fixed temp-directory filenames (`verify-mode1.txt`..`3.txt`).

---

## 3. `Foundation-0/cave-expedition#11` (`c32a6327`) — `APPROVE`

- **PR Title:** `fix(license): use verbatim Apache-2.0 text` (`Refs #10`)
- **Head / Tree / Base:** `c32a6327e49a0bbc77643937db6bb71ac7753727` / `dde9487ba14b64915af2e97f342ae5307ea4a7c2` / `cc7e521e5543dba3a74c3ab0b37c162d508996d1`
- **Live Verification:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`; replaces the `134`-line / `7,249`-byte paraphrase (`48924d78...`) with the exact `202`-line / `11,358`-byte canonical Apache-2.0 text (`c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`); `diff -u` against `gh api licenses/apache-2.0 --jq .body` exits `0` (zero byte differences); `GHA_DIFF=0`; `merge-tree` with `main` and `#12` clean (`RC=0`).

### Ready-to-Post GitHub Review Body (`APPROVE`)

> **Verdict: `APPROVE`** (on head `c32a6327`)
>
> Verified byte-for-byte identical to the canonical GitHub Apache License 2.0 template (`gh api licenses/apache-2.0 --jq .body`, `202` lines, `11,358` bytes, `SHA-256: c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`, `diff -u` exit `0`), replacing the shortened `134`-line paraphrase (`48924d78...`). Cleanly addresses the license detection item in `#10` (`NOASSERTION` -> `Apache-2.0`) and merges without conflict alongside `#12`.

---

## 4. `Foundation-0/cave-expedition#12` (`95d97b66`) — `REQUEST_CHANGES`

- **PR Title:** `feat(ci): run check_003 in three modes` (`Refs #10`)
- **Head / Tree / Base:** `95d97b661d7c5107476e7c87defc681921f92fe7` / `4ff472ddef7d202fc639c0d16cfaf4238ddfcd8d` / `cc7e521e5543dba3a74c3ab0b37c162d508996d1`
- **Live Verification:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS`; valid YAML (`18` L, `469` B, quotes `"on":` cleanly, zero `${{ ... }}` injection); `verification/checks/check_003_seam01_ropt.py` confirmed as the single standalone stdlib-only check among `check_001`..`check_012` (the other 11 depend on `GEMINI_SESSIONS_DIR`, `EXPEDITION_ROOT/{synthesis,branches,probes}`, or `numpy`); live 3-mode execution (`-I -B`, `-I -O -B`, `-I -B -W error`) exits `0` in all three modes with bit-identical stdout (`stripped-stdout SHA-256: f6db6e371eec51ef0ff5c50e2c009107b0895f7c1c5f9f9548e76bd1e4a80fed`); `merge-tree` with `main` and `#11` clean (`RC=0`).

### Ready-to-Post GitHub Review Body (`REQUEST_CHANGES`)

> **Verdict: `REQUEST_CHANGES`** (on head `95d97b66`)
>
> Scoping the initial workflow to `verification/checks/check_003_seam01_ropt.py` is sound — it is the one self-contained stdlib-only checker among `check_001`..`check_012` — and all three isolated modes pass locally with bit-identical output (`RC=0` x3). Quoting `"on":` and keeping the steps free of `${{ ... }}` interpolation are also good practices.
>
> Two concrete gaps should be fixed before landing (both are already handled cleanly in the companion `Foundation-0/bayt-al-hikma#11` workflow):
>
> 1. **`CE12-01` [HIGH] Missing explicit least-privilege `permissions:` block (`.github/workflows/verify.yml:1-18`):**
>    - The workflow omits a top-level `permissions:` declaration, so `GITHUB_TOKEN` inherits the repository/org default grant rather than being locked down to read-only.
>    - **Minimal fix:** Add top-level:
>      ```yaml
>      permissions:
>        contents: read
>      ```
>
> 2. **`CE12-02` [MED] No stdout parity comparison across the three modes (`.github/workflows/verify.yml:16-18`):**
>    - Issue `#10` asks for a workflow that *"runs check_003 in the three parity modes on every push and pull request"*, and the companion workflow in `bayt-al-hikma#11` compares the three `sha256sum` stdout digests. Here lines 16–18 only verify exit code `0`; silent output divergence under `-O` (e.g., an `assert`-dependent side effect or branch) or `-W error` would pass unnoticed.
>    - **Minimal fix:** Run all three modes inside one `set -euo pipefail` step writing to `"${RUNNER_TEMP}/mode{1,2,3}.txt"`, print their `sha256sum` digests, fail if mode 2 or mode 3 differs from mode 1, and print mode 1's stdout.
>
> **Non-blocking nits:** Pin `actions/checkout` and `actions/setup-python` to full commit SHAs (instead of floating `@v4`/`@v5`), add `workflow_dispatch:` for manual reruns, and set `timeout-minutes: 10`.

---

## 5. `Foundation-0/continuum#8` (`0c134c81`) — `REQUEST_CHANGES`

- **PR Title:** `Add the 2026-11-22 whole-repository audit with its checkers`
- **Head / Tree / Base:** `0c134c810a8f83e3b8fe77b673f81c7b2949b4f8` / `08340f57b19cabd2b63d59a8e6f0a22564f00dee` / `1c9a9efa068b57e2dd7a39e52286c3b72a9463e6`
- **Live Verification:** `aletheia v2.0.0 audit-check audits/2026-11-22 --strict-ancestors --safety-scan PASS` (`3` files, `0` bare asserts/leaks/CRLF/pycache/safety); `check_exact_identities.py` passes across `-I -B`, `-I -O -B`, and `-I -B -W error` with bit-identical stdout (`SHA-256: 6983210a68bbefe2d950622c3ca0adf3c3cb365f3f7ba1e0e4d5bdb9106613a9`, verified exact `trials=400, boundary=400`, zero external dependencies); `check_probe_shadow.py` fails live under all three `-I` modes against `origin/anthology:gemini-code-1795203041292.py` (`RC=1`, `ModuleNotFoundError: No module named 'scipy'`); `GHA_DIFF=0`; `merge-tree` with `main` clean (`RC=0`).

### Ready-to-Post GitHub Review Body (`REQUEST_CHANGES`)

> **Verdict: `REQUEST_CHANGES`** (on head `0c134c81`)
>
> This is a thorough, balanced whole-repository audit covering all four open PR branches (`#1`–`#4`), including an honest self-audit of PR `#4` (Section 7), justified privacy and licensing calls (`#5`, `#6`), and a clean zero-dependency `Fraction` checker (`audits/2026-11-22/checks/check_exact_identities.py`) that reproduces bit-identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`SHA-256: 6983210a68bbefe2d950622c3ca0adf3c3cb365f3f7ba1e0e4d5bdb9106613a9`, exact `400/400` trials and boundary checks).
>
> Four concrete issues need repair before merging to `main`:
>
> 1. **`CN08-01` [HIGH] Internal orchestration handle and personal request tag in a public file (`audits/2026-11-22/README.md:3`, plus PR description):**
>    - Line 3 commits `Auditor: amp-vela (Muse seat), at A's request, alongside the site work in PR #4` (and the PR description refers to `the next seat`).
>    - Internal agent/seat identifiers and personal request references should not be committed into a public repository — especially alongside Section 6's privacy recommendations.
>    - **Minimal fix:** Replace line 3 with neutral public provenance (date, scope, automated/independent audit method) and remove `the next seat` from the PR description.
>
> 2. **`CN08-02` [MED] Stale `"No issues."` claim contradicting lines 10–13 (`audits/2026-11-22/README.md:35`):**
>    - Lines 10–13 explicitly link the three open issues filed by this audit (`#5`, `#6`, `#7`), yet Section 0 line 35 states `No issues.`
>    - **Minimal fix:** Update line 35 to read e.g. `No issues prior to this audit (which opened #5, #6, and #7).`
>
> 3. **`CN08-03` [MED] `check_probe_shadow.py` rerun command fails in `-I` mode with undeclared `numpy` + `scipy` dependencies (`audits/2026-11-22/README.md:15-23`, `checks/check_probe_shadow.py:15,21`):**
>    - `README.md:15–23` presents `python3 -I -B audits/2026-11-22/checks/check_probe_shadow.py ...` right beside the stdlib-only exact checker with no dependency note.
>    - In reality, `check_probe_shadow.py:15` imports `numpy` and dynamically executes `origin/anthology:gemini-code-1795203041292.py`, whose line 2 imports `scipy.signal.hilbert`. Live execution of the documented command under `-I -B`, `-I -O -B`, and `-I -B -W error` fails immediately (`RC=1`, `ModuleNotFoundError: No module named 'scipy'`), and `-I` also hides user-site installations even when `scipy` is installed there. (Notably, Section 4 line 121 flags `audit_continuum_probes.py` for needing unpinned `numpy` and `scipy`, while the rerun block here omits the exact same requirement.)
>    - **Minimal fix:** Document `numpy` and `scipy` (with tested versions / venv note for `-I` isolation) directly above the rerun snippet and in `check_probe_shadow.py`'s module docstring, and wrap the import/`exec_module` path to emit a clear dependency message instead of a raw traceback.
>
> 4. **`CN08-04` [LOW-MED] Formula typo and `6` vs `5+1` hash-list wording (`audits/2026-11-22/README.md:59-63, 130`):**
>    - Line 130 writes `q(p. R, c) = (rp + c(1−p)) / (rp + (1−p))` (stray period and uppercase `R` instead of `q(p, r, c)`).
>    - Lines 59–63 say *"All six synthesis instruments plus the double-slit observer ... bit-identical `--json` (SHA-256 prefixes: tropical `fd554535`, two-loop `4857c33f`, optimal `7166a23d`, portal78 `950e275d`, fold `d2dd6b10`, double-slit `40fafeec`)"*, listing five exact synthesis instruments plus double-slit (`6` hashes, omitting sampled `audit_continuum_probes.py` covered in Section 4).
>    - **Minimal fix:** Fix `q(p, r, c)` at line 130 and clarify *"five exact synthesis instruments plus the double-slit observer"* for the `--json` SHA-256 list at lines 59–63 (and optionally use `mktemp` instead of a fixed temp filename in lines 21–22 and `check_probe_shadow.py:4–5`).
