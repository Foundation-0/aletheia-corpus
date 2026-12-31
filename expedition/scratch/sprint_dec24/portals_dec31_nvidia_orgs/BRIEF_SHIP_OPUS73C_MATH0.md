# PR Ship Task: `studies/spin3-chirality-f2-homology/` -> `Foundation-0/math0`

You are shipping the audited, sealed pure-mathematics bundle at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology/`
to **`Foundation-0/math0`** as a clean pull request (`feat/spin3-chirality-f2-homology`).

## Prerequisites & Mandatory Rules
1. **Read the `apros` skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting `README.md`, commit message, or PR description! Every piece of public prose MUST pass `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` with `0` errors / `0` warnings (both staged AND live on the GitHub PR body!).
2. **Preserve the sealed bundle VERBATIM (ZERO re-sealing!):**
   - Place ALL 8 sealed files (`MANUSCRIPT.md`, `STUDY_REPORT.md`, `verify_spin3_homology.py`, `mutate_spin3_homology.py`, `run_r4.py`, `spin3_chirality_homology_certificates.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`) byte-identically inside:
     `studies/spin3-chirality-f2-homology/bundle/`
   - Write a crisp, clear, Raz-voice `studies/spin3-chirality-f2-homology/README.md` OUTSIDE `bundle/` summarizing the 15 verified theorems (rational `Spin(3)` irreps via quaternion Cayley/Padé bounds, exact parity-odd `U - 3P` chirality invariant correcting HKL eq. 16 `U - 4P` with `(1,2,4)` opposite-sign witness `+21` vs `-63`, and exact $\mathbb{F}_2$ chain-complex homology on closed surfaces & discs with general $T = 2F + 1$ proof), exact reproduction commands, and pointing to `bundle/SHA256SUMS.txt`.
   - **External Trust Anchor:** Include the **verbatim full `bundle/SHA256SUMS.txt`** AND the SHA-256 digest of `SHA256SUMS.txt` itself in the GitHub PR body so tamper-evidence is anchored externally outside the bundle!
3. **Strict Public Prose & Cleanliness:**
   - ZERO internal tracking codes (`LPI-*`, `OPUS-*`, `ASTRA-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `K-*`, `AUDIT-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor/CLI names, ZERO em/en dashes (`—`/`–`), ZERO `@`-mentions.
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
4. **Staging Clone, Push, PR, CI Wait & Fresh Shallow Clone Verification:**
   - Clone `Foundation-0/math0` into a fresh temporary staging directory under `/tmp/ship_spin3_chirality_math0` (check existing open PRs/branches first so there is zero name collision).
   - Create branch `feat/spin3-chirality-f2-homology`, copy the 8 sealed files byte-identically into `studies/spin3-chirality-f2-homology/bundle/`, write `studies/spin3-chirality-f2-homology/README.md`.
   - Verify `sha256sum -c SHA256SUMS.txt` inside `bundle/` (7/7 OK) AND run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `bundle/` (exit 0, `PYCACHE=0`).
   - Run `verify_apros_gate.py --dupes --strict` on `studies/spin3-chirality-f2-homology/README.md` and on the drafted PR body file (MUST be `0/0`).
   - Check `git status` (`__pycache__` = 0, unexpected files = 0), commit cleanly, push `feat/spin3-chirality-f2-homology`, and open the PR on `Foundation-0/math0`.
   - Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the LIVE PR body (`0/0`)!
   - Wait for ALL GitHub Actions CI checks on the PR to finish GREEN (`gh pr checks <num> --repo Foundation-0/math0 --watch` or polling gently every 20s until all green; fail if any check fails).
   - Do a **fresh shallow clone** (`git clone --depth 1 --branch feat/spin3-chirality-f2-homology https://github.com/Foundation-0/math0.git /tmp/verify_spin3_clone`), verify `sha256sum -c SHA256SUMS.txt` (7/7 OK) and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (exit 0, `PYCACHE=0`), and confirm every byte of all 8 files matches the original bundle!
   - Clean up BOTH `/tmp/ship_spin3_chirality_math0` and `/tmp/verify_spin3_clone` (`test ! -e ...`).

## Deliverable
Write a concise (`<= 35 lines`) ship receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/SHIP_OPUS73C_MATH0_RECEIPT.md`
containing the live PR URL, branch name, full commit SHA, CI check table (all GREEN), `apros 0/0` staged & live proof, fresh shallow clone R4 PASS output, verbatim `SHA256SUMS.txt` digest, and `STAGING_OPUS73C_ABSENT_OK`.
