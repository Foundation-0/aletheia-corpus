# Ship ASTRA-11 Infinite 2D Square-Lattice J1-J2 Heisenberg Exact SOS Certificates to Public HF + Foundation-0/physics0 + B3 Cascade

## Context
Read these skills BEFORE writing any external card, README, PR body, or running `hf` commands:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Source workspace (read-only):
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/`
Read `ASTRA11_J1J2_SPIN_LIQUID_REPORT.md` and `SHA256SUMS` (and check exact filenames of all scripts/data/certificates in that directory) before staging.

## Headline Verified Facts (Do NOT Alter Numbers)
- Infinite 2D square-lattice spin-1/2 $J_1$-$J_2$ Heisenberg antiferromagnet ($J_1=1$, $S^a=\sigma^a/2$), valid for EVERY periodic $L \times L$ torus with $L \ge 6$ (including odd $L$) and the infinite thermodynamic limit:
  * $J_2/J_1 = 0$: **`-678873 / 1000000 = -0.678873`** (improves `physics0#30` `-4307/6250 = -0.68912` by `+0.010247`, and edges R. Patel Dec 2026 preprint `-0.678874405` by `+0.000001405`).
  * $J_2/J_1 = 2/5$: **`-2119 / 4000 = -0.529750`** (exceeds numerical `10x10` SDP `-0.534018` in Wang et al. `arXiv:2604.01555` Table 12).
  * $J_2/J_1 = 1/2$: **`-100763 / 200000 = -0.503815`** (improves `physics0#30` `-10451/20000 = -0.52255` by `+0.018735`, and exceeds numerical `10x10` SDP `-0.510813` by `+0.006998`).
  * $J_2/J_1 = 3/5$: **`-264036586999 / 500000000000 = -0.528073173998`** (via translated 16-site $D_4$ cluster + exact mixture; honestly state weaker than numerical `10x10` SDP `-0.505984`), plus exact concavity chord lower-bound envelope over $J_2/J_1 \in [2/5, 3/5]$.
- **`106,930`** strictly positive integer Cholesky roots across the `269 MB` binary certificate archive (`certificate/`), zero-float Python verifier (`3x R4` byte-identical stdout SHA-256 `9dc8133d5cce9b60319f3daf629f86de63151ab06d522371d6b3222bbf6ba1bb`), compact 8-spin `lean_handoff.json` (`256` pivots), and adversarial mutation suite (quote exact count from `MUTATIONS` / `ASTRA11_J1J2_SPIN_LIQUID_REPORT.md`).
- Honest scope limits: exact rational arithmetic + written transfer/representation proof (no Lean verification claimed yet); no unconditional worldwide priority claim.

## Part 1: Public Hugging Face Dataset Upload (`ahrazzle/j1j2-heisenberg-2d-exact-cert`)
1. Stage under `$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/`:
   - Copy all `certificate/*` binary files + `meta.json` (or whatever metadata JSONs live alongside `certificate/`), verifiers (`verify_*.py`, `mutations.py`, `lean_handoff.json`, `verify_handoff.py`), `R4.txt`, and generate `SHA256SUMS` (verify `sha256sum -c SHA256SUMS` all OK!).
   - Write an `apros 0/0` Hugging Face Dataset Card `README.md` with valid YAML frontmatter (`license: cc-by-4.0`, `tags: [condensed-matter, quantum-many-body, heisenberg-model, j1-j2-model, sum-of-squares, exact-arithmetic, formal-verification]`, `pretty_name: Exact Integer-Cholesky SOS Lower Bounds for the 2D Square-Lattice J1-J2 Heisenberg Antiferromagnet`).
   - Strict `apros 0/0` gate (`python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict`) on `README.md` (ZERO em dashes, ZERO internal IDs like `ASTRA-11`/`OPUS-*`/`SOP-*`/`LPI-*`/`CS-*`/`B3`, ZERO `/home/<user>` paths, ZERO `@`-mentions, ZERO model/vendor/CLI names).
   - Check zero secrets / zero host paths in all staged text files.
2. Create/upload to `ahrazzle/j1j2-heisenberg-2d-exact-cert` (`--repo-type dataset`) via `$HOME/.venvs/aletheia-gpu/bin/hf` (or `hf` CLI per `hf-cli` skill) with `CUDA_VISIBLE_DEVICES=""`.
3. Record live HF commit SHA and verify remote `SHA256SUMS` / `meta.json` accessibility!

## Part 2: Lightweight `Foundation-0/physics0` PR (`feat/j1j2-2d-heisenberg-exact-bounds`)
1. Fresh-clone `Foundation-0/physics0` into `$HOME/.cache/pr_stage/physics0_j1j2_exact/` (NEVER `/tmp`).
2. Create branch `feat/j1j2-2d-heisenberg-exact-bounds` from `origin/main` and place study under `studies/j1j2-2d-heisenberg-exact-bounds/`:
   - Include ALL lightweight scripts/text/handoff files (`< 2 MB` total, **ZERO `.bin` files in git!**): verifiers, `mutations.py`, `lean_handoff.json`, `verify_handoff.py`, `R4.txt`, `CERTIFICATE_SHA256SUMS` (exact hashes of the HF-hosted `certificate/*.bin` files), `meta.json`, and a clean `fetch_and_verify.sh` script that downloads the binary blocks from `https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert`, checks `sha256sum -c CERTIFICATE_SHA256SUMS`, and runs the zero-float verifier!
   - Do NOT re-run the full 4-min verifier 3 times if `R4.txt` is already verified — just run the fast `verify_handoff.py` (`3x R4`) AND verify `CERTIFICATE_SHA256SUMS` match the local + HF archive identically (and check `verify_j1j2_exact.py` has zero `/home/<user>` paths or internal IDs!).
   - Write an `apros 0/0` `studies/j1j2-2d-heisenberg-exact-bounds/README.md` (with `verify_apros_gate.py --dupes --strict` `0/0`!).
3. Commit cleanly, push branch, draft PR body (`apros 0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR on `Foundation-0/physics0`, and re-fetch live PR body to verify `apros 0/0`!
4. Fresh-clone verify the PR branch into `$HOME/.cache/pr_stage/verify_j1j2_fresh/` (confirm zero `.bin` files, zero host-path leaks, `verify_handoff.py` PASS, live HF `SHA256SUMS` match), then remove BOTH `$HOME/.cache/pr_stage/physics0_j1j2_exact` and `$HOME/.cache/pr_stage/verify_j1j2_fresh`.

## Part 3: Breakthrough Cascade Package (`astra11_j1j2_spin_liquid_sos/b3_cascade/`)
Write clean cascade artifacts (matching `astra07_kagome_beat_446/b3_cascade/` style, `apros 0/0` on public-facing drafts, zero internal IDs/host paths in public docs):
- `FORENSIC_TIMELINE.md`
- `PALOMAR_SPEC_SHEET.md` (`apros 0/0`)
- `ALPHAXIV_DRAFT.md` (`apros 0/0`)
- `NEIGHBOR_EXCAVATION_U1_U5.md`
- `SHA256SUMS` (verified `sha256sum -c SHA256SUMS` all OK).

## Final Receipt
Write compact receipt (`<= 35` lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra11_j1j2_spin_liquid_sos/ASTRA11_HF_AND_PHYSICS0_SHIP_RECEIPT.md`
containing: live HF dataset URL + commit SHA + file count, live `Foundation-0/physics0` PR URL + number + commit SHA + git size, `apros 0/0` verdicts across all 4 docs + cascade drafts, fresh-clone check, and `b3_cascade/SHA256SUMS` check.

## Resource Constraints
- `CUDA_VISIBLE_DEVICES=""` (CPU-only), `PYTHONDONTWRITEBYTECODE=1`.
- NO Lean builds. NO GPU usage.
