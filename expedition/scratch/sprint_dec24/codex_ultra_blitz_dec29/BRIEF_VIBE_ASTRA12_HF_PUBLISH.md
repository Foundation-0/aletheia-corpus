# VIBE-ASTRA12-HF: Seal 3rd R4 Replay + Publish `ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` to Public HF

Work efficiently in **<= 20 turns** by chaining independent commands with `&&`.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/`
Read `ASTRA12_TRIANGULAR_SPIN_LIQUID_REPORT.md` and `R4.txt` to cite exact verified numbers (zero approximations).

## Step 1: Complete 3rd R4 Replay (`verify_triangular_exact.py`)
`R4.txt` already has `3/3` byte-identical `verify_handoff.py` (`a0c80c4480537f94...`) and `2/3` byte-identical `verify_triangular_exact.py` (`-I -B` and `-I -O -B`, both SHA-256 `b4eeb74288de8613d06e27bb0c51aec650d56b1fabd5bcec91f22418cc656b52`).
1. Run the 3rd R4 replay inside `astra12_triangular_spin_liquid_sos/`:
   `python3 -I -B -W error verify_triangular_exact.py`
   Confirm `rc=0`, `0` stderr bytes, and stdout SHA-256 == `b4eeb74288de8613d06e27bb0c51aec650d56b1fabd5bcec91f22418cc656b52`!
2. Append/update `R4.txt` cleanly so all 3 runs (`-I -B`, `-I -O -B`, `-I -B -W error`) are recorded with `PASS` and zero stderr bytes.

## Step 2: Stage & Publish Public HF Dataset (`ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
1. Stage under `$HOME/hf-releases/triangular-j1j2-heisenberg-2d-exact-cert/` (ZERO weights in `expedition/`):
   - Copy `certificate/` (`318 MB`), `verify_triangular_exact.py`, `verify_handoff.py`, `geometry.py`, `claims.py`, `mutations.py`, `test_exact.py`, `check_ceilings.py`, `lean_handoff.json`, `ceilings.json`, `R4.txt`, `MUTATIONS.txt`, `EXACT_TESTS.txt`, `CEILINGS.txt`, `REBUILD.txt`, `CERTIFICATE_SHA256SUMS` (verify which files `verify_triangular_exact.py` and `verify_handoff.py` import so the staged folder is 100% self-contained!).
   - Include MIT or Apache-2.0 `LICENSE` matching `$HOME/hf-releases/j1j2-heisenberg-2d-exact-cert/LICENSE`.
   - Write a crisp HF Dataset Card `README.md` (with valid YAML frontmatter: `license: apache-2.0`, `tags: [condensed-matter, quantum-many-body, triangular-lattice, heisenberg-model, sum-of-squares, exact-certificates]`, `pretty_name: "Exact Lower Bounds for the 2D Triangular-Lattice J1-J2 Spin-1/2 Heisenberg Antiferromagnet"`) in Raz's voice (`apros 0/0` compliant: zero em dashes, zero `@`-mentions, zero internal IDs like `ASTRA-12`/`EXP-Q`/`SOP-`/`LPI-`, zero `/home/<user>` paths, zero model/vendor/CLI names). Include:
     * Exact rational lower bounds valid for every periodic $L \times L$ triangular torus with $L \ge 4$ and the infinite 2D thermodynamic limit:
       - $g = 0$: `-287254457 / 500000000 = -0.574508914`
       - $g = 1/16$: `-276651691 / 500000000 = -0.553303382`
       - $g = 1/8$: `-535964291 / 1000000000 = -0.535964291`
       - $g = 3/16$: `-107767019 / 200000000 = -0.538835095`
     * Exact piecewise-linear concavity envelope across $[0, 3/16]$:
       - $[0, 1/16]$: $e_0(g) \ge -0.574508914 + 0.339288512 g$
       - $[1/16, 1/8]$: $e_0(g) \ge -0.570642473 + 0.277425456 g$
       - $[1/8, 3/16]$: $e_0(g) \ge -0.530222683 - 0.045932864 g$
     * Honest scope note (one-sided energy bounds; imply no phase identification, spectral gap, or long-range order) and exact reproducibility commands (`verify_handoff.py` + `verify_triangular_exact.py`, `51/51` mutations rejected).
2. Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict "$HOME/hf-releases/triangular-j1j2-heisenberg-2d-exact-cert/README.md"` (`0/0` required!).
3. Generate `SHA256SUMS` covering every file in `$HOME/hf-releases/triangular-j1j2-heisenberg-2d-exact-cert/` (excluding `SHA256SUMS` itself) and run `sha256sum -c SHA256SUMS`.
4. Upload to public HF repo `ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` (`--repo-type dataset`) using `hf` CLI or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3` for `huggingface_hub`!).
5. Verify via the HF Hub API (`/api/datasets/ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` and `/tree/main?recursive=true&expand=true`) that live HEAD commit SHA exists and 100% of files match local `SHA256SUMS` (`lfs.oid` for LFS files, sha256/git for text files, `0` missing).

## Step 3: Write HF Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra12_triangular_spin_liquid_sos/ASTRA12_HF_RECEIPT.md` (`<= 30` lines) recording:
- `3x R4` byte-identical SHA-256 for BOTH `verify_handoff.py` and `verify_triangular_exact.py` (`0` stderr bytes)
- Live HF URL `https://huggingface.co/datasets/ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert` + HEAD commit SHA + verified remote file count (`N/N`, `0` missing)
- `apros 0/0` pass on HF `README.md`.
