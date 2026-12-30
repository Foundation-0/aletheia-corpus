# Task: Apply Audit Fixes, Verify, Gate, and Ship 2D Quantum Spin Liquids Exact-Rational LTI Certificates to `Foundation-0/physics0`

You are a CPU-only verification, prose-gating, and PR-shipping worker (`CUDA_VISIBLE_DEVICES=""` at all times).

## Source Assets
- Candidate study tree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra33_quantum_spin_liquids_lti/`
  - Contains `certificates/` (14 exact-rational JSON certificates), `verify_spin_liquids_lti.py`, `mutate_spin_liquids_lti.py`, `check_periodic_tiles.py`, `generate_spin_liquids.py`, `ASTRA33_SPIN_LIQUIDS_REPORT.md`, `PRIOR_ART_SPIN_LIQUIDS.md`, `verification.txt`, `torus_verification.txt`, `tile_lines.txt`, `mutation_audit.txt`, `SHA256SUMS`.
- Independent blinded audit directory (contains hardening patch and independent verifiers):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spin_liquids_blinded_audit_r1/`
  - `candidate_hardening.patch` (fixes F1 `RecursionError -> ValueError` in `verify_spin_liquids_lti.py`, plus F2 exact decimal tie rule at `g = 27/40`, F3 `g = 0.80` `N1` fragility disclosure with exact break-even threshold, and F4 Python `>= 3.10` requirement)
  - `independent_spin_liquids_recheck.py` (zero-shared-code pure-stdlib verifier)
  - `check_boundaries.py` (`107`-case boundary test suite)
  - `BLINDED_AUDIT_VERDICT.md` (reference for exact verified numbers, caveats, and F1–F4 fixes — do NOT include internal audit metadata or model/vendor names in the PR!)
- Target GitHub repository: `Foundation-0/physics0`
- Target branch: `feat/quantum-spin-liquids-lti-bounds`
- Target study folder in repo: `studies/quantum-spin-liquids-lti-bounds/`
- Related prior PR (reference naturally in README/PR body without `@`-mentions): `Foundation-0/physics0#40` (2D Square $J_1$-$J_2$ Heisenberg LTI certificates).
- Receipt to write on completion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md`

## Mandatory Skills & Rules
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting or editing any public markdown (`README.md`, `REPORT.md`, `PRIOR_ART.md`) or the PR body. Match Raz's voice, concise register, British/clean cadence, and strict formatting discipline.
2. **WEIGHTS=0 & Size Hygiene**: Zero `.log`, `.pt`, `.pth`, `.bin`, `.safetensors`, `.npz`, `.npy`, `.so`, `.o` files. Confirm every staged file is compact (`<= 2 MB`).
3. **ZERO LEAKS (strict fail-closed)**: Across ALL staged files (code, comments, markdown, certificates, transcripts, SHA256SUMS) AND the PR title/body, there must be ZERO occurrences of:
   - Host paths (`/home/`, `/Users/`, username)
   - Internal sprint/track/agent/model/vendor/CLI names (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec24`, `pure_math_physics`, `spin_liquids_blinded`)
   - Em dashes (`—`) or en dashes (`–`) in prose/markdown/PR body (use `-`, `:`, commas, or parentheses)
   - GitHub `@`-mentions (`@username`) anywhere in files or PR body
4. **Honest Scientific Accounting (Carry All Audit Caveats Explicitly)**:
   - Report all `14/14` exact-rational thermodynamic-limit energy enclosures (`L <= e_0 <= U`, `140` PSD blocks, `896/896` mutations killed, `107/107` boundary tests passing, `6x6` & `8x8` torus + periodic-tile verification, zero-shared-code independent recheck `14/14` exact match):
     - **2D Triangular $J_1$-$J_2$ (`5` search-relative `N2` at $q \in \{3/50, 1/10, 1/8, 3/20, 1/5\}$ + `1` `N0` at $q=0$):** exact rational $L$ from `-0.5623426` to `-0.5435389`, beating prior seven-site analytical cluster comparators by `+0.0126` to `+0.0565` per spin (and surviving any future improvement of the $q=0$ lower bound under concavity), continuous width `< 0.0872447` on `[0.06, 0.16]`. Explicitly state that `N2` is search-relative, the comparator is a publicly posted preprint/deposit analytical curve (not a peer-reviewed numerical cluster record), and at $q=0$ the method is `N0` (`0.0178` below posted numerical anchors).
     - **2D Shastry-Sutherland (`3` `N1` at $g \in \{4/5, 17/20, 1\}$ + `5` `N0` including exact dimer-singlet control $g=1/2 \implies L=U=-3/8$):** exact rational $L$ of `-0.4712026`, `-0.5035684`, `-0.6048534`, continuous width `< 0.0511831` on `[0.76, 0.82]`. **Explicitly disclose F3**: the $g=4/5$ (`0.80`) `N1` margin is `+6.324e-5` over a comparator using unrefereed inputs and is therefore fragile (reverts to `N0` if a rigorous dimer-phase anchor exceeds `0.6571664` or a square-lattice lower bound exceeds `-0.6730865`).
     - **Explicitly include F2 & F4**: state the rounding tie rule (half up at $g = 27/40$ where width $= 47569/2000000 = 0.0237845$) and the Python `>= 3.10` requirement (`zip(strict=True)`, `int.bit_count`, zero-count `Counter` equality).

## Step-by-Step Procedure

### Step 1: Clone & Inspect `Foundation-0/physics0` in `$HOME/.cache/pr_stage/physics0_spin_liquids/`
NEVER use `/tmp`!
1. `rm -rf "$HOME/.cache/pr_stage/physics0_spin_liquids"` and clone `Foundation-0/physics0` into `$HOME/.cache/pr_stage/physics0_spin_liquids/`.
2. Inspect `studies/` (and `origin/feat/...` from `physics0#40` if helpful) to match repo directory structure and conventions cleanly.
3. Create branch `feat/quantum-spin-liquids-lti-bounds` off `main`.

### Step 2: Stage Study + Apply All 4 Audit Fixes (`F1-F4`) + Independent Recheck Tools
Into `studies/quantum-spin-liquids-lti-bounds/`:
1. Copy `certificates/` (all 14 JSON files), `verify_spin_liquids_lti.py`, `mutate_spin_liquids_lti.py`, `check_periodic_tiles.py`, and `generate_spin_liquids.py` from `astra33_quantum_spin_liquids_lti/`.
2. Apply the `verify_spin_liquids_lti.py` hardening fix from `candidate_hardening.patch` (**F1**: catch `RecursionError` cleanly as `ValueError` in JSON loading so arbitrarily deeply nested JSON fails closed under the `ValueError` contract).
3. Also copy `independent_spin_liquids_recheck.py` and `check_boundaries.py` from `spin_liquids_blinded_audit_r1/` into `studies/quantum-spin-liquids-lti-bounds/` and adapt default paths so they run cleanly out-of-the-box from inside `studies/quantum-spin-liquids-lti-bounds/` (zero hardcoded host paths, zero `spin_liquids_blinded` references, zero `CANDIDATE_REPORT` references, pure stdlib, `0` bare `assert`s, `0` floats in `independent_spin_liquids_recheck.py`!).
4. Sanitize all staged `.py` files and JSONs for zero host paths, zero internal IDs, zero model/vendor/CLI names, zero `neural` or unrelated phrasing.
5. Draft clean public documentation following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - `README.md` (concise overview, exact table of all 14 enclosures, quick reproduction commands for all four verifiers, Python `>= 3.10` requirement, reference to `Foundation-0/physics0#40`)
   - `REPORT.md` (complete mathematical specification, plane identity, exact $LDL^T$ PSD verification, periodic tile upper bounds, continuous coupling intervals, torus/tile/boundary/mutation summaries, exact F2 tie rule, F3 fragility table, F4 Python `>= 3.10` note, honest scope caveats)
   - `PRIOR_ART.md` (complete literature comparator derivations, exact break-even thresholds for F3, search-relative `N2` caveats, zero overclaiming)
6. Re-generate clean transcripts inside `studies/quantum-spin-liquids-lti-bounds/` (`verification.txt`, `torus_verification.txt`, `tile_lines.txt`, `mutation_audit.txt`, `independent_recheck.txt`, `boundary_audit.txt`) using `python3 -I -B`, confirming ZERO host paths appear in any transcript!
7. Generate `SHA256SUMS` (sorted `LC_ALL=C`, relative paths inside `studies/quantum-spin-liquids-lti-bounds/`, covering every staged file except `SHA256SUMS`).

### Step 3: Mandatory Verification & `apros 0/0` Gate (Pre-Push)
1. Run `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on:
   - `verify_spin_liquids_lti.py` (`14/14` PASS, `140` PSD blocks, byte-identical stdout, `0` stderr)
   - `independent_spin_liquids_recheck.py` (`14/14` PASS, exact match, byte-identical stdout, `0` stderr)
   - `mutate_spin_liquids_lti.py` (`896/896` killed, `0` survivors, byte-identical stdout, `0` stderr)
   - `check_boundaries.py` (`107/107` PASS, `0` `RecursionError` escapes, byte-identical stdout, `0` stderr)
   - `verify_spin_liquids_lti.py --torus-check` & `check_periodic_tiles.py` (PASS, `0` stderr)
2. Run AST check on `verify_spin_liquids_lti.py` and `independent_spin_liquids_recheck.py` confirming `0` bare `assert`s, `0` float literals, `0` non-stdlib imports!
3. Run `sha256sum -c SHA256SUMS` -> 100% OK.
4. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, AND staged `$HOME/.cache/pr_stage/physics0_spin_liquids_pr_body.md` -> fix every finding until **`0/0`** on ALL files!
5. Run strict zero-leak scan (`rg -inE '/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|spin_liquids_blinded|—|–'`) across the ENTIRE `studies/quantum-spin-liquids-lti-bounds/` directory -> confirm **`0` hits**! Also confirm `0` `@`-mentions in `.md` files and PR body, `WEIGHTS=0`, and zero files `> 2 MB`.
6. Check `git status` -> ONLY `studies/quantum-spin-liquids-lti-bounds/` added.

### Step 4: Push Branch, Open PR, Re-Fetch Live PR Body & Fresh-Clone Verify
1. Commit with a clean, leak-free commit message and push `origin feat/quantum-spin-liquids-lti-bounds`.
2. Open PR on `Foundation-0/physics0` using `gh pr create --base main --head feat/quantum-spin-liquids-lti-bounds --title "..." --body-file "$HOME/.cache/pr_stage/physics0_spin_liquids_pr_body.md"`.
   - PR body MUST end with: `Posted via an automated research workflow on behalf of ahrazzle.`
3. Re-fetch LIVE PR body (`gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body > "$HOME/.cache/pr_stage/physics0_live_pr_body.md"`) and run `verify_apros_gate.py --dupes --strict` + leak scan on `physics0_live_pr_body.md` -> confirm **`0/0`**!
4. Fresh-clone verify in `$HOME/.cache/pr_stage/physics0_spin_liquids_verify/`:
   - `sha256sum -c SHA256SUMS` -> 100% OK
   - `3x R4` on `verify_spin_liquids_lti.py`, `independent_spin_liquids_recheck.py`, `mutate_spin_liquids_lti.py`, `check_boundaries.py` -> exact matching SHA-256 digests, `0` stderr
   - Zero-leak scan + `WEIGHTS=0` -> PASS
5. Remove all temporary staging dirs (`rm -rf "$HOME/.cache/pr_stage/physics0_spin_liquids" "$HOME/.cache/pr_stage/physics0_spin_liquids_verify" "$HOME/.cache/pr_stage/physics0_spin_liquids_pr_body.md" "$HOME/.cache/pr_stage/physics0_live_pr_body.md"`).

### Step 5: Write Compact Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md` with live PR URL, branch, commit SHA, file count, total size, all `3x R4` SHA-256 digests (both verifiers + mutation + boundary), `apros 0/0` gate results (all `.md` + staged & live PR body), fresh-clone verification status, and staging cleanup confirmation.
