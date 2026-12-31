# Build-in-Public Shipping Task: Thirteen Mutually Unbiased Frames, Glennie's Identity G_9, and Coordinate-Free Q_8 on J_3(O)

You are publishing a verified, independently audited pure-mathematics study on the Albert algebra $J_3(\mathbb{O})$ to `Foundation-0/math0` via a branch-protected PR and posting a concise update to the repository breakthrough tracker `Foundation-0/math0#54`.

## Source Directory (Read-Only Reference — DO NOT Modify Any File Here!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/`

Key verified source files and their sealed SHA-256 digests:
- `MANUSCRIPT.md` (`c5f70d128f64b673cbe205579095f28bd06606d6ad72529cbb45c6d8e8842dfd`)
- `verify_j3o_g9_mubs.py` (`9df697fa57443a2f041ae4aa96b848f0bbe710ce6aa020c84ea4f55bedd882ac`)
- `mutate_j3o_g9_mubs.py` (`ffd49d93c89e5837625541d5a6d6abb62b26c346b38591e426aa93d0c866a4cd`)
- `run_r4.py` (`3273906413cea7d647b4f088955d05471f0e745c05c5abf623f454921739ee5e`)
- `explore_j3o_mubs_g9.py` (`c7f48f321b2c3624ca1c9adcfe6f7d14044c5090f72ee0166d5a2b9675b21e14`)
- `EXPLORE_SUMMARY.json` (`0def52f96a8f0da601d9815304d8949a84b7a4d3fc83ba191f03496567bd65b5`)

DO NOT copy `OPUS64_J3O_G9_MUBS_REPORT.md`, `OPUS64B_REPAIR_REPORT.md`, logs, briefs, or audit verdict files into the public repository.

## Mandatory Pre-Work (Read First!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` completely before drafting `README.md`, the PR description, or the `#54` issue comment.
2. Follow every `apros` rule strictly:
   - Match Raz's concise, grounded, direct mathematical voice and British spelling (`normalisation`, `stabiliser`, `factorisation`, `maximiser`, `programme`).
   - ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO `@`-mentions, ZERO internal IDs (`OPUS`, `LPI-`, `EXP-`, `SOP-`, `KG-`, `CS-`, `AUDIT-`, `REAUDIT`, `Track S*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/vendor/CLI names.
   - End EVERY GitHub PR body and issue comment with the exact footer line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Verify EVERY public markdown text (staged AND live after posting) with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`
     requiring `0` errors and `0` warnings (`0/0`).

## Exact Execution Steps
1. **Stage Clean Clone (Outside `expedition/`):**
   - Create fresh staging clone in `$HOME/.cache/pr_stage/math0_j3o_g9_mubs/`:
     `rm -rf "$HOME/.cache/pr_stage/math0_j3o_g9_mubs" && mkdir -p "$HOME/.cache/pr_stage" && gh repo clone Foundation-0/math0 "$HOME/.cache/pr_stage/math0_j3o_g9_mubs"`
   - Check existing `studies/` directory structure and `git log -n 5` (including PR `#519` for the companion Glennie $G_8$ study) to match repo conventions.
   - Create branch `study/j3o-g9-octonionic-mubs` from `origin/main`.
2. **Populate `studies/j3o-g9-octonionic-mubs/`:**
   - Copy `MANUSCRIPT.md`, `verify_j3o_g9_mubs.py`, `mutate_j3o_g9_mubs.py`, `run_r4.py`, `explore_j3o_mubs_g9.py`, and `EXPLORE_SUMMARY.json` from the source directory.
   - **Neutralize internal filename comments ONLY in the staged copies (never alter any math or verification logic!):**
     - In staged `mutate_j3o_g9_mubs.py`: update ONLY the two comment lines referencing `REAUDIT_OPUS64B_VERDICT.md` (around lines 330 and 384) to neutral technical comments (e.g. `# --- regression mutants for operand-binding and domain-completeness guards` and `# a usage message on stderr and no traceback`). Keep all 182 mutants, 335 sweeps, and 5 CLI cases completely unchanged.
     - In staged `run_r4.py`: remove `OPUS64_J3O_G9_MUBS_REPORT.md` and `OPUS64B_REPAIR_REPORT.md` from the docstring, `SEALED` tuple, and duplicate-report check (so `SEALED` lists `("MANUSCRIPT.md", "README.md", VERIFY, MUTATE, "run_r4.py", "explore_j3o_mubs_g9.py", "EXPLORE_SUMMARY.json", "verify_report.json", "mutation_report.json")`). Keep `N_CHECKS = 113`, `N_MUTANTS = 182`, `N_SWEEP = 335`, `TABLE_SHA256`, `EXACT_PY = (VERIFY, MUTATE, "run_r4.py")`, and the full `--check` and 3-mode R4 parity logic intact.
   - Write `studies/j3o-g9-octonionic-mubs/README.md` in `apros`-compliant prose summarizing:
     - Companion extension to the Glennie $G_8$ study (`Foundation-0/math0#519`), establishing $|Q_8| \le 4/27$ on trace-free norm-2 triples with equality characterization, the 13 pairwise mutually unbiased frames over $\mathbb{Q}(\sqrt{3})$ (explicitly noting that the maximum 13 was already known in prior literature, while the determinant law $54\Phi_8(g,h,k) = \det(g,h,k) \bmod 3$ over all 286 triples, stabiliser orders 1/27/108/648, smooth 12-manifold of unbiased fourth frames, exact four-frame maximal extensions and non-existence of five pairwise maximal frames are established here).
     - Exact Glennie $G_9$ identities ($G_8 = 2\nabla_C Q_8$, $\langle G_9, I\rangle = 6Q_8$, $\langle G_9, A\rangle = 4\operatorname{tr}(A)Q_8$, $\langle G_9, B\rangle = 4\operatorname{tr}(B)Q_8$, $\langle G_9, C\rangle = 0$), multidegree $(3,3,3)$ uniqueness of $Q_8$ among $F_4$-invariants vanishing on quaternionic triples (and explicit counterexample at higher degree), exact $\sup\langle G_9,I\rangle = 8/9$ and $\sup\|G_8\|^2 = 32/81$, and the exact lower bound $\sup\|G_9\|^2 \ge (50053 + 95489\sqrt{2329})/6718464 \approx 0.693362$ (explicitly and honestly tagged: lower bound proved exactly, equality is a numerical conjecture only), plus coordinate-free two-term formulas for $Q_8$.
     - Exact reproducible verification commands (`python3 -I -B run_r4.py`, `python3 -I -B run_r4.py --check`, `sha256sum -c SHA256SUMS.txt`).
3. **Re-Seal and Verify Staged Study (Mandatory Zero-Failure Gate):**
   - Inside `studies/j3o-g9-octonionic-mubs/`, run:
     - `python3 -I -B run_r4.py` (must exit 0, `113/113` checks, `182/182` mutants killed, `335/335` sweeps, `5/5` CLI cases exit 2, 3x R4 byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts / inexact literals / true divisions in `EXACT_PY`).
     - `python3 -I -B run_r4.py --check` (must exit 0).
     - `sha256sum -c SHA256SUMS.txt` (all files `OK`).
   - Run leak scan across ALL files in `studies/j3o-g9-octonionic-mubs/`:
     `rg -n "OPUS|opus|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|REAUDIT" studies/j3o-g9-octonionic-mubs/`
     MUST return ZERO matches!
   - Run `verify_apros_gate.py --dupes --strict` on `studies/j3o-g9-octonionic-mubs/README.md` (`0/0` required!). Also check `MANUSCRIPT.md` has zero internal IDs/host paths/model names (keep mathematical typography intact).
4. **Push Branch, Open PR, and Post `#54` Breakthrough Comment:**
   - Commit cleanly on `study/j3o-g9-octonionic-mubs` and push to `origin`.
   - Draft PR body in `/tmp/pr_j3o_g9_body.md` and `#54` comment in `/tmp/issue54_j3o_g9_comment.md`; run `verify_apros_gate.py --dupes --strict` (`0/0`) and leak scan (`NONE`) on BOTH before posting!
   - Open PR on `Foundation-0/math0` (`gh pr create --base main --head study/j3o-g9-octonionic-mubs ...`).
   - Post the comment on `Foundation-0/math0#54` linking the new PR.
   - Fetch the LIVE PR body (`gh pr view <num> --json body -q .body > /tmp/live_pr_j3o_g9.md`) and LIVE comment body, and re-run `verify_apros_gate.py --dupes --strict` (`0/0`) + leak scan (`NONE`) on BOTH live texts!
5. **Fresh-Clone End-to-End Verification & Cleanup:**
   - Clone `Foundation-0/math0` branch `study/j3o-g9-octonionic-mubs` into `$HOME/.cache/pr_stage/math0_j3o_g9_mubs_verify/`.
   - Run `sha256sum -c SHA256SUMS.txt` AND `python3 -I -B run_r4.py --check` AND `python3 -I -B verify_j3o_g9_mubs.py` (`113/113`) inside the fresh clone!
   - Remove ALL temporary/staging directories (`$HOME/.cache/pr_stage/math0_j3o_g9_mubs`, `$HOME/.cache/pr_stage/math0_j3o_g9_mubs_verify`, and `/tmp/*j3o_g9*.md`) and confirm `STAGING_DELETED_OK`.
6. **Write Delivery Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/SHIP_PR_RECEIPT.md` recording:
     - Public PR URL & commit SHA
     - `Foundation-0/math0#54` comment URL
     - Exact fresh-clone verification output (`113/113` checks, `182/182` mutants, `335/335` sweeps, `3x R4` PASS, `SHA256SUMS` OK)
     - Staged AND live `verify_apros_gate.py --dupes --strict` outputs (`0/0`)
     - Leak scan result (`NONE`)
     - `STAGING_DELETED_OK`
