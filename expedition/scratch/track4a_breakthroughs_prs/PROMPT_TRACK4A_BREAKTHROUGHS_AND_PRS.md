# Track 4A — Rebase Aletheia PR #171, Run `2O` (`ord=8`) Probe, Why-Peel, & Ship `math0`/`ramanujan`/`fractals`/`siliquant` PRs

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track4a_breakthroughs_prs/`
**Repo Target Map (already collected):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track4b_aletheia_pr_map/REPO_TARGET_MAP.md`
**Mandatory writing gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing ANY README, PR description, or GitHub issue comment! Follow Raz's voice + `LPI-306` Dual-Layer style (plain-English human overview alongside exact technical/agent receipts), ZERO internal IDs (`Track S*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`AUDIT-*`/`KG-*`) in public GitHub text/code, ZERO `/home/<user>` paths, ZERO secrets, ZERO `__pycache__`.
**Host Lean guard:** Wrap ALL `lake build` / `leanchecker` commands in `flock /tmp/aletheia_lean_build.lock`!

## Step 1 — Cleanly Rebase `Foundation-0/aletheia` PR #171 (`feat/claims-lock-and-planted-faults`)
1. PR #171 (`https://github.com/Foundation-0/aletheia/pull/171`) currently has a merge conflict in `aletheia/cli.py` because `origin/main` is +51 commits ahead.
2. Create an isolated worktree `/tmp/wt_aletheia_rebase` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (do NOT touch the dirty working tree of `aletheia-s168-velocity-engine`!).
3. Fetch `origin/main`, rebase `feat/claims-lock-and-planted-faults` onto `origin/main`, cleanly resolve `aletheia/cli.py`, run `pytest` on `tests/test_claims_lock_r5.py` + full test suite in all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), verify zero regressions, `git push --force-with-lease origin feat/claims-lock-and-planted-faults`, verify `gh pr view 171 --repo Foundation-0/aletheia --json mergeable,state` shows `MERGEABLE`, remove `/tmp/wt_aletheia_rebase`, and post a concise update on `Foundation-0/aletheia` issue `#110`.

## Step 2 — Execute `KG-KM-2` (`2O`, $|2O|=48$, `ord=8`) + Lean 4 + SOP-27 Why-Peel
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/verify_kromemint_n2_seam.py` and `SOP27_WHY_PEEL_MLC_AND_KROMEMINT_NEON.md` (Part 2, Nuggets #2 & #4).
2. Extend our LIVE N2 Discovery (`M042/M043`: $S_4$ falsifies golden-ratio uniqueness with exact SNF `[2^n-1]^3` hitting all odd $p^e$; $2T=SL_2(\mathbb{F}_3)$ discovers `ord=4` central-parity superselection & `ord=6` Hasse–Artin $p=7$ exclusion) to the binary octahedral group **$2O$ (`|2O|=48`, `ord=8`)**:
   - Compute exact-$\mathbb{Z}$ Smith Normal Form / torsion prime spectrum across all `ord=8` (and `ord=4, 6`) element pairs in $2O$ (zero floats, zero bare asserts, R4 3-mode pass!).
   - Does `2O` at `ord=8` confirm the exact 3-condition `(C1+C2+C3)` bedrock or reveal a 4th arithmetic obstruction?
   - Formalize the verified finite-group $S_4$/$2T$/$2O$ exact arithmetic theorem in standalone zero-Mathlib Lean 4 (`leanchecker --fresh RC=0`, wrapped in `flock /tmp/aletheia_lean_build.lock`).
   - Write **`SOP27_WHY_PEEL_KROMEMINT_2O.md`** with Layers 1–4 Why-Peel + T1–T4 False-Bedrock certificate!

## Step 3 — Ship Verified Breakthroughs to Our Canonical Org Repos (Clean Worktrees `/tmp/wt_*`, Deleted After Push!)
1. **`Foundation-0/math0` PR (`feat/polygonal-l28-and-binary-polyhedral-torsion`):**
   - Create isolated worktree `/tmp/wt_math0_c1_km` from `[REDACTED_SECRET:unix_home_path]/Projects/math0` off `origin/main` (check folder layout first so we match repo conventions cleanly and don't collide with `feat/zeta-simple-or-double-record`!).
   - Add two clean, self-contained, dual-layer (`README.md` + `AGENT_CONTEXT.md`) modules:
     - **Fermat's Exact Polygonal Multiplicity (`L(28) = 14,189,300,403,201`):** copy clean verified files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/` (zero-Mathlib Lean 4.37.1 proof, `sieve_l28.c` source — NO ELF binaries!, R4 exact-$\mathbb{Z}$ verifier, `SOP27_WHY_PEEL_STRIKE_C1.md` rewritten cleanly with zero internal IDs/host paths, honoring Husnain Raza's 2024 OEIS upper bound).
     - **Binary Polyhedral Torsion & Golden-Ratio Uniqueness Falsification (`S_4`, `2T`, `2O`):** exact-$\mathbb{Z}$ R4 verifier (`verify_kromemint_n2_seam.py` + `2O` extension), zero-Mathlib Lean 4 proof, and `SOP27_WHY_PEEL_KROMEMINT_2O.md` (clean public prose, zero internal IDs).
   - Open PR on `Foundation-0/math0` and post a concise `apros` breakthrough update on `Foundation-0/math0` issue `#54`. Remove `/tmp/wt_math0_c1_km`.
2. **`Foundation-0/ramanujan` PR (`feat/reversible-circuit-alternating-parity-wall`):**
   - Create isolated worktree `/tmp/wt_ramanujan_000115` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/ramanujan` off `origin/main`.
   - Package our verified `000115` exact-$\mathbb{Q}$ FWHT `gap(t=1) = 3/n` + exact $A_{2^n}$ parity obstruction (`gap = 0` for $t \ge 2^n - 1$, $n \ge 4$; exhaustive `161,280`-gate verification at $n=4$) + Ramanujan comparison from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c2_cryptonotes_n0/` (clean dual-layer README + R4 verifier + clean Why-Peel, zero internal IDs/host paths).
   - Push & open PR on `Foundation-0/ramanujan`. Remove `/tmp/wt_ramanujan_000115`.
3. **`Foundation-0/fractals` PR (`feat/zphi-inert2-ramified5-obstructions`) + `Moissanite-Labs/siliquant` Issue `#140` Note:**
   - Create isolated worktree `/tmp/wt_fractals_zphi` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/fractals-pr60-mult-farkas-dsi` off `origin/main`.
   - Package `M037+031` ($\mathbb{Z}[\phi]$ inert $p=2$ / $\mathbb{F}_4$ $S^1$ vs $S^3$ `112/120` 2-adic escape + ramified $p=5$ exact $25^k$ commutator denominators $k=1\dots 8$) with clean R4 verifier + dual-layer README + Why-Peel; push & open PR on `Foundation-0/fractals`. Remove `/tmp/wt_fractals_zphi`.
   - Post a concise `apros` note on **`Moissanite-Labs/siliquant` Breakthrough Tracker `#140`** recording (a) `000071` lattice-PKE covering-radius crossover ($3d^{0.75} > 2$ at all $d \le 128$, $n^* = 333..549$, finite-size `E8` `1.2460x` bar) and (b) the $\mathbb{Z}[\phi]$ ramified $p=5$ exact $25^k$ non-commuting boost denominator obstruction against dyadic boost closure!
4. **Collaborator Convergence Check (`1337isnot1337/solved-conjectures`):**
   - Read-only check (`gh` / API) whether any open problem/PR in `1337isnot1337/solved-conjectures` directly intersects Fermat polygonal multiplicity `L(28)`, binary polyhedral torsion ($S_4$/$2T$/$2O$), or reversible-circuit parity. Record exact finding in `SUMMARY_TRACK4A.md` (do NOT spam unrelated threads; only flag genuinely matching problems!).

## Step 4 — Write Compact Summary (`SUMMARY_TRACK4A.md`, STRICTLY <= 28 lines!)
Must include: `aletheia` PR `#171` rebase + `MERGEABLE` status, `2O` (`ord=8`) exact mathematical verdict + Lean `RC=0`, every PR URL + issue comment URL (`math0`, `ramanujan`, `fractals`, `siliquant #140`, `aletheia #110`), and collaborator `1337isnot1337` convergence verdict.
