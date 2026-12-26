# Track 4A Finishing Pass — Pure Math `2O` (`ord=8`) Formalization, Why-Peel & `math0`/`ramanujan`/`fractals` PRs

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track4a_breakthroughs_prs/`
**Already completed on disk (DO NOT redo Step 1!):**
- `Foundation-0/aletheia` PR `#171` ALREADY cleanly rebased + pushed + `aletheia #110` updated (`posts/aletheia_110_url.txt` — just include the exact URL and `mergeable` check in `SUMMARY_TRACK4A.md`!).
- `work/` ALREADY contains your completed $2O$ exploration scripts & JSON outputs (`o2lib.py`, `fastsnf.py`, `explore_ord{3,4,6,8}.json`, `excl.py`, `verify_kromemint_n2_seam.py`)!
**Mandatory writing gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing any README, PR description, or GitHub issue comment! Follow Raz's voice + `LPI-306` Dual-Layer style (plain-English human overview alongside exact technical/agent context), ZERO internal IDs (`Track S*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`AUDIT-*`/`KG-*`) in public GitHub prose/code, ZERO `/home/<user>` paths, ZERO secrets, ZERO `__pycache__`.
**Host Lean guard:** Wrap ALL `lake build`/`leanchecker` commands in `flock /tmp/aletheia_lean_build.lock`.

## Exact Remaining Steps (Budget ~10-11 minutes total!)
1. **Finalize `2O` (`|2O|=48`, `ord=8`) Exact-$\mathbb{Z}$ Verifier, Lean 4 Proof & SOP-27 Why-Peel (`SOP27_WHY_PEEL_KROMEMINT_2O.md`):**
   - Inspect your computed results in `work/explore_ord{3,4,6,8}.json` and `work/excl.py`.
   - Package a clean, fast R4 3-mode Python verifier (`verify_binary_polyhedral_torsion.py`, zero floats, zero bare asserts; verify exit 0 & byte-identical receipts across `python3 -I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3`) covering $S_4$, $2T$, and $2O$!
   - Write & verify a standalone zero-Mathlib Lean 4.37.1 proof (`BinaryPolyhedralTorsion.lean`, `0 sorry`, standard axioms only, `leanchecker --fresh RC=0` under `flock /tmp/aletheia_lean_build.lock`) certifying the exact arithmetic / algebraic identities for $S_4$, $2T$, and $2O$!
   - Write **`SOP27_WHY_PEEL_KROMEMINT_2O.md`** with plain-English Layer 1 + Layers 1–4 Why-Peel + T1–T4 False-Bedrock certificate (explicitly stating whether `2O` at `ord=8` confirms the 3-condition `(C1+C2+C3)` bedrock or reveals a 4th arithmetic obstruction!).
2. **Ship 3 Clean Org PRs (Isolated Worktrees `/tmp/wt_*`, Deleted After Push!):**
   - **`Foundation-0/math0` PR (`feat/polygonal-l28-and-binary-polyhedral-torsion`):**
     - Worktree `/tmp/wt_math0_c1_km` from `[REDACTED_SECRET:unix_home_path]/Projects/math0` off `origin/main` (check folder layout cleanly; do NOT touch `zeta` folders).
     - Add two clean dual-layer (`README.md` + `AGENT_CONTEXT.md`) modules:
       (a) Fermat's Exact Polygonal Multiplicity `L(28) = 14,189,300,403,201` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/` (zero-Mathlib Lean 4.37.1 proof, `sieve_l28.c` source — NO ELF binary!, R4 verifier, clean public Why-Peel crediting Husnain Raza's 2024 OEIS upper bound).
       (b) Binary Polyhedral Torsion ($S_4$, $2T$, $2O$) with `verify_binary_polyhedral_torsion.py`, `BinaryPolyhedralTorsion.lean`, and clean public Why-Peel.
     - Push & open PR on `Foundation-0/math0`, post a concise `apros` breakthrough comment on `Foundation-0/math0` issue `#54`, and delete `/tmp/wt_math0_c1_km`.
   - **`Foundation-0/ramanujan` PR (`feat/reversible-circuit-alternating-parity-wall`):**
     - Worktree `/tmp/wt_ramanujan_000115` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/ramanujan` off `origin/main`.
     - Package our verified `000115` exact-$\mathbb{Q}$ FWHT `gap(t=1) = 3/n` + exact $A_{2^n}$ alternating-group parity obstruction (`gap = 0` for $t \ge 2^n-1$, $n \ge 4$; exhaustive `161,280`-gate verification at $n=4$) + Ramanujan comparison from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c2_cryptonotes_n0/` (clean dual-layer README + R4 verifier + clean Why-Peel).
     - Push & open PR on `Foundation-0/ramanujan`; delete `/tmp/wt_ramanujan_000115`.
   - **`Foundation-0/fractals` PR (`feat/zphi-inert2-ramified5-obstructions`):**
     - Worktree `/tmp/wt_fractals_zphi` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/fractals-pr60-mult-farkas-dsi` off `origin/main`.
     - Package the $\mathbb{Z}[\phi]$ prime-splitting obstruction (inert $p=2 / \mathbb{F}_4$ blocking $S^1$ while `112/120` 600-cell vertices escape on $S^3$; ramified $p=5$ forcing exact $25^k$ commutator denominators $k=1\dots 8$) with clean R4 verifier + dual-layer README + clean Why-Peel.
     - Push & open PR on `Foundation-0/fractals`; delete `/tmp/wt_fractals_zphi`.
3. **Collaborator Convergence Check (`1337isnot1337/solved-conjectures`):**
   - Quick read-only check whether any open problem/PR on `1337isnot1337/solved-conjectures` matches Fermat polygonal multiplicity (`L(28)`) or binary polyhedral torsion (`S_4/2T/2O`). Log exact finding in `SUMMARY_TRACK4A.md` (do not spam unrelated issues!).
4. **Write `SUMMARY_TRACK4A.md` (STRICTLY <= 28 lines!):**
   - `aletheia` PR `#171` status + `#110` comment URL, exact `2O` (`ord=8`) mathematical verdict + Lean `RC=0` + R4 receipt, PR URLs for `math0` (+ `#54` comment), `ramanujan`, and `fractals`, and `1337isnot1337` convergence verdict.
