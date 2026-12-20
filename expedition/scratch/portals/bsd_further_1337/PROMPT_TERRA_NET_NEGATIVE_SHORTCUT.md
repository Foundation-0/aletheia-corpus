# LPI-191 Find, Implement & Lean-Verify a Real Net-Negative-Line / Net-Negative-Module Shortcut in `1337isnot1337/bsd-further`

You are operating from `[REDACTED_SECRET:unix_home_path]/Projects/expedition` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` (`main`, `7dea51c0`, Lean `v4.34.1`, **9,608 `.olean`s ALREADY WARMED** in `.lake/`).

**CRITICAL BUILD & HYGIENE RULES:**
- **NEVER run `lake clean`, `lake update`, `lake exe cache get`, or bare `lake build`!** Preserve `.lake/`!
- ONLY run targeted `lake build <Module>`, `scripts/check-imports.sh main`, `lean --run checks/Closure.lean`, and `#print axioms`.
- **STRICT EXCLUSION:** Do NOT touch ANY file listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/excluded_files.txt` or `shared_costs_files.txt` (zero overlap with open PR `#4` `shared-costs` or any other open PR!).
- Do NOT push or open PRs. Author & committer MUST be `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- Follow `CONTRIBUTING.md` strictly: preserve upstream copyright/notices and add the exact upstream-change comment format from `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean` on any modified upstream file! ZERO `sorry`/`admit`/`axiom`/`native_decide`, ZERO `/home/` leaks, ZERO internal IDs, ZERO model/CLI names, ZERO `Co-Authored-By`.

## Step 1 — Fast Automated Structural Bottleneck Scan (< 30 seconds)
Write and run a quick one-off Python script (using `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) inside `scratch/portals/bsd_further_1337/` that:
1. Parses `lean --run checks/Closure.lean . --list` (or the import graph rooted at `WeakBSD.lean`) to get all reachable modules, their exact line counts, their in-degree (number of callers in the closure!), and their exclusive subtree line count (how many lines/modules become unreachable if a single module or small helper layer is bypassed/shortened!).
2. Excludes every path in `excluded_files.txt` and `shared_costs_files.txt`.
3. Prints the Top 20 highest-leverage targets with **low in-degree (1–3 callers)** AND **large exclusive line count (150–5,000+ lines)** OR **large standalone lemma files (>= 200 lines) with pure Mathlib / elementary algebra / combinatorics / finite-sum / polynomial / matrix / quadratic-form proofs**!
4. Also inspects `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean` to see the exact style of upstream-modification header and structural proof-shortening that `1337isnot1337` loves.

## Step 2 — Pick ONE Highest-Leverage Real Shortcut & Build + Verify It!
Choose the **single cleanest, mathematically sharpest, highest-savings** target outside `excluded_files.txt` where you can achieve a **genuine net-negative line delta (target: at least `-100` to `-1,000+` lines and/or `-1` or more whole modules removed from the `WeakBSD` import closure!)** — e.g.:
- Replacing an oversized/roundabout lemma or multi-file algebraic/combinatorial/number-theoretic detour with a direct, crystal-clear, mathematically tighter Lean proof (deleting redundant helper files/defs cleanly so `scripts/check-imports.sh main` reports **ZERO unreachable tracked modules** and a **strictly negative line/byte/module delta**!).
- **IMPORTANT:** If you delete a file from the import closure, `git rm` it cleanly so `scripts/check-imports.sh main` does NOT flag it as an unreachable tracked module!

## Step 3 — Branch, Targeted Lean Build, Caller Replay, CI Check & Patch Export
1. Create a descriptive branch from `main` (e.g., `refactor/<short-descriptive-name>`).
2. Implement the shortcut cleanly with the required upstream modification notice header.
3. Run targeted `lake build <ModifiedModule>` AND targeted `lake build <EveryDirectCaller>` (`git grep -F 'import <Module>' -- OAI`) — ALL MUST exit `0` with **0 warnings**!
4. Run `#print axioms` on every modified/called public theorem confirming ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
5. Commit cleanly (author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
6. Run `scripts/check-imports.sh main` — MUST exit **`0`**, with **ZERO unreachable tracked modules**, **ZERO comparator changes**, and a **STRICTLY NEGATIVE line/byte (and ideally module) delta**!
7. Export `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/04_deep_closure_shortcut.patch` via `git format-patch -1 --stdout`.
8. Run leak scan (`rg`) over `ready_prs/04_deep_closure_shortcut.patch` confirming `RG_EXIT=1`.
9. Checkout back cleanly to `main` (preserving `.lake/`!).

## Step 4 — Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_DEEP_SHORTCUTS.md` with:
- Branch name, commit SHA, patch path,
- Exact `scripts/check-imports.sh main` output (exact `-M` modules, `-N` lines, `-B` bytes delta, RC=0!),
- Exact mathematical explanation of what became unnecessary (matching `CONTRIBUTING.md`'s *"Explain the step that became unnecessary"*!),
- Targeted `lake build` + all direct callers RC & timings, `#print axioms` exact output,
- Confirmation of zero overlap with `excluded_files.txt` / `shared_costs_files.txt`, upstream notice compliance, and `RG_EXIT=1`.
