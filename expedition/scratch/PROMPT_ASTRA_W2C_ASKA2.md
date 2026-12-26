You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 2C Strike 2: Second Flagship `aska-physical` Org Deep Strike (Non-`optifab`)**.

CONTEXT ON DISK:
- In Wave 1A Strike 3, you completed a full SOP-9 inventory of `aska-physical` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ASKA_PHYSICAL_INVENTORY_DEC11.md` (`14` active repos, `13` public, `49` non-main heads, `10` open PRs, `48` open issues) and solved `aska-physical/optifab` Issue `#11` with `18/18 []` Lean `4.36.0` proofs and exact rational primal/dual flow certificates.
- Now select the **SECOND highest-impact open physical-engineering / verified-control / hardware-contract / geometric-physics problem** in the `aska-physical` organization (strictly **NOT `optifab`** — pick the strongest distinct public repo from `ASKA_PHYSICAL_INVENTORY_DEC11.md` that has a concrete, unsolved open issue or sharp mathematical/physical verification gap!).

MISSION & WORKSPACE:
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ASKA_PHYSICAL_INVENTORY_DEC11.md` and inspect your chosen target `aska-physical/<repo>` (checking all non-`main` branches and open PRs per SOP-9 to ensure zero duplication and clean merge-tree compatibility!).
2. Clone cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-aska2/<repo>` on a fresh local branch `feat/astra-w2c-<slug>` (commit locally; do NOT push or open PR; do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-aska`).
3. Deliver a **complete, self-contained mathematical + formally verified + software-tested engineering solution**:
   - **Exact Physical-Contract Mathematics & Certificate:** Formulate the exact physical/control/thermodynamic/geometric invariant or feasibility envelope in exact arithmetic (exact rationals/integers, zero floating-point handwaving on safety bounds).
   - **Pure-`Init` Lean `4.36.0` Formal Verification (`[]` axioms, `0` unused `Prop` binders):** Prove the core safety, optimality, conservation, or impossibility/witness certificate theorems, verified by locked `lake build` and `leanchecker --fresh` under `flock -w 900 /tmp/astra_lean_pool.lock` (`CUDA_VISIBLE_DEVICES=""`).
   - **Independent Zero-Shared-Code Oracle (`3x -I -B`, zero bare `assert`s) + Adversarial Mutation Suite:** Verify exact parity across seeded scenarios, boundary-perturbation counterexamples (e.g., $2^{-k}$ infeasibility boundary), and `100%` mutant kill rate (plus C11 kernel/verifier with UBSan if appropriate for the target repo).
   - **Honest Law-4 Scope Accounting:** Clearly separate mathematical/checker guarantees from unmodeled physical assumptions and hardware sign-off.

STRICT VERIFICATION & RULES:
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` RAM, `flock -w 900 /tmp/astra_lean_pool.lock` on all Lean commands.
- Zero paid APIs, zero pushes, zero new GitHub repos, zero internal IDs or `/home/<user>` paths in committed files.
- Write compact `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2C_ASKA2_DEC11.md` naming the selected `aska-physical/<repo>` and issue/gap solved, commit hash, verbatim equations/theorems, Lean `[]` axiom & Prop-binder audit, `3x -I -B` oracle & mutant-kill counts, Law-4 caveats, and SHA-256 hashes.
