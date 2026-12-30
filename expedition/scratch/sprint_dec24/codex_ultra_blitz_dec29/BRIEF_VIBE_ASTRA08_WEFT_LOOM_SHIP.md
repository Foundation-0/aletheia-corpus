# Mission: Ship Verified Spinor-Loop & Chiral-LLG Exact-Operator Audit (`verify_evaccorp_operators.py` + Counterexamples) to `Moissanite-Labs/weft-loom`

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), low RAM, zero GPU, zero Lean builds. Stage all repo clones strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete staging directories after fresh-clone verification.

## Primary T^0 Source Files
Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra08_evaccorp_spinor_hexode/`
- `ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` (read targeted slices for exact numbers, formulas, verdicts, and counterexamples)
- `verify_evaccorp_operators.py` (stdlib-only exact rational + FP64 verifier, zero external dependencies, 36 mutations/counterclaims rejected)
- `run_r4.py`, `r4_receipt.txt`, `stage2_pilot.py`, `s7_probe.txt`, `s7_weights.txt`, `cpu_ref.txt`, `s7_cpu.cpp`, `replay_hex.sh`, `INPUT_SHA256SUMS`
- NEVER include `.log` files, `.zip` archives, weights, or any raw third-party repo clones!

## Mandatory External Writing Gate (`apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- Every published `README.md`, staged PR body, and re-fetched live PR body MUST pass:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` failures and `0` warnings!
- **STRICTLY FORBIDDEN** in ANY committed file, filename, comment, commit message, branch name, or PR body:
  - Internal IDs (`ASTRA-8`, `ASTRA-*`, `OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `Door *`, `Braid *`, `Savant`)
  - Em dashes (`—` or `–` as prose dashes), `@`-mentions, `/home/<user>` paths, model/vendor/CLI names
  - Overclaiming beyond Law-4 evidence! Be crystal clear about EVERY verdict:
    1. **Hopf stability wall (`SHARPENED`):** exact signed linear crossing on an invariant plane and sharp robust lower bound on products of two-spheres $(S^2)^C$.
    2. **Equilibrium cancellation (`PROVED_WITH_STRONGER_HYPOTHESIS` + adjoint-sign fix):** exact iff the specified generator is positive-stable, and the true transpose flips the precession sign! Universal precession acceleration is **falsified** (on the same non-normal S7-proxy example, settling time moves from `17.75` to `5.375`/`7.375` for the favourable sign vs `42.50` for the opposite sign; the written integral in external issue feedback had the sign reversed).
    3. **Antipode-safe residual `R_+(s, H) = ||s x H||^2 + [max(0, -s.H)]^2` (`FALSIFIED_COUNTEREXAMPLE` as a trapping cure):** by Lagrange's identity, `R_+ = ||H||^2` is identically constant across the entire negative hemisphere `s.H < 0`, leaving every antipodal spin with zero tangent gradient! Wrong stops drop `9 -> 0` as a stopping check, but gradient descent leaves `51/96` ($S^2$) and `56/96` ($S^3$) starts trapped in the wrong hemisphere (identical to naive `R_0`), whereas smooth alignment tilt `1 - s.H_hat` drops trapping to `1` (only the measure-zero exact antipode).
    4. **Conformal `Spin+(D,1)` Möbius integrator (`PROVED_EXACT`):** exact rational $S^{D-1}$ norm preservation verified in $\mathbb{Q}$ across $D \in \{2,3,4,8,16,64\}$.
    5. **Causal block-triangular spectrum (`PROVED_EXACT`):** finite block-triangular spectrum holds, while transient gain and nonlinear contraction do not follow automatically.
    6. **Released HexODE S7 champion contraction (`PARTIAL` / Euclidean Stage B `FALSIFIED_COUNTEREXAMPLE`):** CPU replay shows Stage A `16/16 < 0.82` and Stage B `15/16`, with a direct empirical counterexample on validation board 14 where a pair of Stage 2B inputs separates by **`1.81x` in one tick** despite paper-style directional gain `0.709`.
    7. **Peel-to-PRNG as physical identification (`FALSIFIED_COUNTEREXAMPLE`):** intervention sensitivity is measurable, while physical uniqueness fails without identifiability and excitation.
- Inspect `verify_evaccorp_operators.py`, `run_r4.py`, `stage2_pilot.py`, `s7_cpu.cpp`, `replay_hex.sh` before copying: scrub any internal IDs (`ASTRA`, `Door`, `LPI`, `SOP`) or `/home/` paths if any appear in comments/headers (preserving exact math and re-running `3x R4`!).
- End the PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`

## Execution Steps
1. Clone `https://github.com/Moissanite-Labs/weft-loom.git` into `$HOME/.cache/pr_stage/weft_spinor_operator_audit/`.
2. Check existing branches, open PRs (`gh pr list -R Moissanite-Labs/weft-loom`), and study layout (`studies/`).
3. Create branch `feat/spinor-llg-operator-audit` off `main`.
4. Populate `studies/spinor-llg-operator-audit/` with:
   - `README.md` (`apros 0/0`, zero internal IDs, clean summary table of all verdicts, exact counterexamples, and proposed signed-preconditioning GPU pilot)
   - `verify_spinor_llg_operators.py` (copied from `verify_evaccorp_operators.py`, clean of any internal IDs/host paths)
   - `run_r4.py` (updated if filename changed, zero internal IDs/host paths)
   - `stage2_pilot.py`, `s7_cpu.cpp`, `replay_hex.sh`, `s7_probe.txt`, `s7_weights.txt`, `cpu_ref.txt`, `INPUT_SHA256SUMS` (verify zero host paths/internal IDs!)
   - Run `3x R4` exact parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `verify_spinor_llg_operators.py`, RC=0, 0-byte stderr, byte-identical stdout, 36 mutations/counterclaims rejected!), save `R4.txt`.
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.
5. Run `verify_apros_gate.py --dupes --strict` on `README.md` and staged PR body (`0/0` required!).
6. Commit cleanly, push branch (standalone `git push`), and open PR on `Moissanite-Labs/weft-loom` (standalone `gh pr create`, cross-referencing `Moissanite-Labs/kernels#91` and `Moissanite-Labs/holosphere#37` where relevant).
7. Fresh-clone verify in `$HOME/.cache/pr_stage/weft_spinor_verify/`: run `sha256sum -c SHA256SUMS`, `3x R4` on `verify_spinor_llg_operators.py`, fetch live PR body via `gh pr view` and verify `apros --dupes --strict 0/0`, then delete BOTH staging clones!
8. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra08_evaccorp_spinor_hexode/WEFT_SPINOR_AUDIT_PR_RECEIPT.md` (`<= 35` lines) recording PR URL, commit SHA, file count, `3x R4` stdout SHA-256, `SHA256SUMS` check, and `apros 0/0` checks.
