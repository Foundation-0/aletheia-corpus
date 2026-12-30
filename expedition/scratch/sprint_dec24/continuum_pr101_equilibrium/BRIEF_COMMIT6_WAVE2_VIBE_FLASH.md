# Task: Ship Wave-2 Peer Audit as Commit #6 on `Foundation-0/continuum#103` + Live Ping-Pong Replies on `#102` & `#104`

You are a CPU/git/network-only shipping worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
- **STRICTLY DO NOT RUN** `lake`, `lean`, `leanchecker`, or any GPU workload!
- **NEVER touch** any file belonging to `#101` (`README.md`, `sources/`), `#102` (study root files, workflows), `#104` (`connections/`), or our own `analysis/lean4/`! All repo edits MUST stay strictly inside `studies/entropic-madelung-equilibrium/analysis/`.
- **Disk hygiene (`/home` has ~26 GiB free):** Use a clean shallow clone (`git clone --depth 1 --single-branch -b wip/entropic-madelung-obstructions-and-peel https://github.com/Foundation-0/continuum.git ...`) under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_commit6/` and **DELETE `ship_work_commit6/` completely** after confirming remote push + comment URLs!

## Verified Source Materials (Read-Only)
All four zero-shared-code scripts, R4 runner, and report are at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave2/`:
- `sum_rule_wald.py`
- `steady_flux_ds.py`
- `dirac_torsion_wallstrom.py`
- `coarse_graining_multistep.py`
- `run_r4.py`
- `OPUS56_PR104_PHYSICS_WAVE2_REPORT.md`
- `receipts/r4.json` (and `.txt` receipts — verify against fresh in-clone runs!)
- **DO NOT ship** `opus56_wave2.log`, `RefinedDefect_witness_candidate.lean.txt`, or any host paths.

## Exact Execution Steps
1. **Live Check on `#102`, `#104`, `#103` First:**
   - Use `gh api` to check if `orda-aska` pushed any new commits or comments on `#102`, `#104`, or `#103` after `10:13Z` (`c0f35dab` on `#104`, `89289def` on `#102`), AND confirm CI status on `#103` Commit #5 (`3fea2df4`). Note any new peer updates in your comments so ping-pong stays 100% responsive!
2. **Stage `studies/entropic-madelung-equilibrium/analysis/peer_audit_wave2/` in `ship_work_commit6/`:**
   - Copy `sum_rule_wald.py`, `steady_flux_ds.py`, `dirac_torsion_wallstrom.py`, `coarse_graining_multistep.py`, and `run_r4.py` into `analysis/peer_audit_wave2/`.
   - Check EVERY script for: zero `/home/<user>` paths, zero internal IDs, zero model/vendor/CLI names, zero `assert` statements, clean Python 3.12 execution.
   - Re-run all 4 scripts in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` INSIDE `analysis/peer_audit_wave2/` (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`) and save a clean, host-path-free `R4.json` receipt. Confirm EVERY script exits `0`, empty stderr, byte-identical stdout across all 3 modes, and exact stdout SHA-256 parity with `opus56_wave2/receipts/r4.json`!
   - Prepare `analysis/peer_audit_wave2/REPORT.md` cleanly from `OPUS56_PR104_PHYSICS_WAVE2_REPORT.md`:
     - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
     - Remove internal verdict header (`# VERDICT: OPUS56_WAVE2_COMPLETE`), any internal paths (`peer_pr_excavation/...`, `opus56_wave2.log`), any internal IDs (`LPI-*`, `SOP-*`, `CS-*`, etc.), any model/vendor/CLI names, and any em dashes (`—`).
     - Keep all exact equations, exact counterexamples, claim ledger, numerical tables, and honest scope limits intact (note clearly that unverified search-summary links in §9 are omitted or marked as unverified leads unless directly checked — better to omit unverified search-summary URLs so zero unverified citations ship!).
     - Gate `analysis/peer_audit_wave2/REPORT.md` on `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` -> MUST return **`0 failure(s), 0 warning(s)`**!
   - Generate `analysis/peer_audit_wave2/SHA256SUMS` (sorted, all files inside `peer_audit_wave2/`), update `analysis/README.md` (adding a concise row/section for `peer_audit_wave2/`, gated `apros 0/0`), and update `analysis/SHA256SUMS` to cover `peer_audit_wave2/` too. Verify `sha256sum -c SHA256SUMS` returns **100% OK** in BOTH `analysis/peer_audit_wave2/` and `analysis/`!
   - Confirm `0` `__pycache__` directories, `0` forbidden tokens, `git status` touches ONLY files inside `studies/entropic-madelung-equilibrium/analysis/`.
3. **Commit #6 & Push to `Foundation-0/continuum#103`:**
   - Commit with `--author="shahid arifuddin <shahid@askaconsult.com>"` (ZERO `Co-Authored-By` trailers, clean message with zero forbidden tokens), push to `origin wip/entropic-madelung-obstructions-and-peel`, verify `git ls-remote`, and verify `#103` remains `draft=true`.
   - Update PR `#103` description cleanly (gating on `verify_apros_gate.py --dupes --strict` `0/0`) to include Commit #6 (`analysis/peer_audit_wave2/`).
4. **Post Live `apros 0/0` Ping-Pong Comments on `Foundation-0/continuum#104` and `#102`:**
   - Draft both comments in plain Raz prose (`apros` skill, zero em dashes, zero internal IDs/model names/host paths, exact numbers/equations, honest qualifications, no duplicate automated-posting footer since both threads already carry it — verify via `gh api` first!).
   - Gate BOTH comment bodies on `verify_apros_gate.py --dupes --strict` -> MUST return **`0 failure(s), 0 warning(s)`** BEFORE posting!
   - **Comment on `#104`:** Thank `orda-aska` for confirming our 4 fixes (`c0f35dab`) and offering `RefinedDefect.lean` (we text-audited all 5 theorems and queued witness integration into `analysis/lean4/` on the next Lean build window); link Commit #6 `analysis/peer_audit_wave2/` and summarize the 5 concrete findings on `#104`:
     1. Open question on $Z = dS/d(A/4)$: **no in general**; $Z_H = \partial S_{\mathrm{Wald}}/\partial(A/4)$ at fixed horizon fields, equal to total $dS/d(A/4)$ for Lovelock-type theories, with exact $f(R)$ vacuum counterexample $dS/d(A/4) = (3/2)Z$.
     2. §2.8 steady positive flux ($C > 0$): $V \to \infty$ holds, **but affine length remains finite** (the Cauchy horizon is not at infinite affine distance), $dv/dV$ drifts from $2\mu_0/L$ to $1/L$, and parallel-frame tidal curvature grows for $1/4 < L < 1$.
     3. $C < 0$ negative steady flux run & solved: finite-time blow-up of $W$ at $v_* = \kappa^{-1}\ln[\kappa r_-^4 p_0 / (2\beta W_- K\ell(u - u_0))]$, tied specifically to the one-sided logarithmic wall (a two-sided bounded wall stays regular).
     4. §2.7 de Sitter window: maximum at $M = 1.6\sqrt{\beta}$ is `0.28527572` (`0.2853` / `0.29` rather than `0.28`), while `< 1/2` already holds from $M = 1.27546\sqrt{\beta}$.
     5. §6.2 many-step coarse-graining: both bounds superseded by the single sharp unimprovable bound $\text{error} \le \sqrt{2 \sum m_t}$; §7 Mermin-Ho replaces integer winding only on simply connected regions (non-contractible loops keep an integer condition).
   - **Comment on `#102`:** Link Commit #6 `analysis/peer_audit_wave2/` and summarize:
     1. `DIRAC.md` §3 confirmed, with two crisp additions: between the horizons ($\Delta < 0$) the conserved quantity is $|R_1|^2 + |R_2|^2$ (not minus), and the extremal case is settled ($K(r_+) \neq 0$ extends; extreme Kerr with $K(r_+) = 0$ admits an explicit square-integrable non-smooth stationary state, so `#102`'s smooth wording stands).
     2. `TORSION.md` coefficients, signs, and theorem confirmed, with the power in the bound on $L$ proved sharp.
     3. Heads-up for the quantum flux step: with the one-sided logarithmic wall, negative steady flux ($C < 0$) ends in a finite-time blow-up rather than a bounce, whereas a wall bounded on both sides avoids blow-up.
     4. Note on `ROTATION.md` Theorem 3.4: the relabelling proof does not carry over to a rotating background, whereas the $T\cdot S$ sum rule does.
5. **Cleanup & Receipt:**
   - **DELETE `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_commit6/`** completely and check `df -h /home`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/COMMIT6_PINGPONG_RECEIPT.md` starting with `# VERDICT: COMMIT6_AND_PINGPONG_LIVE` containing exact Commit #6 SHA, staged file list, R4 3/3 bit-for-bit parity receipts, `sha256sum -c` receipts, `apros 0/0` receipts, live `#102` and `#104` comment URLs, any newly observed peer activity since `10:13Z`, `#103` Commit #5 CI final status, and cleanup receipt.
