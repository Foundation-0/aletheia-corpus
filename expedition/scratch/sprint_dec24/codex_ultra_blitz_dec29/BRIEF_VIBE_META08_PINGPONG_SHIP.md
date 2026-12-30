# Vibe Flash Ping-Pong Critic + math0 PR Shipper: Universal Pure-Init Lean 4.37.1 Certificate Kernel (`CoreCertKernel.lean`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta08_universal_pure_init_lean_kernel`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META08_UNIVERSAL_PURE_INIT_LEAN_KERNEL_REPORT.md`, `CoreCertKernel.lean`, and the Python verification scripts in the workspace.
Write `PINGPONG_CRITIQUE_META08.md` (concise, sharp, concrete) covering:
1. **Non-Vacuity & Exactness Audit**: Verify that all 8 algebraic engines (64 theorems) and all 10 short domain applications (<10 lines each) are genuinely non-vacuous, contain zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and actually enforce sound certificate semantics rather than tautological wrappers.
2. **Corpus Audit & Missing Engine Hunt**: Review the two corrected assumptions from the 13-file (`528`-theorem) corpus audit. Which theorem families across our wave (e.g., `META-05` PDE/information inequalities, `META-07` cyclotomic/Ramanujan, `CLOUD-U16` mod-3 Farkas duals, `Door 71/76` circuit-level qLDPC distance, `constantterm/gln` jet filtrations) are ALREADY covered by the 8 engines vs which need a **9th or 10th engine**? Give exact Lean signatures for the highest-ROI missing engine(s)!

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta08` (NEVER `/tmp`!). Create branch `feat/universal-pure-init-cert-kernel`.
2. Check existing `studies/` layout in `Foundation-0/math0` and stage ONLY clean study deliverables into `studies/universal-pure-init-cert-kernel/` (include `CoreCertKernel.lean`, verification scripts, `lakefile.lean`, `lean-toolchain`, data/receipts, `SHA256SUMS`, and a clean `README.md`; exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META08.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed comments/docs (re-verify after any edit!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run the Python verifier under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`), confirming byte-identical parity and all mutations rejected.
   - Run Lean build & fresh kernel replay via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CoreCertKernel'`
     (confirm `RC=0`, `0` sorry/admit/axiom/native_decide/unsafe). Delete `.lake/` and `lake-manifest.json` before `git add`.
   - Regenerate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`).
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/math0-meta08`, and write `MATH0_META08_PR_RECEIPT.md` in the workspace.
