# Ship Verified Deliverable as PR to `[REDACTED_SECRET:private_org_ref]`

Ship the audited deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/deliverable`
into `[REDACTED_SECRET:private_org_ref]` under `studies/control-stability-waterbed/` on branch `studies/control-stability-waterbed` (base `main`).

## Strict Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title and body.
- Work inside a fresh clone at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20` (remove with `chmod -R u+w` then `rm -rf` after CI passes!).
- NEVER modify the source deliverable directory. NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `python3 -I -B`.

## Exact Steps
1. **Fresh Clone & Stage:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20 && git clone --depth 1 https://github.com/[REDACTED_SECRET:private_org_ref].git [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20`
   - Create branch `studies/control-stability-waterbed` off `main`.
   - Copy all files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/deliverable/` into `studies/control-stability-waterbed/` (excluding any `.lake/`, `__pycache__/`, `.pyc`, `.html`).
2. **Pre-Commit Verification inside Staged Clone:**
   - Run `cd studies/control-stability-waterbed && sha256sum -c SHA256SUMS` -> confirm `46/46 OK` and `cmp` byte-identical to source `SHA256SUMS`.
   - Confirm 0 `.html`, 0 `.lake/`, 0 `__pycache__/`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), 0 vendor/model/CLI names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `CONTROL_STABILITY_WATERBED_REPORT.md` -> confirm `0` failures, `0` warnings each.
3. **Commit, Push & Open PR:**
   - Commit cleanly (`Add exact discrete control theory, switched-system stability, and waterbed laws study`) and push branch `studies/control-stability-waterbed`.
   - Draft crisp PR body (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20/pr_body.md`) in clean `apros` prose citing:
     - Exact path `studies/control-stability-waterbed/`
     - Exact verified numbers from `FINDINGS.md` and `lean_replay.txt`: 796 `Init`-only Lean 4.37.1 theorems across 34 modules (280 fixing certificate verdicts: 87 genuine accepted, 132 tampered rejected, 61/65 malformed refused; 18 axiom-free; `lake build --wfail` and `leanchecker --fresh` clean); independent exact Python oracle matching Lean across 1,200 random changes, all 87 kind-tag pairs, 6,331 exact small-case checks, 3 Python modes byte-identical
     - Key proven results & falsified shortcuts: Kalman controllability/observability duality & Hautus invariance (`bounded_output_hides_growth`: impulse `(1/2)^k` hiding `2^k` state growth), minimum-energy Gramian input, Stein/Schur-Cohn stability & Cayley-Tustin vs Euler (`h < 2a/(a^2+b^2)`), switched-system paradox (`[[1/2, 4/3], [0, 1/2]]` and transpose grow by `9/4` in 2 steps; dwell 4 safe vs 3 unsafe; `no_form_needed`), discrete waterbed `S + T = 1` & `loop_amplifies`, non-minimum-phase zero undershoot (`two_zeros_start_right`, `inner_zeros_can_dip`), pure-delay stability ceiling (`K^2 + K < 1`, `no_rational_ceiling`, `delay_can_help`), passivity-vs-small-gain (`passive_with_any_gain`), and Luenberger separation failure under actuator saturation (`stable_parts_cycle`: 4-point limit cycle!)
     - Law-4 novelty/scope (`N0`/`N1`, finite frequency grids, discrete-time rational systems, Python checker tested not verified)
     - Zero internal IDs, zero host paths, zero em-dashes, zero vendor/model/CLI names
     - Exact once-per-thread footer at the bottom:
       `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20/pr_body.md --dupes --strict` -> confirm **0 failures, 0 warnings** pre-post!
   - Open PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/control-stability-waterbed --title "Add exact discrete control theory, switched-system stability, and waterbed laws study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20/pr_body.md`.
4. **Live Read-Back & CI Verification:**
   - Fetch live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20/live_body.md` and run `verify_apros_gate.py --dupes --strict` -> confirm **0 failures, 0 warnings**, footer present exactly once!
   - Wait for ALL GitHub Actions checks via `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` and confirm `verify: pass`!
5. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v20` (`chmod -R u+w` then `rm -rf`) and confirm absent.
   - Write compact receipt (`<= 25` lines, `<= 2200` B) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/NANO_SHIP_V20_RECEIPT.md`
     with exact PR URL, PR #, commit SHA, file/SHA-256 counts, pre-post + live read-back `apros 0/0`, CI checks list, and cleanup confirmation.
