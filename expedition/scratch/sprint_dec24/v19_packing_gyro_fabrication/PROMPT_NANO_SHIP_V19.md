# Ship Verified Deliverable as PR to `[REDACTED_SECRET:private_org_ref]`

Ship the audited deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/deliverable`
into `[REDACTED_SECRET:private_org_ref]` under `studies/packing-gyro-fabrication/` on branch `studies/packing-gyro-fabrication` (base `main`).

## Strict Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title and body.
- Work inside a fresh clone at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19` (remove with `chmod -R u+w` then `rm -rf` after CI passes!).
- NEVER modify the source deliverable directory. NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `python3 -I -B`.

## Exact Steps
1. **Fresh Clone & Stage:**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19 && git clone --depth 1 https://github.com/[REDACTED_SECRET:private_org_ref].git [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19`
   - Create branch `studies/packing-gyro-fabrication` off `main`.
   - Copy all files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/deliverable/` into `studies/packing-gyro-fabrication/` (excluding any `.lake/`, `__pycache__/`, `.pyc`, `.html`).
2. **Pre-Commit Verification inside Staged Clone:**
   - Run `cd studies/packing-gyro-fabrication && sha256sum -c SHA256SUMS` -> confirm `34/34 OK` and `cmp` byte-identical to source `SHA256SUMS`.
   - Confirm 0 `.html`, 0 `.lake/`, 0 `__pycache__/`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), 0 vendor/model/CLI names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `PACKING_GYRO_FABRICATION_REPORT.md` -> confirm `0` failures, `0` warnings each.
3. **Commit, Push & Open PR:**
   - Commit cleanly (`Add exact golden-ratio, lattice packing, rigid-body, and fabrication obstructions study`) and push branch `studies/packing-gyro-fabrication`.
   - Draft crisp PR body (in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19/pr_body.md`) in clean `apros` prose citing:
     - Exact path `studies/packing-gyro-fabrication/`
     - Exact verified numbers from `FINDINGS.md` and `lean_replay.txt`: 706 `Init`-only Lean 4.37.1 theorems across 22 modules (454 theory + 252 certificate suite, 58 axiom-free, 107 without `Classical.choice`, 4,794 env constants audited, fresh `leanchecker --fresh` replay clean); independent exact Python oracle verifying 74 genuine / 104 altered / 53 malformed certificates across all 77 fault tags, 2,000 random mutants exact Lean==Python parity, 76,988 exact small-case comparisons, 3 Python modes byte-identical
     - Key proven results & falsified shortcuts across all 4 pillars: `golden_floor` (`q |q phi - p| >= 2 - phi`), `golden_versus_root_two`, Steinhaus `three_distances` & `golden_spread` (and `golden_never_best_for_known_count`); lattice packing ratios (`A_2/Z^2 = 4/3`, `FCC/BCC = 32/27`, `D_4/Z^4 = 4`, `planar_kissing <= 6`, `contacts_do_not_order_density`), ball-bearing `no_slip_iff` & `diameters_overcount` & polygon `never_round` (`>= 4^-k`); rigid-body `conserved`, Dzhanibekov `middle_axis_flips`, `explicit_step_drifts`, Explorer-1 `friction_leaves_first_axis` & `loss_is_not_enough`; additive-vs-reductive `processes_differ` (26-cell cavity vault, 13-cell overhang jack, 38-cell hybrid armed vault), `enclosed_unseen`, `connected_but_unreachable`, `joined_parts`, `corner_remains` (`>= 4/49 r^2`) & `second_pass`
     - Law-4 novelty/scope (`N0`/`N1`, exact finite-cube / straight-tool / lattice-contact limits)
     - Zero internal IDs, zero host paths, zero em-dashes, zero vendor/model/CLI names
     - Exact once-per-thread footer at the bottom:
       `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19/pr_body.md --dupes --strict` -> confirm **0 failures, 0 warnings** pre-post!
   - Open PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/packing-gyro-fabrication --title "Add exact golden-ratio, lattice packing, rigid-body, and fabrication obstructions study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19/pr_body.md`.
4. **Live Read-Back & CI Verification:**
   - Fetch live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19/live_body.md` and run `verify_apros_gate.py --dupes --strict` -> confirm **0 failures, 0 warnings**, footer present exactly once!
   - Wait for ALL GitHub Actions checks via `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` and confirm `verify: pass`!
5. **Cleanup & Receipt:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19` (`chmod -R u+w` then `rm -rf`) and confirm absent.
   - Write compact receipt (`<= 25` lines, `<= 2200` B) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/NANO_SHIP_V19_RECEIPT.md`
     with exact PR URL, PR #, commit SHA, file/SHA-256 counts, pre-post + live read-back `apros 0/0`, CI checks list, and cleanup confirmation.
