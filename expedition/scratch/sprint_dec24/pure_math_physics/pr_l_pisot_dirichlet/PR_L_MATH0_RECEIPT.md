# PR L MATH0 SHIPPING RECEIPT

Internal receipt (scratch only, not for external posting). Task: SOP-11c off-Gemini
shipping of the Pisot-Dirichlet transfer engine study to `Foundation-0/math0`.

## Pull request

- URL: https://github.com/Foundation-0/math0/pull/630
- Number: 630 (state: OPEN)
- Title: Add Pisot-Dirichlet transfer engine and signed collapse study
- Base: `main` / Head: `feat/pisot-no-triple-dirichlet-rescue`
- Commit SHA: `102cd4ea6ce915288c8f2df2bd4c49afd8846534`
  (`Add Pisot-Dirichlet transfer engine study with Lean 4.37.1 kernel verification`)
- Shipped folder: `studies/pisot-no-triple-dirichlet-rescue/` (5 files)

## Source bundle verification (pre-ship)

Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_l_pisot_dirichlet/`

```
$ sha256sum -c SHA256SUMS.txt
PisotDirichletTransferEngine.lean: OK
README_PR_L.md: OK
independent_oracle_pisot_dirichlet.py: OK
verify_pisot_dirichlet_transfer.py: OK
```
(4/4 OK)

## Shipped folder verification (in worktree /tmp/pr_l_math0_ship)

`README_PR_L.md` was shipped as `README.md`; `SHA256SUMS.txt` was regenerated
against the shipped filenames.

```
$ cd studies/pisot-no-triple-dirichlet-rescue && sha256sum -c SHA256SUMS.txt
PisotDirichletTransferEngine.lean: OK
README.md: OK
independent_oracle_pisot_dirichlet.py: OK
verify_pisot_dirichlet_transfer.py: OK
```
(4/4 OK; SHA256SUMS.txt itself: `e865bac2955343bb2fb675c0ac74e3c7a92325a99ddbb4cb6c475c4fefa46853`)

## Prose gate receipts (verify_apros_gate.py --dupes --strict)

Shipped README:

```
$ python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/pisot-no-triple-dirichlet-rescue/README.md
PASS studies/pisot-no-triple-dirichlet-rescue/README.md
summary: 0 failure(s), 0 warning(s)
```

Staged PR body `/tmp/pr_l_body.md`:

```
PASS /tmp/pr_l_body.md
summary: 0 failure(s), 0 warning(s)
```

Live read-back of posted PR body (`gh pr view 630 -R Foundation-0/math0 --json body --jq .body`):

```
$ python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict /tmp/pr_l_live_body.md
PASS /tmp/pr_l_live_body.md
summary: 0 failure(s), 0 warning(s)
```

Live body is byte-identical to the staged body except one trailing newline
normalised by GitHub. No PR edit was required.

Hygiene sweeps on README and PR body: zero `/home/` host paths, zero secrets,
zero internal IDs (`LPI-*`, `SOP-*`, `PR L`, `Track S*`), zero vendor/model/CLI
names, zero `.olean` / `__pycache__` artifacts (the only `.olean` strings are
inside the README's fenced verification-commands block), zero `@`-mentions,
zero em dashes.

## Independent re-verification performed during shipping

- Lean file: 132 theorems (`grep -cE '^\s*(private\s+)?(theorem|lemma)\s+'` = 132),
  zero imports, zero `sorry`/`axiom`/`native_decide` outside the header comment.
- R4 3-mode parity re-run: both Python verifiers produce byte-identical stdout
  across `-I -B`, `-I -O -B`, `-I -B -W error` (all exit 0), with per-mode
  stdout SHA-256:
  - `verify_pisot_dirichlet_transfer.py`: `00e644cc8b73a7117b61e7ee2642c99b4548dfa7c7230bd40adc0fb1a442e78a`
  - `independent_oracle_pisot_dirichlet.py`: `ad4452ff2c22ebf4abd1fafb0adecfabe88a0cc0df018a828b639ce312c7e692`
