# BRIEF: LPI-125 Registration (SOP-12 / Fast Light-Tier Maintenance)

You are executing a fast, surgical `SOP-12` registration for **LPI-125** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Exact Scope (ONLY edit these files + write receipt)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi125_register_receipt.txt`

## What to Record
- **PI Directive (`LPI-125`, `2026-12-16`):** "Fresh Physics Offensive: Take a fresh shot at the physics side of our work using all the new math proofs and solves we have worked on and accessed from others — targeting `Foundation-0/{continuum, gravity, fractals, physics0}` (plus sibling physics repos `point-charges`, `incentre-lattices`, `bayt-al-hikma`)."
- **Org Taxonomy (`LPI-122`):** Pure STEM / theoretical & mathematical physics under `Foundation-0/*` (strictly distinct from `Moissanite-Labs/*` AI/ML and `Foundation-0/f0` mapping-only).
- **Exact-Operator Transfer Thesis (Law 5 Stage A -> B, `N0` default until prior-art checked):**
  - Strip vocabulary across recent math breakthroughs (all-`r` Fuss-Catalan quasimodular Burgers-Lagrange inversion `A_r(x,y)=A_0(x,y A_r^r)`, quantized caustic geometry `math0#160` & Wilkinson discriminant tube `det(H)=0`, Faddeev-LeVerrier `e_k(S)` & Thomson-Schur `(I+lambda S)^-1`, Dirichlet-to-Neumann Schur complement & Krein inertia additivity, `E6` tropicalization / Newton-polygon Legendre-Fenchel hulls & `Faulhaber K=p-1` wall, `HypAtiyahSutcliffe` / CM modular ASD / Morita `Gamma_p`, Tao ISP `Q[i]` Fejer-Riesz spectral positivity, Moran-Cordella Riesz simplex exact-`Q`, `P538` `Q[i]` Cayley scattering & residue sum rules, `PQ-07` Catalytic Strassen converse, `PQ-09` `GF(7)` Delsarte wall, plus collaborator solves from `1337isnot1337`, `mgpai22`, `lflowers01`, `dcherrera`, `cameronfreer`, `elliotglazer`, `Mira-Cult`, `JENW1N`) and test exact-operator transfers & obstructions directly on open walls in `Foundation-0/{continuum, gravity, fractals, physics0}`.
- **Two Queued Wave-1 Experiments (keep total open WIP `<=25`! Currently `14/25`, so `16/25`):**
  1. `EXP-PHYS-RECON-1`: Full branch, open-PR, open-issue, and exact open-wall excavation of `Foundation-0/{continuum, gravity, fractals, physics0}` (+ sibling physics repos) via `codex` `gpt-6.2-sol`. Kill gate: every claimed wall must cite exact `repo/branch/file:line` and verbatim equation.
  2. `EXP-PHYS-SAVANT-CROSS-1`: 4M-context Math-Arsenal x Physics-Repos exact-operator collision matrix + 4 exact-`Q` Stage-1 falsifiable probes (1 per repo: `continuum`, `gravity`, `fractals`, `physics0`) via `opencode/subq-savant-1.4-free`. Kill gate: zero vocabulary smuggling (Law 5), `3x -I/-O/-W` clean exact-`Q` scripts, explicit matched nulls, `N0` default.

## Steps
1. Read the tail of `cartography/PI_IDEAS_LEDGER.md` (last 40 lines), `cartography/PI_INBOX.jsonl` (last 5 lines), `cartography/EXPERIMENTATION_QUEUE.md` (header + open rows), and `verification/AUDIT_LOG.md` (last 30 lines) to match exact schema/formatting.
2. Add `LPI-125` (`ALIVE`) to `cartography/PI_IDEAS_LEDGER.md` and append one valid JSON line to `cartography/PI_INBOX.jsonl` (`{"id":"LPI-125","kind":"pi_directive","ts_utc":"...","text":"...","status":"ALIVE","active_operators":[...],"pointers":[...]}`).
3. Add `EXP-PHYS-RECON-1` and `EXP-PHYS-SAVANT-CROSS-1` (`IN_PROGRESS`) to `cartography/EXPERIMENTATION_QUEUE.md`, verifying open WIP `<=25`.
4. Compute SHA-256 preregistration hash of the canonical preregistration spec (both experiments + kill gates + controls) and append the `LPI-125` preregistration entry to `verification/AUDIT_LOG.md`.
5. Validate:
   - `python3 -I -B -c` / inline stdin heredoc check that `PI_INBOX.jsonl` parses cleanly line-by-line,
   - `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md --safety-scan --safety-max-file-bytes 33554432` (do NOT pass `--include-host-hygiene` on `AUDIT_LOG.md`),
   - Verify `0` `__pycache__` created and `0` host-path leaks in new lines.
6. Write concise receipt (<=18 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi125_register_receipt.txt` with exact SHA-256 prereg hash, open WIP count, and validation exit codes.

## Hard Constraints
- Do NOT touch any files outside the 5 listed above.
- Do NOT run `lake build`, GPU commands, `git push`, or `gh pr create`.
- Always use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
