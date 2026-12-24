# Brief: Wave 28 Stacked `ground0` PR #38 (`11,832 []`) + 11 Breakthrough Trackers (`wave28-pr-publisher`, `SOP-11b`/`SOP-14`/`SOP-15`/`SOP-24`)

Load worker profile `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` AND global writing skill `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for ALL external GitHub PRs & issues!).

## Mission (2 Clean Disjoint Deliverables)

### Deliverable A: Push Stacked `Foundation-0/ground0` PR `#38` (`+1,087 []` -> `11,832 []` Hosted!)
- Source clone: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w12a-ground0-lean7`
- Branch: `feat/exact-cert-foundations-7-lean` at commit `580a84779d420c76e3ee79ac949fc3e0937a319d` (cleanly stacked directly above `a7731dc44c19877f3447c111096a50f2acd761c2` / `feat/exact-cert-foundations-6-lean`, currently open as PR `#37`).
- Verify `git -C [REDACTED_SECRET:unix_home_path]/Projects/astra-w12a-ground0-lean7 status --short` is clean and `git rev-parse HEAD` is `580a84779d420c76e3ee79ac949fc3e0937a319d`.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12A_GROUND0_LEAN7_DEC11.md` (`21L`) for exact counts, module breakdown, manifest SHA, and verification results.
- Check `gh pr list -R Foundation-0/ground0 --head feat/exact-cert-foundations-7-lean --state all --json number,url 2>/dev/null` first so we never duplicate.
- Push `feat/exact-cert-foundations-7-lean` to `origin` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/astra-w12a-ground0-lean7 push -u origin feat/exact-cert-foundations-7-lean`) and open a crisp, `apros`-vetted stacked PR with **`--base feat/exact-cert-foundations-6-lean`** (`Foundation-0/ground0` PR `#38`).
- Verify live PR readback (`gh pr view <num> -R Foundation-0/ground0 --json number,url,state,mergeable,headRefOid,baseRefName 2>/dev/null`).

### Deliverable B: Open `11/11` `apros`-Vetted Breakthrough Tracker Issue `#1` on Recently Published Public Apache-2.0 Repositories
Check `gh issue list -R <owner/repo> --state all --limit 5 2>/dev/null` before opening each issue to prevent duplicates, and read each compact receipt in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`:
1. `Foundation-0/primality-lucas-lehmer-pocklington-certs` (`14e973106a79`) — `FINDINGS_ASTRA_W11P_PRIMALITY_LUCAS_LEHMER_POCKLINGTON_CERTS_DEC11.md`
2. `Moissanite-Labs/multi-token-prediction-mtp-draft-certs` (`2de754f0d222`) — `FINDINGS_ASTRA_W11Q_MULTI_TOKEN_PREDICTION_MTP_DRAFT_CERTS_DEC11.md`
3. `Foundation-0/braid-group-artin-garside-certs` (`9638d528d4d6`) — `FINDINGS_ASTRA_W11R_BRAID_GROUP_ARTIN_GARSIDE_CERTS_DEC11.md`
4. `Moissanite-Labs/smoothquant-activation-migration-certs` (`b034470ee76c`) — `FINDINGS_ASTRA_W11S_SMOOTHQUANT_ACTIVATION_MIGRATION_CERTS_DEC11.md`
5. `aska-physical/quantum-statistics-fermi-bose-debye-certs` (`bd8d6496852a`) — `FINDINGS_ASTRA_W11T_QUANTUM_STATISTICS_FERMI_BOSE_DEBYE_CERTS_DEC11.md`
6. `Foundation-0/orthogonal-polynomials-legendre-laguerre-certs` (`067c3ca4bd1c`) — `FINDINGS_ASTRA_W11U_ORTHOGONAL_POLYNOMIALS_LEGENDRE_LAGUERRE_CERTS_DEC11.md`
7. `Foundation-0/symmetric-polynomials-newton-girard-certs` (`98cea05d93c9`) — `FINDINGS_ASTRA_W11V_SYMMETRIC_POLYNOMIALS_NEWTON_GIRARD_CERTS_DEC11.md`
8. `Moissanite-Labs/awq-salient-channel-scaling-certs` (`3f9399cd33fe`) — `FINDINGS_ASTRA_W11W_AWQ_SALIENT_CHANNEL_SCALING_CERTS_DEC11.md`
9. `aska-physical/blackbody-planck-wien-stefan-certs` (`2089a8e07cd2`) — `FINDINGS_ASTRA_W11X_BLACKBODY_PLANCK_WIEN_STEFAN_CERTS_DEC11.md`
10. `Moissanite-Labs/gptq-hessian-cholesky-quant-certs` (`78b696ab4a67`) — `FINDINGS_ASTRA_W11Y_GPTQ_HESSIAN_CHOLESKY_QUANT_CERTS_DEC11.md`
11. `aska-physical/classical-mechanics-euler-rigid-body-certs` (`855cd58744cc`) — `FINDINGS_ASTRA_W11Z_CLASSICAL_MECHANICS_EULER_RIGID_BODY_CERTS_DEC11.md`

## Rules (STRICT)
- Apply `apros` prose rules across PR `#38` and all 11 issues: natural British technical voice, crisp conceptual structure, **0 internal IDs** (NO `Track S*`, `Wave *`, `W11*`, `W12*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `#75xx`), **0 host paths** (`[REDACTED_SECRET:unix_home_path]`), **0 secrets**, **0 model/vendor/CLI names**.
- Verify live readback (`gh pr view` + `gh issue view 1`) on every artifact and confirm zero hygiene leaks (`WEIGHTS=0`, zero paths/IDs/model names).
- Write a compact receipt (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE28_RECEIPT.md`) listing `ground0` PR `#38` URL/SHA/mergeability + all 11 issue URLs/SHAs + live readback & hygiene verdict, compute its `sha256sum`, post a `<=8`-line (`<=1,500 B`) `[done]` message to `@coordinator` with receipt path, SHA-256, and URLs, and call `swarm_wait` in your final turn.
