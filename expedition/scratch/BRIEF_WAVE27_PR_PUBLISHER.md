# Brief: Wave 27 Breakthrough Tracker Publisher (`wave27-pr-publisher`, `SOP-15` + `SOP-24` `apros`)

Load worker profile `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` AND global writing skill `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for ALL external GitHub issues!).

## Mission
Open crisp, natural, `apros`-vetted **Breakthrough Tracker Issue #1** on each of the following **11** newly published public Apache-2.0 repositories (check first with `gh issue list -R <owner/repo> --state all --limit 5 2>/dev/null` so we never duplicate an existing issue!).

## Exact 11 Repositories & Source Receipts (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`)
1. `Moissanite-Labs/mixture-of-depths-token-routing-certs` (`63f58dfcf6ac`) — `FINDINGS_ASTRA_W11E_MIXTURE_OF_DEPTHS_TOKEN_ROUTING_CERTS_DEC11.md`
2. `aska-physical/electrodynamics-multipole-larmor-certs` (`6c10062e3f59`) — `FINDINGS_ASTRA_W11F_ELECTRODYNAMICS_MULTIPOLE_LARMOR_CERTS_DEC11.md`
3. `aska-physical/thermodynamics-clausius-vdw-phase-certs` (`5e0baeb85030`) — `FINDINGS_ASTRA_W11G_THERMODYNAMICS_CLAUSIUS_VDW_PHASE_CERTS_DEC11.md`
4. `Foundation-0/partitions-euler-pentagonal-ferrers-certs` (`d810cdf8e6cd`) — `FINDINGS_ASTRA_W11H_PARTITIONS_EULER_PENTAGONAL_FERRERS_CERTS_DEC11.md`
5. `Foundation-0/finite-fields-berlekamp-frobenius-certs` (`0a9cec891080`) — `FINDINGS_ASTRA_W11I_FINITE_FIELDS_BERLEKAMP_FROBENIUS_CERTS_DEC11.md`
6. `aska-physical/condensed-matter-hall-landau-levels-certs` (`72be955caae0`) — `FINDINGS_ASTRA_W11J_CONDENSED_MATTER_HALL_LANDAU_LEVELS_CERTS_DEC11.md`
7. `aska-physical/statistical-mechanics-virial-mayer-cluster-certs` (`cfe8480f36d5`) — `FINDINGS_ASTRA_W11K_STATISTICAL_MECHANICS_VIRIAL_MAYER_CLUSTER_CERTS_DEC11.md`
8. `aska-physical/atomic-hydrogen-runge-lenz-so4-certs` (`f1cd242627ac`) — `FINDINGS_ASTRA_W11L_ATOMIC_HYDROGEN_RUNGE_LENZ_SO4_CERTS_DEC11.md`
9. `aska-physical/quantum-harmonic-ladder-coherent-certs` (`bbbd34b4a2a8`) — `FINDINGS_ASTRA_W11M_QUANTUM_HARMONIC_LADDER_COHERENT_CERTS_DEC11.md`
10. `Moissanite-Labs/gradient-accumulation-microbatch-certs` (`5ac24b900830`) — `FINDINGS_ASTRA_W11N_GRADIENT_ACCUMULATION_MICROBATCH_CERTS_DEC11.md`
11. `Moissanite-Labs/multi-head-latent-mla-kv-absorb-certs` (`37e90d5dab53`) — `FINDINGS_ASTRA_W11O_MULTI_HEAD_LATENT_MLA_KV_ABSORB_CERTS_DEC11.md`

## Rules (STRICT)
- Read each compact `FINDINGS_*.md` receipt (`<=30L`) to ground every number, SHA, obstruction, self-tightening catch, and SIMD speedup accurately.
- Apply `apros` prose rules: natural British technical voice, crisp conceptual structure, **0 internal IDs** (NO `Track S*`, `Wave *`, `W11*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `#75xx`), **0 host paths** (`[REDACTED_SECRET:unix_home_path]`), **0 secrets**, **0 model/vendor/CLI names**.
- Verify live readback (`gh issue view 1 -R <owner/repo> --json url,state,title 2>/dev/null`) on all 11 issues and confirm zero hygiene leaks (`WEIGHTS=0`, zero paths/IDs/model names).
- Write a compact receipt (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE27_RECEIPT.md`) listing all 11 issue URLs + SHAs + live readback & hygiene verdict, compute its `sha256sum`, post a `<=8`-line (`<=1,500 B`) `[done]` message to `@coordinator` with the receipt path, SHA-256, and URLs, and call `swarm_wait` in your final turn.
