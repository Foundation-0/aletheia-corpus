# Wave-32 Breakthrough Tracker Publisher Brief

## Role & Constraints
- Load and apply global skill `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md`) on ALL GitHub issue prose!
- **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `Wave 13*`, `#76xx`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** model/vendor/CLI names, **ZERO** secrets, `WEIGHTS=0`. Natural British-English technical prose grounded in exact verified numbers, file paths, and commit SHAs.
- Check for existing open issues (`gh issue list --repo <owner>/<repo> --state open`) before creating to ensure 0 duplicates, and verify every opened issue with live readback (`gh issue view` / `gh issue list`).
- Do NOT write >8 lines or >1,500 B in your final `post_message`; write full receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE32_RECEIPT.md` and report its SHA-256.

## Task — Open `#1` Breakthrough Tracker Issues Across 12 Canonical Public Repos
Read each receipt file listed below, extract exact verified theorem/counterexample counts, mutation kill rates, AVX-512F/AVX2 speedups, and commit SHA, and open a clean `apros` Breakthrough Tracker issue on each canonical repo:
1. `aska-physical/thermoelectric-peltier-seebeck-zt-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13M_THERMOELECTRIC_PELTIER_SEEBECK_ZT_CERTS_DEC11.md`
2. `Foundation-0/algebraic-topology-simplicial-betti-euler-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13N_ALGEBRAIC_TOPOLOGY_SIMPLICIAL_BETTI_EULER_CERTS_DEC11.md`
3. `Moissanite-Labs/kivi-2bit-kv-cache-quant-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13O_KIVI_2BIT_KV_CACHE_QUANT_CERTS_DEC12.md`
4. `Moissanite-Labs/quarot-spinquant-cayley-rotation-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13P_QUAROT_SPINQUANT_CAYLEY_ROTATION_CERTS_DEC12.md`
5. `aska-physical/photovoltaic-shockley-queisser-pn-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13Q_PHOTOVOLTAIC_SHOCKLEY_QUEISSER_PN_CERTS_DEC12.md`
6. `Foundation-0/discrete-morse-theory-forman-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13R_DISCRETE_MORSE_THEORY_FORMAN_CERTS_DEC12.md`
7. `aska-physical/piezoelectric-resonator-bvd-coupling-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13S_PIEZOELECTRIC_RESONATOR_BVD_COUPLING_CERTS_DEC12.md`
8. `aska-physical/polymer-viscoelastic-maxwell-kelvin-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13T_POLYMER_VISCOELASTIC_MAXWELL_KELVIN_CERTS_DEC12.md`
9. `Moissanite-Labs/mxfp6-e3m2-e2m3-block-quant-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13U_MXFP6_E3M2_E2M3_BLOCK_QUANT_CERTS_DEC12.md`
10. `Foundation-0/riemann-roch-graph-chip-firing-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13V_RIEMANN_ROCH_GRAPH_CHIP_FIRING_CERTS_DEC12.md`
11. `Moissanite-Labs/hqq-half-quadratic-quant-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13W_HQQ_HALF_QUADRATIC_QUANT_CERTS_DEC12.md`
12. `aska-physical/heat-exchanger-ntu-lmtd-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13X_HEAT_EXCHANGER_NTU_LMTD_CERTS_DEC12.md`

## Output & Completion
1. Write full URLs, live readback states, and `apros` hygiene verification to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE32_RECEIPT.md` and compute its SHA-256.
2. Call `post_message` (`<=8` lines / `<=1,500 B`, prefixed `[done]`) naming `@coordinator` with `12/12` issue count + receipt path & SHA-256, and call `swarm_wait` in the same final turn.
