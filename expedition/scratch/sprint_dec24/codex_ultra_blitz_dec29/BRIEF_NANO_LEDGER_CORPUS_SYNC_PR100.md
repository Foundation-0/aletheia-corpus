# Milestone PR #100 Ledger Update, Stale Stage Hygiene & `aletheia-corpus` Sync (SOP-7, SOP-8, SOP-12)

## Scope: 15 Newly Verified Live PRs Since PR #85 Sync (`#86` -> `#100`)
Receipts directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`
Verify exact URLs & SHAs directly from these 15 receipt files on disk before editing:
- PR #86 (`META-07` Cyclotomic/Ramanujan, 23 Lean thms): `meta07_cyclotomic_autocorr_bridge/MATH0_META07_PR_RECEIPT.md` (`Foundation-0/math0#481`)
- PR #87 (`Door 68` CAP PDE & quantum gaps, 12 Lean thms): `door68_cap_pde_quantum_gaps/PHYSICS0_DOOR68_PR_RECEIPT.md` (`Foundation-0/physics0#27`)
- PR #88 (`META-09` Poseidon2 depth & lazy ML-KEM NTT, 44 Lean thms): `meta09_pqc_zk_circuit_soundness_braid/MATH0_META09_PR_RECEIPT.md` (`Foundation-0/math0#482`)
- PR #89 (`META-01` Universal Positivity Dual): `meta01_universal_positivity_dual/QUOTIENT_LP_META01_PR_RECEIPT.md` (`Foundation-0/quotient-lp-bounds#47`)
- PR #90 (`META-05` Equilibrium Resolution Obstructions, 33 Lean thms): `meta05_equilibrium_continuum_physics/CONTINUUM_META05_PR_RECEIPT.md` (`Foundation-0/continuum#106`)
- PR #91 (`Door 80` Many-Body Thermodynamic SDP, 48 Lean thms): `door80_manybody_thermodynamic_sdp/PHYSICS0_DOOR80_PR_RECEIPT.md` (`Foundation-0/physics0#28`)
- PR #92 (`META-06` Obstruction Inversion Tax, 30 Lean thms): `meta06_invisible_assumption_barrier_audit/MATH0_META06_PR_RECEIPT.md` (`Foundation-0/math0#483`)
- PR #93 (`Door 72` FMM Oblique Records): `door72_fmm_oblique_records/MATH0_DOOR72_PR_RECEIPT.md` (`Foundation-0/math0#484`)
- PR #94 (`C13` Nonlinear Fluid PDE Spectral CAPs, 6 Lean thms): `cloud_c13_nonlinear_pde_spectral_cap/PHYSICS0_C13_PR_RECEIPT.md` (`Foundation-0/physics0#29`)
- PR #95 (`META-08` Universal Pure-Init CoreCertKernel, 64 Lean thms): `meta08_universal_pure_init_lean_kernel/MATH0_META08_PR_RECEIPT.md` (`Foundation-0/math0#485`)
- PR #96 (`C11` Sidon-Ramsey SR(13) >= 180 + 13 ex(n,C4)): `cloud_c11_ramsey_zarankiewicz_schur/MATH0_C11_PR_RECEIPT.md` (`Foundation-0/math0#486`)
- PR #97 (`Door 76` Bilayer qLDPC Circuit Co-Design): `door76_beat_gross_circuit_codesign/MATH0_DOOR76_PR_RECEIPT.md` (`Foundation-0/math0#487`)
- PR #98 (`C17` Avian Sync & Deterministic Graph Coprocessor): `cloud_c17_avian_sync_graph_coprocessor/MATH0_C17_PR_RECEIPT.md` (`Foundation-0/math0#488`)
- PR #99 (`META-02` Quantum Holonomy Circuit Law & [[672,12,12]], 40 Lean thms): `meta02_quantum_holonomy_circuit_braid/MATH0_META02_PR_RECEIPT.md` (`Foundation-0/math0#489`)
- PR #100 (`Door 78` Coding Theory Rescue): `door78_coding_theory_covering_wave2/QUOTIENT_LP_DOOR78_PR_RECEIPT.md` (`Foundation-0/quotient-lp-bounds#48`)

Also record 3 completed major research findings (not yet PRs):
- `NEON_CONVERGENCE_WEAVE_MASTER.md` (Witt S(3,6,22) / Golay G_22 `(77,330,616)` duality bridging `CLOUD-U5` & `CLOUD-U14`; `qcla_adder_10` 4.32x CNOT drop reversing META-02 volume loss).
- `READY-3` (`READY3_SIEVE_REPORT.md`): 2 extension-licensed F4 Hermitian Grassl hits (`[98,16]_4 61->60`, `[116,7]_4 83->82`) + 199-group sub-200 non-Abelian bilayer qLDPC Top-20 led by `C_24 ⋊_17 C_2` (`n=96, k=16, w=5`, 0 4-cycles).
- `Opus Strike 3` (`OPUS_STRIKE03_REPORT.md`): mirror-half reflection-positivity cones strictly tightening 2D Hubbard $U=8, n=1$ (`-0.7689 -> -0.64634125`), $J_1$-$J_2$ (`-0.5327 -> -0.52255`), square Heisenberg (`-0.6897 -> -0.68912`), plus 8th-order Pinsker SOS (Topsoe 2001 attribution) & multi-charge area bound.

## Tasks
1. **Update Expedition Ledgers (`$HOME/Projects/expedition/`):**
   - Append concise verified entries for PRs `#86-#100` + the 3 findings above to `cartography/PI_IDEAS_LEDGER.md` (preserving existing entries!), `verification/AUDIT_LOG.md` (verify with `aletheia audit-check --safety-scan --safety-max-file-bytes 33554432`), and `cartography/frontier_portals.md`.
   - Ensure `cartography/EXPERIMENTATION_QUEUE.md` respects the `<= 25` open WIP cap (mark shipped rows CLOSED/SHIPPED).
2. **Safe Stale File Cleanup in `$HOME/.cache/pr_stage/`:**
   - Remove ONLY loose old root-level `.txt`/`.md`/`.json`/`.log`/`.sh` files in `$HOME/.cache/pr_stage/` older than 20 minutes; DO NOT delete ANY active staging directory (e.g. `math0-c09` or any active worker's stage subdir!).
3. **SOP-8 `aletheia-corpus` Sync:**
   - Follow the exact same `aletheia-corpus` secret-scrubbed compiler & verification pipeline used in `NANO_LEDGER_CORPUS_SYNC_PR85_RECEIPT.md` (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, push cleanly if `aletheia-corpus` has new committed updates).
4. **Receipt:** Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NANO_LEDGER_CORPUS_SYNC_PR100_RECEIPT.md` with exact SHAs, `audit-check` result, WIP count, and `aletheia-corpus` `SHA256SUMS` count.
