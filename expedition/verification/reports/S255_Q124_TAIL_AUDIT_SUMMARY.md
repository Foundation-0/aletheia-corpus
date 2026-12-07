# Track S255 / EXP-Q124 Tail-Slice Blinded Audit

- Source log: `$HOME/Projects/expedition/scratch/S255_Q124_TAIL_AUDIT_vibe.log` (`sha256:c1ee36cf5bdd517c`)

```
TAIL_AUDIT_VERDICT: CONDITIONAL
```

- `silicon_impedance.c:1580..2210` — P4 dense/sparse bench wrappers and full P5 SOLG RK4 (scalar + AVX2) + Physarum conductance: bounds all sound (q_buf ghost element within `11N+2` scratch / 64B-aligned stride slack, N≥4 enforced, g_min clamp identical in both paths), anti-DCE sinks XORed in every wrapper and exported via `si_get_sink_u64`, dense/sparse timing loops structurally symmetric (sparse checksum is a superset — y_out hash plus routing indices — so no unfair asymmetry). No UB or DCE leak found.
- `silicon_impedance_bench.py:1520..1857` — R5-A/B/C are genuine (real 1-bit flips asserted changed on all 5 primitives, real 64 MiB flush with 1.15x threshold, R5-C min over collected rows with non-empty guard); SHA256SUMS really hashes both release artifacts; verdict JSON is computed with a home-path leak guard. One hardcoded kill-gate attestation (below).

```
DEFECTS:
1. silicon_impedance_bench.py:1793  P2  "KG_3_elf_zero_in_expedition": True is hardcoded with no ELF scan anywhere in the file (verified by reading lines 1..1857); the kill-gates JSON attests a check that never executes. It does not feed all_pass, so the verdict is unaffected, but the attestation is unbacked.
2. silicon_impedance_bench.py:1791  P2  "KG_0_calibration": True is likewise hardcoded; it is only indirectly enforced because run_calibration's require() calls would raise, so this is cosmetic rather than a skipped check.
```

No P0/P1 defects. CONDITIONAL rather than PASS solely because of defect 1.
