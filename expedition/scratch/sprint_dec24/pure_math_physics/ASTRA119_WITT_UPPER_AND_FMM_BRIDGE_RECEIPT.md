# ASTRA119 · Executive receipt
[Report](astra119_witt_upper_and_fmm_bridge/ASTRA119_WITT_UPPER_AND_FMM_BRIDGE_REPORT.md) · [Exact verifier](astra119_witt_upper_and_fmm_bridge/verify_witt_upper_and_fmm_bridge.py)
- **13 ≤ L₃* ≤ 32**. Two ternary spans bounded by 3 and 4 force lifting at every length. A detected (4,4) pair needs rank ≥9.
- All 55,050 new rank-eight systems passed. Rechecked the 32-term ternary endpoint and the 28-term Fano witness.
- **16 ≤ L₂* ≤ 28** uses ASTRA118 for the unrestricted lower bound. Neither upper endpoint improved.
- Binary C₇ minimum 28 for actions moving every factor span, also for free lists and the repaired invariant diagonal family.
- Moving at least one span gives min(28,L₂*+6). Tested 581,653 marked cases and 13,986 moving models. Two moving orbits below 28 cost ≥L₂*+10.
- Fixed, gauge, independent signs and free-summand criteria proved. Fixed failure need not survive free perturbations.
- First positive-length fixed failure at (1,2,2), R=1. Canonical bit targets first fail at (1,3,3) and (2,2,3), R=2, also after padding to (4,4,4) and (4,6,4).
- A concise (4,4,4) bit target fails at exact rank 4, checked separately with the verifier routines.
- **Every binary ⟨2,2,2⟩ scheme lifts mod 4**. Checked 671,469 detector representatives and independently counted 36 unordered rank-seven schemes in one orbit.
- ⟨2,2,3⟩ and ⟨2,3,2⟩ are permutations of (4,6,6). All six 1,024-vertex tests at lengths 11–13 lifted.
- Rank-23 ⟨3,3,3⟩ components fully checked. Laderman isolated, AlphaTensor 384 vertices. All lift mod 4. Other components open.
- AlphaTensor ⟨4,4,4⟩ at 47 and ⟨5,5,5⟩ at 96 fail fixed, mode-gauge and independent-sign tests but lift with free standard terms.
- Python 3.14.8, PYTHONDONTWRITEBYTECODE=1. Wall times 113.683 s (-I -B), 122.414 s (-I -O -B), 100.708 s (-I -B -W error).
- All exits 0, stderr 0 B, byte-identical stdout, PYCACHE=0.
- Stdout SHA-256 ed4dc5034f1a2d6ff82961b3748e13bff9c86a54e1eb2ddf4d3db496527ec425
