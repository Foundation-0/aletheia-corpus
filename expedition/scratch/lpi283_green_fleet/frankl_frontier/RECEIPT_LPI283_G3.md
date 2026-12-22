# RECEIPT LPI-283-G3 (R2) | Frankl | 2026-12-22
- **Verdict:** sharp structural theorem with matching obstruction. Frankl's conjecture itself is NOT advanced.
- **Theorem 1:** F union-closed, {1,2,3} and {1,2,4} in F, any extra points: some x in {1,2,3,4} has freq(x) > (27/55)|F|.
  Sharp: explicit F_m with |F_m| = 55m+20 and max frequency 27m+11.
- **Theorem 2:** same with {1,2,3} and {1,4,5}: some x in {1,...,5} has freq(x) > (23/47)|F|. Sharp.
- **Certificates:** weights 31,31,24,24 with constant 54; weights 41,25,25,25,25 with constant 69.
- **Obstruction:** no fixed-weight averaging over those points can prove a larger constant.
- **Novelty:** N1 overall. Single-set constants 4/9, 2/5 are N0 (Wojcik). 27/55 and 23/47 were not found in one targeted search; N2 not claimed.
- **Checks:** 1490 exact checks, ALL PASS. L-closed families enumerated: 90, 4542, 2216, 808154.
- **Tamper tests:** 15 of 15 rejected, each at the expected check.
- **Verifier SHA-256:** 52bb49107e84cef401163e51d321d6bbe8a47a168acf6d412a9556e398a1fdbd
- **R4 stdout SHA-256** (`-I -B`, `-I -O -B`, `-I -B -W error`; identical, all rc=0):
  db8eae19e0935c0259fbe406a891cf71e236f55ce2c1b0703b8bb8beb87f338b
- **Lean 4.37.1:** rc=0, no sorry, no import. Covers Theorem 1 only, with the non-strict bound (>=) and sharpness for all m.
  - No axioms: `check`, `fam_mem`.
  - propext, Classical.choice: `pt_join`, `fam_uc`.
  - propext, Classical.choice, Quot.sound: `local_ineq`, `lower_bound`, `pt_inj`, `fam_counts`, `sharp`.
- **Lean file SHA-256:** 614728a1c20687551c157ac89f2aaf3dcd62b2b161b2b9ee8d839c1a8ac03499
- **Not in Lean:** Theorem 2, strictness, the general principle (Theorem A), and the translation between the two encodings of exterior sets.
