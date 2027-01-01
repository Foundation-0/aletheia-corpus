# CarryWordTransducerHorizon verification

Both source files retained their original SHA-256 digests.

| Check | Result |
| --- | --- |
| Lean 4.37.1 with warnings as errors | Passed in a fresh directory |
| Guarded leanchecker --fresh | Exit 0 |
| Source declarations | 90 theorems, 0 lemmas |
| Proof gaps | 0 sorry, 0 admit, 0 custom axioms |
| #print axioms | 90 checked, 8 independent of all axioms |
| Dependencies across the other 82 | propext, Classical.choice, Quot.sound |
| Python syntax tree | 0 floats, 0 true divisions, 0 bare asserts |
| Python -I -B, -I -O -B, -I -B -W error | All exited 0 with byte-identical stdout |
| Default verifier | All words at widths 3 to 16, both witnesses at 144 widths through 4099 |
| Decision diagrams | Widths 3, 11 and 19 |
| README and PR body | Each passed strict prose and duplicate checks with 0 failures and 0 warnings |
| SHA256SUMS.txt | 3/3 OK |
| Leak scan | 0 hits across the study, PR body and receipt |

The SHA-256 digest of stdout was `29858cbf16c2a7db6521b1c1c72bb8f952420e364b93f6687e677b9e5d25fccf`.
