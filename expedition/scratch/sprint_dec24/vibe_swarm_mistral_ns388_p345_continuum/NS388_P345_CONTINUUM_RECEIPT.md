# NS388 / P345 / CONTINUUM — FINAL SEAL RECEIPT
Sealed by the independent exact oracle (zero-shared-code, pure int/Fraction).
All three scripts re-run independently in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical stdout, 0 B stderr, PYCACHE=0, no pycache. Full hashes in SHA256SUMS.txt (`sha256sum -c` PASS at seal time).
| Artifact | SHA-256 prefix | Checks |
|---|---|---|
| verify_ns388_p345_independent.py (oracle) | 2f4b5fa5ddd4 | 294/294 PASS |
| verify_ns388_papers345.py (P345 v2) | 69ccd9a93610 | 37/37 PASS |
| verify_continuum_ns388_convergence.py | 1c6af9b6da29 | 46/46 PASS |
| NS388_PAPERS345_OPERATORS.md (v2) | 1de0d6cc2228 | citations verbatim |
| CONTINUUM_NS388_CONVERGENCE.md | 8af0b01e7401 | pinned values reproduced |
| SOP27_WHY_PEEL_NS388_P345.md | in SHA256SUMS.txt | T1–T4 sieve |
Attack outcomes (exact, matched nulls): P345 v1 vacuous checks + dropped hypotheses → producer upgraded to v2 (mutant-killers), re-verified. Continuum pinned values all reproduced (n*=6, explosion ratio 8006765785964089/763400617984, D1=3/2 ln2, order 12, 9/4, 5/4, delta(0)=1/4096); producer adopted audit crits (permutation hypothesis + collapse counterexample, transient wording, sqrt(2D) NO_FORCED_LINK). Falsified over-strong readings: ratio-2/n at n<=2; n=1 contraction; |a|=E boundary inclusion; macro-closure implies stability; delta_emg=0 implies no growth; Neumann at product=1; wrong viscosity/lifespan directions; non-permutation entropy gain (-ln2); sustained-ratchet reading (one-step transient, decays t>=2). NO_FORCED_LINK honored throughout.
[FINAL_SEAL]
