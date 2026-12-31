# ASTRA-98 · Möbius audit receipt

[Report](astra98_whypeel_convergence/ASTRA98_MOBIUS_WHYPEEL_REPORT.md) · [Exact Python certificate](astra98_whypeel_convergence/verify_mobius_operators.py)

- The ideal frozen field gives exact Gilbert damping at rapidity 2 atanh(‖p‖). The cap changes elapsed time.
- At V = 0.4 the tangent condition number is 1, scale spans 3/7 to 7/3 and the global ratio is 49/9.
- The fused kernel shrinks the field with epsilon but retains alpha². Its eager reference shares the radius defect.
- The regular backward matches that quotient. Add+RMSNorm can reconstruct a rounded sum with an unrounded inverse RMS.
- Decay alone recovers 94.16% of the 2048 BPC gain and 96.29% of the gap reduction on one seed and path.
- Two capped half-gains overshoot even for a fixed axis. The unroll experiment cannot isolate gyration.
- The reported 1.44× times unequal backward workloads. The 17.42× KV ratio measures modeled capacity.
- The sibling drops partial chunks. Query-only stopping fails a two-row counterexample. The Lean file contains only a comment.
- First GPU priority is ragged attention versus two unpadded calls. The report gives three falsifiable tests.
- Source audit and CPU certificate only. No GPU replication or upstream submission.

Python 3.14.8 with PYTHONDONTWRITEBYTECODE=1 passed -I -B, -I -O -B and -I -B -W error.
All three exited 0. Byte-identical stdout (397 bytes), empty stderr, PYCACHE=0.
Stdout SHA-256 `ba44ab72425321d610c990cf468ee0ed2711b47e215dbc816af54ca54b3ed8b4`.
Verified clean pins 352bff0, 2fbaa5f and 339a95a before removal. Zero /dev/shm/astra98_ref_* clones remain.
