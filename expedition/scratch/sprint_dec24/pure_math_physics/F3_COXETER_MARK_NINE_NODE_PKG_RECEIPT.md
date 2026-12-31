# Signed Coxeter mark and nine-node grid seal

- Sealed the signed F₃ Coxeter-mark and connecting-rank duality theorem, including central minus, cycle dimensions, and symplectic perfectness.
- Sealed the nine-node equivariant signed-margin grid theorem, including all 112 subgroups, the inertia control, and the scoped torus-duality implication.

- apros 0/0 under `--dupes --strict` on both documents. SHA-256 manifest 8/8 OK. Exact 9 files. PYCACHE=0.
- Both certificate derivations agreed. The checker rejected binary CRLF and digest mismatches in the manifest.

- 16/16 semantic mutants rejected across 8 pairs, 0 semantic crashes, crash_as_kill=0.
- The wrong scorer counted 4/4 staged crashes as kills. Rejected 10 certificate tampers and 16 path probes.
- 1 timeout per suite, with 2/2 sleeper PID deaths after process-group kill and reaping.

Shared stdout SHA-256 `6d388c3df080c21f99ef1503f4522aaa8094c21522b260cb6eea07fac6ff5cd9`. Each replay had 0 B stderr.

| Replay | Wall time (ns) |
|---|---:|
| Isolated | 30,325,990,867 |
| Optimized | 29,626,770,206 |
| Warnings as errors | 29,014,002,782 |
| Read-only copy | 26,020,427,005 |

The three in-place replays ran concurrently. The 0444/0555 copy replay ran separately. The copy was removed after restoring write permission.
