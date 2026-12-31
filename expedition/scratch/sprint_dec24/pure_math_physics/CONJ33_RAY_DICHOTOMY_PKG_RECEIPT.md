# Hagihara positive-ray dichotomy verification receipt

- Sealed inventory has 8 listed files plus the manifest. All 8 SHA-256 entries matched.
- 91 exact checks ran in the primary verifier and 91 in the independent oracle.
- Both verifiers rejected 34 source mutations each.
- Both verifiers rejected 8 certificate changes each.
- 10 injected exceptions yielded `crash_as_kill=0`.

- R4 passed 19 hygiene probes and 12 refusal probes.
- All three modes gave stdout SHA-256 `74d379fa6bd9a0aa03f27a5d471597a203958607be511738a4f5abc3cae052dc`.
- All three modes exited zero with byte-identical stdout and empty stderr.

- Relative and absolute roots passed. The read-only copy used file mode `0444` and directory mode `0555`.
- File hashes, modes and modification times stayed unchanged during checks and an idempotent write.
- Apros reported 0 failures and 0 warnings. `PYCACHE=0`.
