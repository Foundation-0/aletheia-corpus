# Kernel GPU ABI PR receipt

| Field | Result |
|---|---|
| PR | https://github.com/Moissanite-Labs/kernels/pull/120 (OPEN, base `main`) |
| Branch | `studies/hybrid-inference-sm89-kernel-abi` |
| Commit | `639a111964b51c1deb279f691be9e5db9f8fc51b` |
| Files | Staged 7 files with no prompts or logs. Manifest check passed 6/6 entries. |
| Standalone | Verifier and CPU entry point returned RC=0 with empty stderr. |
| Modes | Three isolated modes returned RC=0, byte-identical stdout, 0 B stderr and PYCACHE=0. |
| Counts | ECC 640/640 and 204,480/204,480, undo 160/160, graph 65,536, guards 4,835, widths 8/8. |
| Stdout | SHA-256 `ca5bbdf11f7303da45180843f69ac0f5cdbb957c6c52c17ba05a7d179029db41`. |
| Prose | Local documents and PR body passed with 0 failures and 0 warnings. Live body was byte-identical and passed again. |
| Grep | 0 home paths, 0 em or en dashes and 0 campaign identifiers. |
| Sources | Python files stayed byte-identical to the sealed inputs. No external-path patch was needed. |
| Boundary | **NO_FORCED_LINK:** GPU benchmarks are unrun pending dedicated hardware execution. All verified results are exact CPU bit-parity. |
| Cleanup | Temporary clone, PR bodies and test outputs were removed. |
