# QEC G1 blinded audit repair receipt

| Finding or check | Result |
| --- | --- |
| P1-1 | Both engines use the exact Bloch, qutrit plus and complex entangled projectors. Reversing the qutrit phase changes `-1/54` to `1/27`. Suppressing the Pauli phase changes `(-16/729, 0)` to `(16/729, 4/243)`. |
| P1-2 | Each of 34 paired faults must fail an engine’s live mathematical check and disagree with the other engine’s live exact output. Certificate tampering has its own count. |
| P1-3 | Removed the public tracking scanner and token probe. Replaced project shorthand with mathematical descriptions in both documents. |
| P1-4 | Added point-of-use and per-row citations. All three duals and LP witnesses match Arifuddin’s pinned source. The manuscript credits prior bounds and states the new tensor proof and qutrit relaxation. |
| P2-1 | Gave the Weyl labels, markers, basis, contrast count and vector, quadratic-form vector, free-site variables, block indices, dual constant and enumerator transform distinct symbols. |
| P2-2 | Defined distance and the rank-one purity convention, stated and proved G1 necessity, and made the dual-term list parallel. |
| P2-3 | Added the Python 3.9+ POSIX guard and documented it. The seal records CPython 3.14.8 on Linux. |
| P2-4 | Use the system temporary directory and reject locations inside the bundle, including a symlink into it. |
| P2-5 | Reject symlinked root components and probe CRLF manifests in check and write modes. |
| P2-6 | Injected seven exception types, including `OSError`, in two stages per engine. All 28 controls were classified as crashes. |
| P2-7 | Reject inexact constructors, imports outside the allowlist, and unchecked powers. Both exact integer power routines reject a negative exponent. |
| P2-8 | Contract the raw Gram matrix averaged by permutation generators and compare it with the polynomial blocks. |
| Seal and parity | Fresh `--write` passed. All three `--check` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) passed with identical stdout, empty stderr and zero file, mtime or hash changes. |
| Bundle stdout | Bundle stdout SHA256 for all three modes is `0da06378dfa72c8ef489b4d6763490ea7fa53783dec3f7805d09b1030e066bfb`. |
| Manifest | `SHA256SUMS.txt` covers all 9 other files. `sha256sum -c` returned 9/9 OK. |
| Mathematical checks | `source_logic_kills=68` (34/34 per engine). `crash_as_kill=0`. Unexpected crashes and evidence-only mismatches both totalled zero. |
| Tamper checks | `certificate_tamper_refusals=59` (35 primary, 24 oracle). Bundle refusal tests passed 38/38 for check and 38/38 for write. |
| Prose gate | apros passed with 0 failures and 0 warnings. |
| Filesystem checks | Read-only copy passed at `0444/0555` and was removed. Relative root passed. Final and parent symlink roots and a temporary-directory alias into the root were refused. |
| Bytecode | `PYCACHE=0`. |
