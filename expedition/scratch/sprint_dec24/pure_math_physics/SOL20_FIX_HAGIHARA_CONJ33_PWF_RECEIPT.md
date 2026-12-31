# Hagihara Conjecture 3.3 audit receipt

| Finding or check | Result |
| --- | --- |
| P1-1 | Manuscript §6 gives \(B_p/k=k\mu\) and the exact \(N_{12}=O(x^2)\) cancellation. Both verifiers check the identity and the order. |
| P1-2 | Manuscript §9 numbers the cubic band, coupling order and boolean order errata. Each quotes the original and gives its source digest, pinned correction and effect. |
| P1-3 | Both verifiers derive the Euler matrix, characteristic polynomial and \(b\) from its discriminant. They also derive \(c_1\), the rotation shear and both \(a=1\) gaps, and test Vieta through a companion factorisation. |
| P1-4 | Direct `refined` and `block` evaluations give \((8/9,15/4,5/2)\). `source_logic_kills` is 38 per verifier, all `REJECT algebra`. `certificate_tamper_refusals` is 8 per verifier, all `REJECT certificate`. |
| P1-5 | Six exception types run inside each guarded computation. The 12 controls use raw exit status and stderr. `crash_as_kill=0`. |
| P2-1 | README states the rationality, no-poles, nonzero \(Q(n)\), \(P\) range and strict leading-term hypotheses. |
| P2-2 | Manuscript gives distinct notation for the two threshold parameters, cone ratio, real diagonal, local coordinates and derivative. |
| P2-3 | README and runner specify Python 3.9+ on POSIX. Python 3.9.25 reproduced the sealed output. |
| P2-4 | Added CRLF manifest refusal, leaf and parent symlink refusal before resolution, and a `TMPDIR` placement probe with the directory inside the bundle. |
| P2-5 | All four Python sources are checked by AST. Fifteen probes cover inexact literals, APIs, division and powers. Twenty added runs on source copies confirm the guard applies to every script. |
| P2-6 | Public files use descriptive witness names, `verify_bundle.py` and `VERIFICATION.json`. The hygiene scan uses generic patterns. |
| P2-7 | Six recurrence witnesses check strict failure order and sign, nonzero \(Q\), eventual sign and finite sign changes. Manuscript §5 identifies cubic contact outside strict failure. |
| P2-8 | Manuscript pins both earlier studies to commits and gives Hagihara's versioned wording and condition (II) formulas. |
| Modes | Fresh `--write` and all three `--check` modes exited 0. The audit command used a temporary external `run_r4.py` alias. Checks had identical stdout, empty stderr and unchanged inventory, modes, mtimes and file hashes. |
| Stdout hash | Stdout SHA-256 for `-I -B`, `-I -O -B` and `-I -B -W error` is `f49c3e443b9a8d8c9c225ebcea3a20d9df404050ffaf1f631b3c58ebe266b2c3`. |
| Filesystem | Relative root and in-bundle `TMPDIR` checks passed. Both symlinked roots exited 3. The `0444/0555` copy passed unchanged and was removed. |
| Manifest and prose | `SHA256SUMS.txt` covers all 8 other files, 8/8 OK. The apros gate reported 0 failures and 0 warnings. `PYCACHE=0`. |
