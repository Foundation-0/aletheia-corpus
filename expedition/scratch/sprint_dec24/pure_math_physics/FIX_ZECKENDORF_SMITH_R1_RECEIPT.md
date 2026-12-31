# Fix receipt: zeckendorf_r_family_and_dvr_smith_bounds R1
All 13 findings closed (P1-1, P1-2, P2-1 through P2-11); bundle resealed, exactly 9 files.
P1-1: exit codes 14 CONTROL-REJECT, 15 CHILD-CRASH, 16 HARNESS-ERROR added; crashes and harness failures are never labeled MATH/GUARD rejections; verified live; codes documented in README.
P1-2 + P2-8: mutation suite timeout 240s (outer worker 900s); launch killpg in a finally block on every exit path; timeout control spawns a descendant sleeper and confirms parent and descendant are killed and reaped (timeout_reaped=4, zero orphans).
P2-1: both engines test rank-3 maximality independently: arbitrary small frames satisfy the bound, and an exhaustive frame class attains min(delta,3) exactly at delta 0..3 for primes 2,3,5,7.
P2-2: primitivity contrast in both engines (M=I, depth 1, V=diag(p,1): loss 1 where the formula gives 0).
P2-3: all 17 pairs re-anchored into the main computation body with pinned per-engine rejection reasons; unit_check_kills=0, computation_kills=34.
P2-4: a live crashing mutant claimed as a math case is refused by the classifier in both engines (live_crash_controls=2, fails closed); constant report fields dropped.
P2-5: both engines catch ValueError/RecursionError as CERT-REJECT; tamper suite +2 (integer digit limit, deep nesting).
P2-6: boolean tamper case is now [[2,true, (the True==1 case).
P2-7: scanner closes the f-string format-spec, string-% and reject_float shadowing/decoration gaps; +5 live negative controls (scanner_rejections=54).
P2-9: mutation suite run under () and (-O,) and compared (mutation_parity matched, runs=2).
P2-10 + P2-11: manuscript says "constructed integer witnesses"; README defines L(V)=sum_j c_n(M v_j)-sum_i h_i as the excess over the Smith baseline.
Counts: math_pairs=17, math_rejections=34, certificate_pairs=18, certificate_rejections=36, crash_controls=28, crash_as_kill=0, falsified_crash_as_kill=28, live_crash_controls=2, scanner_rejections=54, manifest_rejections=6, path_rejections=20, temp_rejections=12, timeout_reaped=4, unit_check_kills=0, computation_kills=34.
3-mode stdout SHA-256 (rc 0, empty stderr, byte-identical): e74289b9a898ed98fcd2098e97e663d8a9954859ce2239f73cca5df61490f511
RO 0444/0555 copy in /dev/shm: all 3 modes byte-identical to the real dir, empty stderr, cleaned up. SHA256SUMS.txt 8/8 digests OK (sha256sum -c), LF-only.
apros gate --dupes --strict: README.md 0 failures/0 warnings, MANUSCRIPT.md 0/0. PYCACHE=0; no host paths, internal IDs, repo/org or vendor names in any of the 9 files.
