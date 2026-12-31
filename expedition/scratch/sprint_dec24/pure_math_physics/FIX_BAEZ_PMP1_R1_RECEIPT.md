# FIX BAEZ PMP1 R1 receipt

Bundle `baez_pmp1_minimal_trace_weil_purity` resealed; exactly 9 files; certificate digests unchanged (math 4f892818…, cert c7b14b4f…), zero arithmetic regressions.
P1-1: README.md:3 now "This study"; grep over all 9 files confirms zero repo/org names, internal IDs, /home/ paths, model/vendor/CLI names.
P1-2: 15 mutation pairs (was 14). The 5 mismatched rows realigned so every (primary, oracle) pair injects the same conceptual error (zero eigenvalues counted positive; negative count via positive rule; elimination negation dropped; reduction scale exponent; sharp-pair scale check). New "trace recovery sign" pair mutates recover_curve, now exercised in --stage math by a live "control trace recovery" check. All 30 mutants MATH REJECT in pure-math mode.
P1-3: crash raises injected inside the math computation loops, after a full record is computed; crash_as_kill is computed dynamically from observed outcomes and printed dynamically; live self-check confirms a crash-crediting policy yields crash_as_kill=6>0 and fails.
P2-1: Family A gap closed: w=X^g gives w^2+3w+1=0 with two distinct nonzero roots, so the lift has 2g distinct roots, Q is square-free, and a nonreal pair exists for every g>=2.
P2-2: Weil-pure, localizing rank, and D_n(Y;q) initial values (D_0=2, D_1=Y) defined; multiplicity notation m changed to mu (moment index m kept).
P2-3: classical weighted Hermite form with weight 4q-y^2 (localizing matrix in moment theory) credited in README.md and MANUSCRIPT.md sections 1 and 4.
P2-4: held-out wording precise: for g<4 counts N_{g+1..4} are held out (324 genus-two checks); for g=4 all four counts specify the degree-8 polynomial, no held-out count.
P2-5: scanner rejects % with a string left operand (literal, f-string, or string-assigned name) and module names used as bare values; 4 new negative controls (exactness 34->38).
P2-6: distinct labels/codes at every layer: 20 MATH, 21 CERTIFICATE, 22 GUARD, 23 CRASH, 24 AUDIT, 25 TIMEOUT, 26 RECEIPT; verified live (receipt tamper -> 26; unwritable TMPDIR -> "CRASH audit PermissionError" 23, no traceback).
P2-7: budgets 10 s per mutation child, 30 s engine children, 900 s outer audit wrapper (86 children x 10 s = 860 s); Popen process-group killpg reap on timeout with pipes closed (no ResourceWarning under -W error); new TIMEOUT label/exit-25 control (guard controls 44->48).
P2-8: README documents the symlink refusal and TMPDIR requirement. P2-9: every receipt field now verified against live values (exact 15-field comparison); /dev/shm host path and unverifiable assertion fields removed. P2-10: extra-file inventory control tested against all 4 entrypoints. P2-11: mutation child decoding explicit UTF-8.
Counts: paired=15 math_kills=30 tamper_cases=14 certificate_refusals=28 crash_controls=24 crash_as_kill=0 guard_controls=48 exactness_controls=38.
3 modes (-I -B, -I -O -B, -I -B -W error): exit 0, stderr 0 bytes, stdout byte-identical, SHA-256 65c0247b48b37ffc47fb53cc17c1c8aa61769453160c3f7c252b25afaccd5352 (matches receipt replay_stdout_sha256).
RO copy (0444 files / 0555 dirs) in /dev/shm: exit 0, empty stderr, identical stdout SHA-256; directory deleted cleanly afterwards.
SHA256SUMS.txt: LF-only, 8/8 OK via sha256sum -c. apros gate --dupes --strict: README.md 0 failures / 0 warnings, MANUSCRIPT.md 0/0. PYCACHE=0.
