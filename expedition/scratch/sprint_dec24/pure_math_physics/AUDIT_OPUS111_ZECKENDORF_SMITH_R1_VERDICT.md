VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:11

## Basis and limits
I read all 9 files in full and changed nothing. This session has no execution tool, so three things are **not verified**:
- **No script was run.** Mutation outcomes below come from tracing the source.
- **No SHA-256 digest was recomputed**, including the size-region and Smith case digests.
- **The receipt's live-run claims were not reproduced.**

I also did not open the two cited links.

## Mathematics: no error found

**Fibonacci section**
- **Size region:** both directions hold. Runs compress to a path of `t+k-1` vertices, which gives the bound `F_(t+k+1)`. Separation gives `t+k-1 <= n`, so the budgets sum to at most `n+1`. Zero-size blocks are handled correctly.
- **Exchange step:** `2F_(a+b-1) - F_(a+1)F_(b+1) = F_(a-2)F_(b-2) > 0` for `a,b >= 3`. The iteration ends at `2^(r-1) F_(n+4-2r)`.
- **Cutoffs:** the largest singleton is `F_(n+1)`, so the witness survives every `N > F_(n+1)`. The drop at `N = F_(n+1)`, the `n=3, r=2, N=4` sum-cutoff example and the singleton example (8 against 6) are all correct.

**Smith section**
- **Upper bound:** replacing `D_e` by `D_h` preserves truncated content. Primitivity gives column content at most `h_i <= h_r <= n`. Factoring out column contents gives `sum c_j <= sum h_i + delta`.
- **Attainment:** the construction works in both regimes. Rank one forces `delta = 0` and loss 0.

**Certificate numbers, rederived by hand**
- All 32 size-region counts and all 9 maxima rows match, as does the total of 70 prefix cutoffs.
- The within-capacity counts for ranks 1 to 6 are 28, 58, 80, 94, 100 and 100.
- The Smith totals of 5152 cases, 1840 within and 3312 above also match.

## Verification code: what holds
- **Independence:** the engines import nothing from each other and use different algorithms. Both compute before opening the certificate. The remaining overlap is standard-library use, the same test grid and similar JSON-rejection boilerplate.
- **Exactness:** both engines use only `int`; `Fraction` is allowed but unused. I found no float path in any of the four scripts.
- **Mutations:** every anchor is unique. By trace, all 34 mutants reach `MATH-REJECT`, not a crash.
- **Exceptions:** an uncaught engine exception exits 1, so `classify` cannot count it as a mathematical or certificate kill.
- **Receipt and manifest:** the control counts (17 pairs, 16 pairs, 28, 49, 6, 20, 12) match the source. The source and certificate digests agree between the receipt and the manifest.
- **Path guards:** symlinked roots, scripts and files are rejected, as are `alias/..` paths and temporary directories inside the bundle.
- **`-O`:** there are no `assert` statements to strip, and the flag is passed to child processes.

## P1 findings

**P1-1: Crashes and harness failures are reported as mathematical or guard rejections**
- **Where:** `mutate_zeckendorf_smith.py:76-78, 194, 204, 255-257`; `verify_bundle.py:396, 460-461`
- **Cause:** every `AuditError` prints `MATH-REJECT` and exits 10. That covers a missing source anchor, a surviving mutant and an engine that crashes on the clean baseline. In the bundle verifier, a crashed engine or an internal `OSError` becomes `GUARD-REJECT`, exit 12. This contradicts `README.md:42`, although it does fail closed.
- **Fix:** give `AuditError` its own label and code, for example `14 CONTROL-REJECT`. Give unexpected child exits a separate code, for example `15 CHILD-CRASH`. Propagate both in `successful()`, stop mapping `OSError` from `measure()` to 12, and document the codes.

**P1-2: The whole mutation suite shares one engine's 60-second limit, and a timeout leaves orphans**
- **Where:** `verify_bundle.py:295, 307-308, 415`; `mutate_zeckendorf_smith.py:130`
- **Cause:** line 415 uses the default `timeout=60` for a suite of 96 engine runs on 4 workers.
  - The harness's own 60-second engine timeout starts later, so it can never fire first under the bundle verifier. A slow machine could get a false `TIMEOUT`.
  - On expiry only the harness process is killed. Running engines are orphaned and their temporary copies remain. The outer `killpg` runs only if the outer 300-second limit expires.
- **Fix:** pass `timeout=240` at line 415. In `launch`, when `group=True`, call `killpg` in a `finally` block on every exit path and ignore `ProcessLookupError`.

## P2 findings

**P2-1: Maximality is not tested independently above rank 2**
- **Where:** `independent_oracle.py:358-367`; `README.md:29`; `MANUSCRIPT.md:107`
- **Cause:** arbitrary frames are sampled only for 2x2 matrices with `e=(0,2)` and depth 2. Ranks 3 to 6 check attainment within the constructed family.
- **Fix:** say so in both documents, or add small rank-3 frames.

**P2-2: The finite checks never exercise the primitivity hypothesis**
- **Where:** `independent_oracle.py:359-367`
- **Cause:** the sampled profile has `h_r = n`, where the bound also holds for nonprimitive columns.
- **Fix:** add the control `M=I, n=1, V=diag(p,1)`. Its loss is 1, but the formula gives 0. The same example would show readers why the hypothesis is needed.

**P2-3: Nine of the 17 mutation pairs die at opening unit checks**
- **Where:** `verify_zeckendorf_smith.py:176-180, 303-306`; `independent_oracle.py:195-199, 323-326`; `mutate_zeckendorf_smith.py:162-173`
- **Cause:** the pairs are seeds, overlap, adjacency, prefix endpoint, singleton, truncation, primitivity, rank one and valuation. They show the unit checks work, not that the main computation detects the fault. `classify` also ignores the rejection reason.
- **Fix:** pin the expected reason for each mutant, and report unit-check kills separately from computation kills.

**P2-4: The crash-as-kill self-check tests only the tally**
- **Where:** `mutate_zeckendorf_smith.py:194, 220-225`; `verify_bundle.py:351, 423`
- **Cause:** `trial()` raises on any mismatch, so `crash_as_kill` can only ever be 0. The 28 "falsified" records are relabelled after classification. `temp_created_entries` and `pycache` are also always 0, because earlier guards raise first.
- **Fix:** submit a live crashing mutant as a claimed `math` case and require that it is refused. Drop or annotate the constant fields.

**P2-5: Some malformed certificates crash the engines**
- **Where:** `verify_zeckendorf_smith.py:72-76`; `independent_oracle.py:70-74`
- **Cause:** an integer literal over Python's digit limit raises a plain `ValueError`, and deep nesting can raise `RecursionError`. Neither is caught, so the result is a traceback instead of `CERT-REJECT`.
- **Fix:** catch `(ValueError, RecursionError)` and add both cases to the tamper suite.

**P2-6: The boolean tamper case misses the case that matters**
- **Where:** `mutate_zeckendorf_smith.py:153`
- **Cause:** it replaces `2` with `true`, which already differs in value. The real risk is `True == 1`.
- **Fix:** replace `[[2,1,` with `[[2,true,`.

**P2-7: The purity scanner has gaps, none used by the current sources**
- **Where:** `verify_bundle.py:143-185`
- **Cause:** it does not reject float formatting such as `f"{x:.2f}"` or `"%f" % x`. The `reject_float` check also misses shadowing by a function parameter or class, and a decorated `reject_float`.
- **Fix:** reject non-empty `FormattedValue.format_spec` and `%` applied to string literals. Also reject `ast.arg` or `ClassDef` nodes named `reject_float`, and any decorator on it.

**P2-8: The timeout control has no descendant process**
- **Where:** `verify_bundle.py:373-382`
- **Cause:** the sleeper spawns nothing, so the control cannot tell a group kill from a single kill. It would not detect P1-2.
- **Fix:** have the sleeper start a child, and check that the child is gone.

**P2-9: The mutation suite is not covered by the `-O` parity record**
- **Where:** `verify_bundle.py:408-415`
- **Cause:** parity compares only clean engine output. The suite runs under `-O` only if the caller does.
- **Fix:** run it once under `-O` and compare counts, or state the limit.

**P2-10: One sentence about determinants is too broad**
- **Where:** `MANUSCRIPT.md:85`
- **Cause:** "In the integer examples its determinant has absolute value `p^delta`" is false for the oracle's sampled frames. For example, `diag(1,3)` at `p=2` has `delta=0` and determinant 3.
- **Fix:** write "In the constructed integer witnesses".

**P2-11: The README misdescribes the Smith quantity**
- **Where:** `README.md:3, 11`
- **Cause:** it says contents "increase after truncation", but the change comes from the choice of frame. "Loss" is undefined there and actually names a gain over `sum h_i`.
- **Fix:** define `L(V) = sum_j c_n(M v_j) - sum_i h_i` in the README. Describe it as the excess of truncated column content over the Smith baseline.

The attribution to Lekkerkerker, Zeckendorf and Smith is appropriate, and the proofs are otherwise clear.
