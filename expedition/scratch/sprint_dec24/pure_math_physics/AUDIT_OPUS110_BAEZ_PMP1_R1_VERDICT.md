# Audit report

**No execution was possible.** I had only file reading and search, with no shell. I did not run the replay, mutations, `-O` / `-W error` modes, SHA-256 checks or file-mode checks. Statements about code behaviour come from tracing the source. All digests, stdout parity, timings and `0444/0555` modes are unverified. I also could not open the cited URLs.

**Overall:** the theorem, the sharpness proof and the shipped arithmetic hold up, with no P0. Three verification or hygiene requirements in your checklist are not met (P1). The rest is hardening and exposition (P2).

## What I confirmed

**Mathematics, re-derived by hand**
- **Reduction:** `p_k = q^(g-k) p_(2g-k)`, and `P = X^g Q(X+q/X)` exists and is unique. Purity is equivalent to all roots of `Q` being real with `y² ≤ 4q`, endpoints included.
- **Traces:** these all check out:
  - the Newton relations and `e_(2g-k) = q^(g-k) e_k`;
  - the factor 1/2, including at `m=0` and at endpoints;
  - `s_(-k) = s_k/q^k`;
  - the first `g` traces determine `P`, `Q` and every `u_m`.
- **Dual Hankel forms:** both directions are correct. The ranks are `r` and `#{y_a² < 4q}` for repeated and boundary roots. The interpolants are real and have degree at most `g-1`.
- **Sharpness:** Family B works for every `g ≥ 1`, and all five `ε` values are right. Genus 1 is handled correctly, since only a real escape is possible there. Family A's conclusion is true, but its proof has a small gap (P2-1).
- **Curves:**
  - The certificate contains exactly 162 quintics (40 with `c₀=0`, 61 with `c₀=1`, 61 with `c₀=2`), matching `3⁵−3⁴`.
  - I re-derived most of the four table rows by hand, including all of genus 1 and the key genus-4 count `N₄=154` with `Q=(Y²−6)²`.
  - I spot-checked several quintic records. I did not recompute all 165.

**Engines**
- The oracle imports nothing from the primary verifier. It uses different algorithms for reduction, traces, inertia, point counts and trace recovery. Only the path-guard code is duplicated.
- Neither engine contains a float, a true division or an `assert`.
- The certificate is regenerated and compared by bytes, never parsed for trust.

**Controls, by tracing**
- All mutation anchors occur exactly once, and each mutant I traced reaches a `MATH REJECT`.
- The totals 28, 28, 24, 34 and 44 match the code.
- Guards run before any write, and all 34 scanner negatives give the expected reason.

## P0

None.

## P1

**P1-1. Undefined project label in public prose.** `README.md:3` opens with "This Foundation-0/math0 study". The term is defined nowhere and reads as an internal programme label, which your checklist forbids. Replace it with "This study".

**P1-2. Five of the 14 mutation "pairs" do not inject the same error.** Every mutant should be killed, but `mutate_weil_purity_hankel.py:68` ("corresponding proof obligations") and the `paired=14` total overstate the pairing.

| Lines | Primary error | Oracle error |
| --- | --- | --- |
| 88–90 | zero pivots counted as positive | square-free reduction skipped |
| 101–103 | zero-diagonal congruence pivot disabled | Sturm remainder not negated |
| 107–109 | `s_(-k)` uses `q^k` instead of `q^(-k)` | folded-count correction dropped |
| 110–112 | factor 1/2 removed | zero eigenvalues not stripped |
| 113–115 | zeros counted as negative | `λ → −λ` reflection omitted |

- The label at line 110 names two different faults itself.
- The oracle's own trace recovery (`independent_oracle.py:396-406`) is never mutated and never runs in `--stage math`. The oracle side of the central "first `g` traces determine `P`" step therefore has no mutation coverage.
- Fix: re-pair these rows, or relabel them as independent per-engine mutations. Add a mutation of `recover_curve`.

**P1-3. The crash accounting does not show what it reports.**
- **Crashes precede the math.** For stage `math`, the `raise` is inserted before `cases = math_suite()` or `cases = math_cases()` (`mutate_weil_purity_hankel.py:245,247,254-255`). These are real runtime crashes, not syntax errors, but no mathematical code has run when they fire. Certificate-stage crashes do occur after the math suite.
- **`crash_as_kill` cannot be non-zero in production.** At lines 159–162 it equals `kills − count(kind)`, and `credit_crashes` is only ever true in the self-test at line 263. The final `crash_as_kill=0` is also a hard-coded string (line 300).
- **Practical effect:** the real protection is the per-result `require` at lines 180 and 237, which is sound. The metric itself adds no evidence.
- Fix: raise from inside a math function, and compute and print the count from observed outcomes.

## P2

1. **Family A simplicity gap** (`MANUSCRIPT.md:101`). Strict monotonicity gives one distinct real root for odd `g`, not a simple one, and the nonreal-pair conclusion needs multiplicity below `g`. Add that `X^g` takes two distinct nonzero values, so `P` has `2g` distinct roots and `Q` is square-free.

2. **Undefined or overloaded notation.**
   - "Weil-pure" is used at `MANUSCRIPT.md:83` without a definition.
   - "Localizing rank" first appears at line 166.
   - `D_n(Y;q)` at line 125 lacks its initial values.
   - `m` is both a multiplicity and a moment index.

3. **Second form not attributed** (`MANUSCRIPT.md:5-9`, `README.md:7`). The form weighted by `4q−y²` is a classical weighted Hermite form, also known as a localizing matrix in moment theory. The text credits only the first form. Add a citation so the form does not look new.

4. **Held-out wording** (`MANUSCRIPT.md:157`). "The higher counts in each record are checked" is vacuous for genus 4, where all four counts are used for reconstruction.

5. **Exactness scanner accepts bypasses** (`verify_bundle.py:91-206`). Neither bypass is used in the shipped code.
   - `Fraction("%.3f" % Fraction(1, 3))` passes, because `Mod` and string literals are allowed. It rounds through a float.
   - `o = os` followed by `o.remove(...)` evades the module allowlist, because attributes on aliases are checked only against `MEMBERS`.
   - Reject `%` with a string left operand, reject module names used as bare values, and add negative controls for both.

6. **Exit labels are conflated.**
   - `verify_bundle.py:422-424` reports `OSError`, `TypeError` and `KeyError` from anywhere in the replay as `GUARD REJECT`, so an internal crash looks like a guard refusal.
   - Scanner, certificate-digest and receipt failures get the same label (lines 75, 400, 411).
   - `mutate_weil_purity_hankel.py:292-297` does not catch `OSError`, so an unwritable temp directory gives a raw traceback.

7. **Timeout budget is inconsistent.**
   - Each mutation child may take 8 s (`mutate_weil_purity_hankel.py:155`), but all 84 children share 35 s (`verify_bundle.py:403`). A loaded machine averaging over about 0.42 s per child will time out. The failure is labelled correctly, so this is a false alarm, not a false pass.
   - The control at `verify_bundle.py:348-355` tests only `subprocess`, not the `TIMEOUT` label or exit code 25.

8. **Symlink rule is undocumented** (`README.md:9-15`). The guard refuses any symlinked path component, so a default macOS `TMPDIR` under `/var` will be refused. State the requirement.

9. **Receipt mostly unchecked** (`BUNDLE_RECEIPT.json`, `verify_bundle.py:409-411`).
   - Only `replay_stdout_sha256` is compared. The replay modes, read-only modes and `stderr_bytes` are assertions.
   - `/dev/shm` (line 36) is a host path.
   - `prose_gate` (lines 23–31) refers to a tool that is not in the bundle.

10. **Extra-file inventory control covers one entrypoint** (`verify_bundle.py:334-338`). All four contain the check, but only the runner is tested against an extra file.

11. **Inconsistent decoding** (`mutate_weil_purity_hankel.py:155`). `text=True` uses the locale encoding, while files are read as explicit UTF-8 and the runner compares bytes. It is harmless for current ASCII output, but set `encoding="utf-8"`.

VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:11
