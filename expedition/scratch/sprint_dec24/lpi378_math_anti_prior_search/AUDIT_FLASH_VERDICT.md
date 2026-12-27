# Independent Cross-Family Adversarial Audit — Flash Verdict

**Top-line verdict: PASS_WITH_MINOR_FIXES**

Every mathematical, code-hygiene, and formal-verification check passes under zero-trust
re-execution. The only issues are pre-ship hygiene items (internal codenames and private
repo paths in prose/filenames) that must be cleaned before shipping to `Foundation-0/math0`.
No mathematical or formal claim failed.

Audited directory: `deliverable/` (sealed, 12 files). Audit performed read-only against the
deliverable; all build caches (`.lake/`) and `/tmp` scratch files created during the audit
were deleted afterward; final `sha256sum -c SHA256SUMS` re-verified **12/12 OK** with zero
`.lake`/`*.olean` artifacts remaining.

## 1. Check table

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | `sha256sum -c SHA256SUMS` | **PASS 12/12** | Ran 3× (start, after Lean build cleanup, final); exit 0 every time |
| 2a | Bare `assert` scan (`verify_exact_oracle.py`, `run_all.py`, `src/search.py`, `src/blind_chart_search.cpp`) | **PASS — 0** | No `assert` substring anywhere; scripts use `ensure()`/`raise ValueError` |
| 2b | 3-mode parity `python3 -I -B` / `-I -O -B` / `-I -B -W error` | **PASS** | All exit 0; outputs byte-identical (sha256 `0740e0b7…c9fc8b12`) and identical to sealed `results.json` |
| 2c | Bonus: `run_all.py --audit` end-to-end | **PASS** | Exit 0; C++ search = Python oracle = stored JSON in all 3 modes; "Replaying 56 audited theorems in a fresh environment"; builds only in a temp dir |
| 3a | Forbidden constructs in `lean/AntiPriorChartObstruction.lean` (`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`) | **PASS — 0 hits** | grep exit 1 (no match) |
| 3b | Named `theorem` count | **PASS — 56** | Matches claim; all unique |
| 3c | Fresh `lake build` (toolchain v4.35.0, pinned) | **PASS** | Exit 0, no warnings |
| 3d | `lake env leanchecker --fresh AntiPriorChartObstruction` | **PASS (with caveat, see below)** | Exit 0; verbose: "replaying AntiPriorChartObstruction with --fresh"; import-replay mode also exit 0 |
| 3e | Axiom audit: `#print axioms Carry.<thm>` for all 56 theorems | **PASS** | Every theorem depends only on `propext`, `Quot.sound`, or nothing. No `sorryAx`, no `Classical.choice`, no custom axioms |
| 4 | Independent zero-shared-code math spot-check | **PASS — 0 failures** | See section 2 |
| 5a | `verify_apros_gate.py --dupes --strict` on README.md / FINDINGS.md / WHY_PEEL_AND_THEOREMS.md | **PASS (0 failures)** | README: 0 warnings. FINDINGS: 3 A8 paragraph-too-long warnings. WHY_PEEL: 22 A8 warnings (style only, not failures) |
| 5b | Hygiene grep (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `Why-Peel`, em-dash U+2014) | **FAIL — items found** | No hits for those literal patterns, but codename/prose items found — see section 3 |

### Caveat on check 3d (leanchecker semantics — important for future audits)

`leanchecker` is **not an axiom auditor**. Per its own source
(`toolchains/leanprover--lean4---v4.35.0/src/lean/LeanChecker.lean`, docstring: *"This is not
an external verifier, simply a tool to detect 'environment hacking'"*), it replays olean
constants through the kernel to detect environment tampering. A negative control performed
during this audit (a copy of the project with a planted `sorry` **and** a planted `axiom`)
also exited 0 silently — confirming leanchecker does not flag `sorry`/axioms. Therefore:
- leanchecker `--fresh` exit 0 here certifies **kernel-replay integrity** of the olean (no
  environment hacking), which passed.
- The "standard axioms only" conclusion rests on the independent `#print axioms` run over
  all 56 theorems (check 3e), which is the authoritative axiom audit and passed. Source grep
  (3a) independently confirms no `sorry`/`axiom` text exists.
- Note: bare `leanchecker` (no module arg) is broken in this project because the lake package
  name (`carryWindows`) differs from the lib/module name (`AntiPriorChartObstruction`); the
  correct invocation is `lake env leanchecker AntiPriorChartObstruction`.

## 2. Independent spot-check table (zero shared code)

Method: standalone script written from the claims in `FINDINGS.md`/`README.md` only — greedy
Zeckendorf supports (position p ↔ F_{p+2}), pure `int` arithmetic, own formal-concept
enumeration (inclusion-maximal bicliques = concepts, proven and implemented independently).
Brute force over all 2^N subsets for N ≤ 21, cross-validated against an independently written
Next Closure enumerator at every N ∈ [4,21] (18/18 identical); Next Closure used for N=32.
Script lived in `/tmp` and was deleted after the run. **Total failures: 0.**

| Claim | Scope | Result |
|-------|-------|--------|
| Corner-deficit identity `2F_n − F_{a+1}F_{b+1} = F_{a−2}F_{b−2}`, a,b ≥ 2, a+b = n+1 | all n ≤ 25 | **PASS** (every (n,a,b)) |
| Peak area = `2F_n` for `F_{n+1} < N ≤ F_{n+2}` | every N ∈ [4,21] (superset of audit list, **incl. N=11** which the audit list skipped — it also passes: peak = count = 10 = 2F₅) | **PASS** (18/18) |
| Count of ordered inclusion-maximal rectangles = `2F_n` (incl. exactly 2 one-sided cases) | every N ∈ [4,21] | **PASS** (18/18; onesided = 2 always) |
| Witness `{0, F_{n+1}} × [F_n]` carry-free, area `2F_n` | every N ∈ [4,21] | **PASS** (18/18) |
| Tied ordered peaks `= 2 + 2·1{N ≥ F_{n+2} − (2 − (n mod 2))}` (n ≥ 4); 2 at n = 3 | every N ∈ [4,21] (n = 3..6) | **PASS** (18/18). n=4 (N=6,7,8): 4 peaks; n=5: N=9,10,11 → 2, N=12,13 → 4; n=6: N=14–18 → 2, N=19–21 → 4 |
| N=16: Zeckendorf vs binary | peak/peaks/total | Zeck: **16 / 2 / 16**; binary: **16 / 14 / 16** |
| N=32: Zeckendorf vs binary | peak/peaks/total | Zeck: **26 / 2 / 26**; binary: **32 / 30 / 32** — matches FINDINGS ("At N=32 peak areas 26…32; binary has 30 peaks and Zeckendorf two") |
| Beatty-floor counterexample | first carry-free transfer failure | **PASS**: first failure at (a,b) = (1,3); 1+3 = 4 is carry-free (supports {0}∪{2}); β(1)+β(3) = 1+4 = 5 ≠ 6 = β(4), β(i) = ⌊iφ⌋ via pure-int `(i + isqrt(5i²))//2` |
| Root 3 of `x²−x−1 ≡ 0 (mod 5)` fails to lift mod 25 | exhaustive | **PASS**: unique mod-5 root is 3; all x ≡ 3 (mod 5) give x²−x−1 ≡ 5 (mod 25), none ≡ 0 |

Note on the audit checklist's N=16/N=32 parenthetical: "Zeckendorf peak area 26 with 2 peaks;
binary peak area 32 with 30 peaks" are the **N=32** values. At N=16 the independently
measured values are Zeckendorf 16 (2 peaks) and binary 16 (14 peaks) — both consistent with
the deliverable's formulas (2F₆ = 16; binary 2⁴ = 16 with 2⁴−2 = 14 ordered peaks).

## 3. Pre-ship fixes required (hygiene — none mathematical)

1. **Rename `WHY_PEEL_AND_THEOREMS.md`** — the filename embeds the internal codename
   `WHY_PEEL`. It is referenced from `README.md:12,19`, `FINDINGS.md:12,17,26`, and
   `SHA256SUMS:3`. Rename (e.g. `PROOFS_AND_THEOREMS.md`), update all references, regenerate
   `SHA256SUMS`.
2. **Scrub prose codenames in that file**: line 155 header `## Recursive why-peel` and
   line 170 "accompanying peel".
3. **Remove/anonymize private repo paths** in `WHY_PEEL_AND_THEOREMS.md:170-171`:
   `eim1_pure_math_opus56/PROOFS_AND_BOUNDS.md`, `astra_eim1_bare_chip_and_laver/EIM1_BARE_CHIP_BINARY_THEOREMS.md`,
   `phi_keystone_continuum_strike/deliverable/FINDINGS.md`, `opus56_laver_second_order/LAVER_SECOND_ORDER_RECONSTRUCTION.md`,
   `portal_dec26_conjectures_laver/deliverable/laver_audit/AUDIT.md`. These name internal
   sibling projects and must not ship to an external repository. (Line 172's
   `Math0/Frontier/OEIS/A373359.lean` reference is presumably acceptable if the destination
   is math0 — confirm before shipping.)
4. **Optional (style, not failures)**: 25 A8 paragraph-too-long warnings from the apros gate
   (3 in FINDINGS.md, 22 in WHY_PEEL_AND_THEOREMS.md; limit 420 chars).

Clean already: no `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q` strings and
no em-dashes (U+2014) anywhere in the tree.

## 4. Conclusion

The sealed deliverable's claims reproduce exactly under independent re-execution: checksums
intact, zero bare asserts, byte-identical 3-mode JSON matching the sealed `results.json`,
a clean 56-theorem Lean development with only standard axioms (`propext`, `Quot.sound`) and
successful fresh kernel replay, and every spot-checked mathematical identity, extremum,
count, tie formula, and counterexample confirmed by zero-shared-code brute force. The
deliverable is mathematically and formally sound; ship it only after the section-3 hygiene
fixes (codename filename/prose and private path references) are applied and `SHA256SUMS`
regenerated.
