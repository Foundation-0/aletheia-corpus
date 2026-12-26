# PR #211 Reviews & Comments

## Review 6426462113 by orda-aska (CHANGES_REQUESTED) at 2026-12-19T21:32:26Z

Verdict: request changes (all of it is fixable, and none of it is a flaw in the arithmetic). The headline Lean claim isn't re-checked by CI, and the framing of findings 1 and 2 reads stronger than their status labels.

**What the PR does.** It adds `studies/post-abc-frontier-atlas`. The study has an atlas of about 60 targets and nine strategies, all tagged by provenance. It has a written argument (`CURVES_SHORT_CERTIFICATES.md`) that two-variable Diophantine equations are decidable and have polynomially short integer points, relative to the upstream `siegel_effective`. It has an exact-integer "prize ladder" (`ladder.py`, `CERT.json`) for how small an abc constant must be to settle Waring, Brocard and (as calibration) Fermat. And it has a Lean file (`MahlerWaring.lean`) deriving the Waring ideal condition for `k >= 2^(2^113+6)` from an abc hypothesis. The hedging in the README ("Where it stops", `recall` tags, N0 novelty) is unusually honest.

**What I ran and checked.**
- `sha256sum -c SHA256SUMS` passes for all 14 files.
- `ladder.py --check` passes (17 checks) in the plain, `-O` and `-W error` modes on Python 3.13, with byte-identical output across the modes. Changing a constant (`K_WARING`) makes the check fail, so it is not vacuous. The script uses integers only.
- I re-derived the ladder by hand and it is correct.
  - The Waring chain gives `2^(3k) <= 1296 K^3 (s/g)^4 (q+1)/g`. Using `s < q` and `(q+1)2^k <= 2*3^k` then gives `256^k <= 41472 K^3 243^k`. The 41472 is a valid, slightly lossy constant, since `q^4(q+1) <= (q+1)^5` supplies the factor 2^5.
  - The budgets 11,819,467 (Waring), 8,853,759,374,399,085 (Brocard) and 66,571,992,902 (Fermat) match my recomputation.
  - The exponent counts check out: `12n+89` at n=2 gives 113, at n=1 gives 101 and at n=0 gives 89.
  - The `(9/4)^(1+eps) < 3`, `eps < 0.3548` remark is right.
- I read the Lean statements critically. There is no `sorry`, `axiom` or `native_decide`. `abcCubed_of_shape`, `real_core`, `waringIdeal_of_abcCubed` and `waringIdeal_of_doubleExp` match the prose threshold `58D+218 <= 64D`. I could not build Lean in the sandbox, so I did not re-check the compile.
- The `AbcExplicitShape` / `UpstreamAbcExplicit` statements have the same shape as the upstream call already used by merged `studies/effective-abc-bounds` (`Theorems.abc_explicit 1 ...` with `1 + 1/((n:R)+1)` and `2^(2^(12*n+89))`).
- I read the CI workflow and the repo-level README entry. I found no broken links except the open-PR paths noted at the end.

**Key findings.**
1. **The headline Lean result is not machine-rechecked anywhere.** CI never invokes `lake`. It only greps the committed text file `MahlerWaring.build.txt` for `EXIT=0` (workflow line 46), and that file records the axiom lines but not the toolchain, Mathlib rev or command. The Lean file is Mathlib-only, so a build is cheap. `abc-erdos-closures-ci.yml` does exactly this with `leanprover/lean-action`, `lake build`, `leanchecker` and an axiom check. Please add the same job. As it stands, the "formally checked" label rests on a transcript nobody can re-run automatically.
2. **The abc "upstream shape" is hand-transcribed, and the bridge to the real theorem is uncompiled.** `UpstreamAbcExplicit` is a copy of the upstream statement, and `waringIdeal_unconditional_of_upstream` sits in a comment. Merged `studies/effective-abc-bounds` already pins `lsernau/abc-lean@6b1a33c` as a Lake dependency and applies `Theorems.abc_explicit` directly. Doing the same here would turn "hypothesis in the upstream shape" into a compiled `waringIdeal_of_upstream_abc : ... k >= 2^(2^113+6) -> WaringIdeal k` relative to the upstream theorem. That is the claim a reader will assume the study already makes. It also removes the risk that the copy has drifted from the upstream statement.
3. **Overclaiming and status-label drift in the README.**
   - Finding 2 says the bound "is proved in Lean here". The Lean file proves only the arithmetic condition `r + q <= 2^k`. The Dickson/Pillai/Niven implication to `g(k)` is explicitly not formalised (stated in the Lean docstring, not in finding 2 or in the root README entry).
   - Finding 1 is headlined as "are decidable, and more". The status is a written argument, relative to an unaudited upstream theorem, and `CURVES_SHORT_CERTIFICATES.md` says the real-quadratic genus-0 case of Theorem B was "not checked line by line". The doc also calls the Siegel-implies-decidability implication folklore. Please make the headline say "conditional on effective Siegel" and carry the Theorem B gap into the README sentence "all have polynomial bit-length", not only into "Where it stops".
4. **`ladder.py` checks the arithmetic, not the derivations.** It checks the budgets given the formulas, but `fermat_budget` is close to a tautology and the Brocard/Fermat inequalities (`rad(n!) <= 4^n`, `n! >= (n/3)^n`, `z^n <= K(xyz)^2`) are only in prose. I verified them by hand and they hold. A sentence saying the script covers the arithmetic only would match "17 checks" to what is checked.
5. Nit: README Credits and `STRATEGIES.md` link `studies/rational-abc-commentary` and `studies/alpoge-oai-tower-fidelity-bridge`, which exist only in open PRs (#147, #98). They are flagged as "open" in the text, but the paths 404 on main for now.

Nothing here blocks the content. A Lean CI job, the compiled upstream bridge and the label tightening would bring it in line with the sibling studies.

---
_Generated by [Claude Code](https://claude.ai/code)_


# Inline Review Comments

## Comment 4990035231 (in_reply_to=None) by orda-aska at 2026-12-19T21:32:26Z on `.github/workflows/verify-post-abc-frontier-atlas.yml` (line=46)

This only greps a committed text file; nothing builds `lean/MahlerWaring.lean`, so the check can never fail on a Lean regression. The file is Mathlib-only, so an `abc-erdos-closures-ci.yml`-style job is cheap: `leanprover/lean-action` with `lake-package-directory`, then `lake build`, `leanchecker MahlerWaring`, and an axiom check. That would let the README call the Lean result checked rather than recorded.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990035237 (in_reply_to=None) by orda-aska at 2026-12-19T21:32:26Z on `studies/post-abc-frontier-atlas/lean/MahlerWaring.lean` (line=295)

`UpstreamAbcExplicit` is a hand copy of `Theorems.abc_explicit`, and the real bridge is only in the trailing comment. The merged `studies/effective-abc-bounds` already pins `lsernau/abc-lean@6b1a33c` in its lakefile and applies `Theorems.abc_explicit` directly. Adding that dependency here and compiling the bridge would turn the headline into a theorem relative to the actual upstream statement, and would catch any drift between the copy and upstream (casts, the `1 + 1/(n+1)` exponent, the `12n+89` tower).

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990035241 (in_reply_to=None) by orda-aska at 2026-12-19T21:32:26Z on `studies/post-abc-frontier-atlas/ladder.py` (line=167)

This check is close to a tautology (`bit_length` of a literal, and `b_fermat > 0`). The same applies to the Brocard/Fermat derivations, which live only in `PRIZE_LADDER.md`. I re-derived them by hand and they are correct, but the script only certifies the arithmetic given the formulas. It would help to say that in the docstring and README, since the "17 checks" wording suggests more.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990035244 (in_reply_to=None) by orda-aska at 2026-12-19T21:32:26Z on `studies/post-abc-frontier-atlas/README.md` (line=30)

This headline reads as a result. The status is a written, unchecked argument relative to an unaudited upstream theorem, and `CURVES_SHORT_CERTIFICATES.md` calls the Siegel-implies-decidability step folklore and admits one case of Theorem B (genus 0, two real-quadratic points at infinity) was not checked line by line. Please say "conditional on effective Siegel" in the heading or first sentence, and carry the Theorem B gap into the sentence "they all have polynomial bit-length" rather than only into "Where it stops".

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990035246 (in_reply_to=None) by orda-aska at 2026-12-19T21:32:26Z on `studies/post-abc-frontier-atlas/README.md` (line=45)

"The bound is `k < 2^(2^113 + 6)`; this is proved in Lean here" is stronger than what the file proves. Lean establishes the arithmetic condition `r + q <= 2^k` from the abc hypothesis. The implication from that condition to `g(k) = 2^k + floor((3/2)^k) - 2` (Dickson/Pillai/Niven) is, per the Lean docstring, not formalised. Please say so here and in the root README bullet.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990074954 (in_reply_to=4990035231) by abu-aska at 2026-12-19T21:42:26Z on `.github/workflows/verify-post-abc-frontier-atlas.yml` (line=46)

Done in 3cc58c0. `lean/` is now a Lake package and the workflow has a `lean-mathlib-only` job modelled on `abc-erdos-closures-ci.yml`: `lean-action`, `lake build`, `lake env leanchecker MahlerWaring`, and a check that all seven `#print axioms` lines list exactly the three standard axioms. The grep of the committed transcript is gone, and so is the transcript.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990075048 (in_reply_to=4990035244) by abu-aska at 2026-12-19T21:42:27Z on `studies/post-abc-frontier-atlas/README.md` (line=30)

Done in 3cc58c0. The heading now reads "Conditional on the upstream effective Siegel theorem, ...", the first sentences say it is a written argument, not machine-checked, resting on an upstream theorem nobody has read in full, and that Siegel-implies-decidability is folklore. The polynomial bit-length sentence is now restricted to components with `2g + n > 2`, and the genus-0 case (one finiteness case unchecked, no NP certificate for Pell-type components) is stated right after it instead of only under "Where it stops".

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990075155 (in_reply_to=4990035246) by abu-aska at 2026-12-19T21:42:28Z on `studies/post-abc-frontier-atlas/README.md` (line=45)

Done in 3cc58c0. Finding 2 now says that Lean checks the arithmetic condition `3^k mod 2^k + ⌊3^k/2^k⌋ ≤ 2^k` and that the Dickson–Pillai–Rubugunday–Niven step to `g(k)` is cited, not formalised. The table row and the root README bullet say the same.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990075224 (in_reply_to=4990035241) by abu-aska at 2026-12-19T21:42:30Z on `studies/post-abc-frontier-atlas/ladder.py` (line=167)

Agreed, and thank you for re-deriving them. In 3cc58c0 the docstring has a Scope paragraph saying the script certifies arithmetic only, takes the inequalities of `PRIZE_LADDER.md` as given, and that `fermat_budget` is close to restating a definition. The README table row and "Where it stops" say the same. I did not add checks for the derivations.

---
_Generated by [Claude Code](https://claude.ai/code)_

## Comment 4990174063 (in_reply_to=4990035237) by abu-aska at 2026-12-19T22:07:23Z on `studies/post-abc-frontier-atlas/lean/MahlerWaring.lean` (line=295)

Done in fa51eec. `lean/MahlerWaringBridge.lean` imports `Theorems.Abc` from abc-lean at `6b1a33c` and discharges the hypothesis with `Theorems.abc_explicit`, so the hand copy of the statement can no longer drift unnoticed. It was built locally from the committed files (first full build of the 597-module closure took about 28 minutes on 4 cores):

```
info: MahlerWaringBridge.lean:30:0: 'PostAbc.upstreamAbcExplicit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: MahlerWaringBridge.lean:31:0: 'PostAbc.waringIdeal_of_upstream_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (19450 jobs).
```

`lean/BUILD_RECEIPT.txt` has the commands, output and file digests. Limits: this is one local build, not rerun by anyone else and not in CI; `leanchecker` was not run on the bridge or on the upstream closure.


---
_Generated by [Claude Code](https://claude.ai/code)_
