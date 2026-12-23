# RECEIPT: LPI-302B audit of Erdős #642 and #616 (2026-12-22)

**#642: KERNEL-REPRODUCED, CLOSED_UPSTREAM** (`dumbjack/erdos-642-lean` @ `308a758bd4`)
- Build: Lean 4.36.0, matching cached Mathlib `fc4f59e577`, `lake build` RC=0 in 97 s. `#print axioms`: propext, Classical.choice, Quot.sound. `leanchecker` replay did not finish in the time budget, so not claimed.
- Statement: exact negation of "f(n)=O(n)" for the problem's f(n). No sorry, axiom, native_decide, unsafe, implemented_by or partial.
- Growth proved in Lean: **only f(n)≠O(n), no rate.** Not n log n or n log log n. Wang (arXiv:2612.28629, abstract only read) claims f(n)=Θ(𝒜(n)/log 𝒜(n))·n, 𝒜 inverse Ackermann.
- `shubhamphal/erdos-642` @ `c5de51e822` (Dec 5, earlier): same two definitions, states the stronger f(n)/n→∞, no forbidden tokens in `Erdos642.lean`. **Static only**: needs Lean 4.35.0-rc2, no matching cache.
- Our status: no Erdős #642 study or issue found in `Foundation-0/math0`. The "#642" in its spectral oracle is a LuminaBench item, apparently a different numbering. Retire this target, leaving 13 of 14.

**#616: PARTIAL IN LEAN, WRITTEN PROOF HAS NO GAP I COULD FIND** (`Javilop/erdos-616-local-transversals` @ `07da9a8fb6`)
- Lean: build, axioms and `leanchecker Core` (not `--fresh`) RC=0. `nearCore` is conditional on K; `denseCore` proves 3r≥16t given dense traces.
- (a) K-existence: I checked Sections 2–8 by hand, including every constant. No gap, circularity or constant bug found. This is one reader's check, not a kernel proof or peer review.
- (b) 10⁻⁵ vs 10⁻⁸: a real improvement, no missing error term found. Comparison error falls from 80500z to 1902z (about 42×) and the endgame is about 14× cheaper. Usable scales are 94,054 vs 54,740,003 (about 582×); rounding supplies the rest. I checked Davis's final constants, not his whole proof.
- (c) **r\* = 1,500,001**: ours gives 300,001, Javilop 300,000. Strictly better for every r ≥ 3,500,001. For 10⁻⁸ these are 1,500,000,001 and 3,500,000,001.
- Impact: #188 is still at least as good for all r ≤ 1,500,000, but loses asymptotically. #616 stays open: only 16/500001 of the gap [3/16, 1/5] is closed.

**Verifier:** 3 modes identical, stdout SHA-256 `b407238a7ec2ce9d0181a3ce20b51fa703f7a84479af4cbc0fa153ef9f318b08`; 10/10 tampers rejected; 0 bare asserts.
- `verify_lpi302b_collisions.py`: `82be779d591bd9fcd34effd174198559fd2f52fa33cf9b6a984ffa0adf1d00c6`
- `SOP27_WHY_PEEL_LPI302B.md`: `f11e39795e990530a3ab2984c6c9393fcd23d33d7a524c0819f96f7ff8adc5d2`
**Cleanup:** `tmp_642/`, `tmp_616/` and `tmp_642b/` removed. `audit_616/`, `audit_642/`, `audit_abc/` were there before and left alone.
