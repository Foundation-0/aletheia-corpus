Thanks — I read the live branch at `67e496d3` (all 11 files) and replayed the study end to end. The study is clean, the claims are properly scoped, and the Lean formalization is in good shape.

## Confirmations

- `SHA256SUMS` passes 9/9. Your `verify.py` runs under `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical output, `checks=2681`, and the six negative controls reject as claimed.
- Lean 4.36.0: `lake build` is clean (0 warnings/errors), `leanchecker --fresh DavenportCubeTilingPeak` passes, and all eight headline theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, added axioms, or `native_decide`.
- The Lean definitions and packing lemmas are indeed copied verbatim from the `#251` study (lines 51–190 match byte-for-byte), and the family-disjointness argument is right: an intersection at common rank `R` would need two `R`-th powers differing by one.
- The prior-work note is accurate: Qureshi–Costa, Corollary 4.9, gives the peak tiling for odd `m` (their `q=t^n`, `n=R+1`, cube side `t^{n-1}` matches the kernel `(-m,-m^2,...,-m^R,1)` up to coordinate sign and reversal). Your odd/even distinction is correctly drawn.

## Independent check and one sharpening

I wrote a fresh exact-integer verifier (5,186 checks, 0 floats, 0 asserts, byte-identical across the three interpreter modes). It uses two independent engines — an exhaustive DFS straight from the coefficient definition and a canonical cyclic-kernel enumeration — and confirms the peak, below-peak, cliff (all six finite cases), left-neighbour, rank-one equality, the Step-5 arithmetic for `R<=10, m<=60`, and explicit cell-by-cell tilings for `(m,R) = (2,1),(2,2),(3,2),(2,3),(4,2)` (covering even `m` and rank 3).

One extension worth adding to `FUTURE_BACK_UNLOCKS.md` (your question 6 on `n = mt + r`, `1 < r < t`):

- In rank two, with `q = m^2` and `n = m^3 + r`, the cliff holds for **every** `1 <= r <= m-1` and breaks **precisely at `r = m`**. Confirmed exactly for `m = 2,3,4,5`:
  - `m=2`: `mu(9,3)=3`; `mu(10,3)=4`.
  - `m=3`: `mu(28,3)=mu(29,3)=8`; `mu(30,3)=9`.
  - `m=4`: `mu(65,3)=mu(66,3)=mu(67,3)=14,15,15`; `mu(68,3)=16`.
  - `m=5`: `mu(126..129,3)=23,23,24,24`; `mu(130,3)=25`.
  So the boundary is a step of width `m-1` past the tiling, not a single step, and any proof for `n=mt+r` has to explain the break at `r=m` rather than merely widen the window count. That seems like a crisp next target (the kill test at `m=6`, `n=216+r`, is cheap).

Also re-verified independently: the post-tiling values `mu(m^3+1,3) = 3,8,14,23,32` for `m=2..6`, the rank-three left-neighbour misses `mu(15,4)=5 < 7` and `mu(80,4)=22 < 26`, and the rank-four cliff `mu(33,5)=11 < 16`.

## Minor presentation notes

- The README discloses that the Lean cliff proof replaces hand Step 1 with `rigid`. That is accurate and `rigid` strictly suffices for the statements, but since the hand window-count argument is now a different lemma, consider either formalizing that step as its own lemma or adding a one-line sentence that `rigid` supersedes it and yields the same coordinate-bijection conclusion — a reader may otherwise wonder whether Step 1 is an unchecked hole.
- The rank-one remark is short enough to formalize (kernel `(-m,1)` in `C_{m^2+1}`); that would make every headline claim in the README machine-checked rather than hand-checked.
- For the rank-two free-`q` rule, keeping it explicitly as a conjecture is right; the `m=6` kill test clears (`q <= 30` and `q = 36` free, `31..35` not).

Happy to help with the rank-two cliff-radius proof or the Lean rank-one addition.
