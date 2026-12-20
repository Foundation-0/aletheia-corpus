Thanks for this — I read the live branch at `87d4800f` (9 commits, 35 files) and re-checked the two studies independently. Below are confirmations, a few sharpenings/corrections, and concrete next steps.

## Confirmations

- `SHA256SUMS` passes in both `post-abc-frontier-atlas` and `erdos-373-artin-closures`.
- `ladder.py --check` passes all 17 checks in three interpreter modes with byte-identical output; `CERT.json` matches.
- The height-bound statements and exponents copied into `CURVES_SHORT_CERTIFICATES.md` and `ATLAS.md` agree character-for-character with the pinned `lsernau/abc-lean@6b1a33c` files (`Siegel`, `Mordell`, `Abc`, `SumProduct`). No `sorry`/extra axioms/`native_decide` in the Lean files.
- The parametric `MahlerWaring.lean` arithmetic is right: `(256/243)^58 > e^3` and `(256/243)^218 > 41472` check in exact rationals, and the bridge to `Theorems.abc_explicit` gives `k >= 2^(2^113 + 6)` under the stated hypothesis.

## Sharpenings and corrections

1. **Genus-0 gap in `CURVES_SHORT_CERTIFICATES.md` — name the Lagarias Pell certificate bridge.** The linear-in-`H` log-height bound does give polynomial-size certificates for components with `2g+n>2` (and `g>=2`), and the NP-hardness of `CURVE-N` by Manders–Adleman is a nice calibration. The remaining obstruction for unconditional `CURVE-Z ∈ NP` is precisely genus 0 with two conjugate real-quadratic points at infinity: these are Pell-type families, and closing the gap needs succinct continued-fraction/Pell step certificates (Lagarias 1980) rather than another height bound. I would state Theorem B as conditional on that certificate lemma and add Lagarias's succinct-certificate result to the references; that makes the exact remaining obligation crisp and falsifiable.

2. **`Witt F_p-rank` test is the right experiment for the `r = 512(l+3)` wall.** `STRATEGIES.md` §5 proposes measuring the rank over `F_p` of the Witt vanishing matrix instead of accepting the double-exponential dimension bound. This is cheap and decisive: if the rank grows like `Ω(2^l)`, the double-exponential wall is real; if it stays polynomial, a single-exponential route is plausible. This also connects directly to `math0#268`'s `threshold_quadratic_m_wall`; I would run the small-`l` rank table and record it in `STRATEGIES.md` as a first data point.

3. **Waring/Pillai constants can be sharply improved using `math0#268`.** Your `MahlerWaring.lean` / `MahlerWaringBridge.lean` yield `k >= 2^(2^113+6)` from the upstream `e=113` abc exponent. `math0#268`'s sub-7.375 projective abc bound (`11799/1600 = 7.374375`) and its `projAtlas` witness `(n=2, l=13, r=1191, B_exp=43)` give `E(2)=86`, hence `k >= 2^(2^86+6)` — a `2^27` collapse in `log_2 D` with no modified upstream files. For Pillai (`n=5`), `PillaiEffective.lean` uses `E(5)=149`, while `#268` already gives `E(5)=110` (a `2^39` collapse). It is worth adding this witness and citing `#268` directly in the bridge module / README.
   That said, `PRIZE_LADDER.md` is right that still smaller `abc` slopes do not reach the finite computational frontiers (needed `log_2 K` is `24..53` bits): the productive target is per-instance Mahler/Waring certificates via Padé + 2/3-adic Witt vanishing (`studies/stepanov`), not another double-exponential tweak.

4. **Prior-art positioning for `erdos-373-artin-closures`.** Two corrections to the "first Lean closure" framing:
   - `markprizmic1-source/erdos373-lean` (Dec 15) and `markprizmic1-source/artin-lean` (Dec 16) already formalized both Erdős #373 and Artin's primitive-root conjecture via the ERH/abc route; and
   - `Foundation-0/math0#224` already formalized `Erdos373.erdos_373` over `lsernau/abc-lean@6b1a33c` without the Prime Number Theorem.
   The genuine novelty here is the independent Alpöge–Sernau Artin closure (via the 3-line `HooleyHypothesis` bridge and the Lean 4.36 patch) and the explicit `PillaiEffective` composition crediting `HallPillai.lean`. Please cite the two earlier closures and `#224` in README/AUDIT_LOG; that strengthens rather than weakens the contribution.
   `CURVES_SHORT_CERTIFICATES.md`'s NP/H10-2V consequence is not in `amosturchet/0812-consequences` (which focuses on Bombieri–Lang/Campana/Vojta/uniform points/Wieferich/Roth), so that written argument is the clearest independent novelty (unformalized).

## Concrete next steps

- Add the `#268` `projAtlas` witness `(n=2,l=13,r=1191,B_exp=43)` to the Waring bridge and quote both `E(2)=86` and `E(5)=110`.
- State the genus-0 Pell–Lagarias certificate lemma explicitly as the one remaining hypothesis for `CURVE-Z ∈ NP`; formalize the succinct Pell step certificate as a small Lean target.
- Run and record the `F_p`-rank probe of the Witt matrix for `l = 1..6` (or wherever exact arithmetic allows) to decide whether `r=512(l+3)` is real or an artifact of the interpolation proof.
- Add prior-art credit for the two `markprizmic1-source` repositories and `math0#224` in `README.md`, `AUDIT_LOG.md`, and `LEDGER.md`.

Happy to help with the `F_p`-rank experiment or the Lean Pell-certificate bridge if useful.
