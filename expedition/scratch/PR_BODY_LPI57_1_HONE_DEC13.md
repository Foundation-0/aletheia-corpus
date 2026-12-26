## Summary

This adds one self-contained study, `studies/episodic-origin-epoch-carry-certs/`, which proves and benchmarks exact-operator cures for three structural failure modes of spherical episodic memory and recurrent associative state. The starting points are the open walls named Hole-5, the key-EMA drift, and Hole-6/7 in `knihalani/nanodisco` (MIT), cited as prior art for the diagnosis.

## What is proved and measured

**Origin singularity.** The naive normalisation `r / (RMS(r) + 1/1000)` has gain exactly `1000` at the origin and `1000000/1001` at `1/1000000`, so vanishing-contrast noise is amplified roughly a thousandfold onto the sphere. The Morozov-regularised operator with exact rational `tau = 3/50` has squared gain at most `2500/9` and a uniform Lipschitz bound of `50/3` everywhere; the Cayley step gain at the vanishing band is exactly `8/13`. On `328` delayed-needle episodes at vanishing contrast, saturation flips fall from `328` to `0` and retention rises from `0/328` to `328/328`, with `240/240` retained for both operators on dense high-contrast episodes, so there is no regression.

**Epoch-stamped binding.** Slots carry their write epoch and a read is sealed against it. In a `64`-slot buffer read at epoch `63`, all `63` stale reads are rejected and the one fresh slot is accepted, where a naive drifted reader accepts every stale slot. Binding uses isometric Walsh-Hadamard keys: all `56` rows at sizes `8`, `16`, and `32` are exact, all `644` pairs are orthogonal with zero cross-talk, `28` test vectors satisfy `||Hx||^2 = n||x||^2`, and bipolar unbinding is exact. A small integer non-isometric matrix breaks the ratio by exactly `23/8`, so the check is falsifiable.

**Continuous carry.** Resetting carry every `20` steps erases delayed credit exactly to `0` at horizons `32`, `64`, and `128`. Continuous Schur-Cohn-certified carry with `lambda = 1/2` preserves exact credit `1/2^32`, `1/2^64`, and `1/2^128` at those horizons, with the carry bounded by `2` at all `129` checked steps under constant unit input.

**Forged certificates.** Seventy-two forgeries (stale epoch as fresh, non-isometric binding, unstable carry, origin blowup as uniformly bounded, off-by-one horizon) are all killed with zero false accepts.

## Verification

- `python/verify_episodic_certs.py` — pure `Fraction`/`int` oracle, integer generator, no inexact numbers; byte-identical certificates under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- `src/episodic_certs.c` — independent C11 verifier recomputing every check from inputs with explicit widening casts and exact 256-bit dyadic carry arithmetic (plus `--bench` running exact Morozov, Cayley, doorbell, and carry predicates per iteration); compiles clean under `-std=c11 -pedantic -Wall -Wextra -Werror` at `-O3` and under `-O1 -fsanitize=address,undefined`; emits a byte-identical `certificate.json`.
- `lean/EpisodicOriginEpochCarryCert.lean` — Pure-Init Lean `4.36.0`, no Mathlib, `40` theorems in the certificate namespace (gain bounds, the `500x` origin witness, Hadamard isometry at sizes `2`/`4`/`8`, doorbell soundness and completeness, geometric-sum identity, integer and cleared-denominator rational carry stability including `lambda = 1/2`, and exact rational credit versus chunk truncation at horizons `32`/`64`/`128`); all `40/40` printed axiom lists are empty and `leanchecker --fresh` passes.

Run `studies/episodic-origin-epoch-carry-certs/check.sh` to rebuild and re-verify everything end to end. Details and exact numbers are in `STUDY.md` and `certificate.json` in the study directory.
