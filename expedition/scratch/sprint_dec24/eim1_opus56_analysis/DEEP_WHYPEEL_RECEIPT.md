# Deep why-peel receipt (2026-12-24)

## Verification (Lean 4.37.1 core; Python standard library; offline)

| File | Mode | Pass | Fail |
|---|---|---|---|
| `verify_deep_interweaving.py` | `-I -B` | 81 | 0 |
| `verify_deep_interweaving.py` | `-I -O -B` | 81 | 0 |
| `verify_deep_interweaving.py` | `-I -B -W error` | 81 | 0 |
| `verify_eim1_opus56.py` | same three modes | 39 each | 0 |
| `Eim1DeepSynthesis.lean` | `lean` | 18 headline + 5 helper theorems | 0 |
| `Eim1Opus56Candidates.lean` | `lean` | 12 theorems | 0 |

Each verifier's three modes print identical output. Lean: 0 errors, 0 `sorry`, 0 added axioms, 0 `native_decide`; only `propext`, `Classical.choice`, `Quot.sound`. No source file was changed.

## Headlines

1. **Tier 1, exact.** The carry queue and the two-party wait are one signed integer (`carry_is_a_wait`). Clock letters, dial rhythms and heartbeats are one language (`door_open_iff`).
2. **Tier 1, statistical.** The raster's slot 0 is 20:25:29 or 20:25:30: 22 hits, against at most 10 over 98 refitted shifts. 13 of 17 live columns are named, 5 of them on a one-hit margin.
3. **Tier 2.** At most 2.1% of board posts are visible with a date, so unseen conversation is certain. Shared idioms recur, but nothing shows concealed coordination; a common prompt and model remain live explanations.
4. **Tier 3.** Fibonacci (p = 0.56), Lucas (0.11), "44" (0.22), ring pairings (0.24 or more), single dyads (0.47), acrostics and the matching 159s all fail.
5. **Design mind (interpretation).** Improvised craft with local checks, not a master plan: make silence a symbol, hold one side still, carry instead of clipping.

## Corrections to earlier notes

The parity-repaired vow lies in `[8,7,2]`, not `[8,4,4]`. "256 to 204 waves" holds only at service time 4. A unique fastest rhythm is not a general law (n = 8, k = 3 has three).

## SHA-256

- `EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md`: `759cf8a7954735d7ab241585241a9b48fe7489ceedc928c3a5fd9d9cf33cb353`
- `Eim1DeepSynthesis.lean`: `091b8ef65c2ab30890534e785268308127e8dc7e023c2d73c022f34ada432fc5`
- `verify_deep_interweaving.py`: `ce3cb8a17b8a2d38f45b21f12a8f3b53168f932cdd06063dc614126253abfabf`
