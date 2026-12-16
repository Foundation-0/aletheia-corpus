# Pilot 2 · Open mathematics cascade

The [proofs and scope](SOP27_WHY_PEEL_API_OPEN_MATH_PILOT2.md) and [independent certificate](PILOT2_SURVIVORS_CERT.json) are the mathematical deliverables. The [receipt](../api_open_math_pilot2_receipt.txt) summarizes the run. N1 is relative to the stated local baselines. No priority search or formal proof assistant verification is implied.

## What crossed each gate

| Target | PASS_EXACT | PARTIAL | FAIL | Sent to Opus |
|---|---:|---:|---:|---|
| P1 | 0 | 1 | 11 | P1-10 |
| P2 | 0 | 6 | 6 | P2-01 |
| P3 | 0 | 8 | 4 | P3-01 |
| P4 | 8 | 0 | 4 | P4-01 |
| P5 | 7 | 2 | 3 | P5-01, P5-02, P5-03 |
| P6 | 11 | 0 | 1 | P6-01, P6-04, P6-07 |
| Total | 26 | 17 | 29 | 10 |

The initial 72 requests used 48 Sonnet and 24 Haiku slots. Seven targeted Sonnet completions replaced six absent outputs and one empty array. The final 72 slots include repeated objects. The final verdict file preserves superseded records. A failure is a failed certificate, an invalid encoding or a missed target. It need not refute a mathematical conjecture.

The Stage 3 file contains ten **untrusted** proof drafts. Only the following conclusions are used, with verification or arguments in the treatise.

- P1-10 concerns two kite minima. The local symmetric searches in `pentagon_search.py` and `coulomb_search.py` subsequently produced different five-site examples. Their rounded charges are rechecked in `check_pentagons.py` and independently by direct intervals in the standalone verifier.
- P2-01 excludes 551 middle slots. The harmonic rounding test excludes 552 as well. The local 75/65 construction was supplied to Opus as a proof direction. The retained proof uses exact polynomial signs in place of the draft's numerical approximations.
- P3-01 attains the path bound. The generalization to a fixed point with a second preimage uses the draft's hole-routing argument. The local finite enumeration covers every singular map through seven states for transpositions. No arbitrary-map all-size upper bound is claimed.
- P4-01 gives the one-step certificate. Iterated puncturing and the projection proof give a uniform asymptotic conclusion. The text uses a direct recursive sharpness example.
- P5-01, 02 and 03 give table rows. The full first-step formula is proved directly. The two additional primes were found locally with `search_lifts.py` and checked by explicit integer sums.
- P6-01, 04 and 07 give sample geometry and spectra. The local power-mean argument removes the off-center minimum ambiguity left by the drafts. Fixed pyramid charges have an implicit phase test. The disphenoid threshold is explicit.

## Reproduction

Run from this directory. These are offline. The standalone verifier needs SymPy and the saved evidence files. It imports no other pilot code.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
ulimit -v 480000
bash verify_parity.sh
"$HOME/.local/bin/aletheia" audit-check "$PWD" --safety-scan --scripts "$PWD/verify_pilot2_survivors.py"
```

The API controller uses the sibling Pilot 1 key loader and pricing table. Its commands use `"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B open_math_cascade_p2.py COMMAND --max-usd 10.00`. The completed run needs no new network operations. Use `status` for the ledger view. The command order was preflight, stage1, stage2, fill, stage2, stage3. Each billing stage checks the full reservation before the post. Polling uses GET on the recorded ID. The lock excludes concurrent controllers. A completed stage reads its recorded result digest. A lost post response leaves a durable intent that blocks resubmission. With a recovered provider ID the reconcile command takes `--stage` and `--batch-id` and checks the terminal result identifiers before attachment. Do not erase the manifests, journal or state to resume.

The ledger is an atomic sequence of events. The state file is rebuilt from it if a crash interrupted projection. The exact cost is based on returned token counts using Pilot 1's prices. `finalize.py` independently recomputes this using integer tariffs, checks prompt content and selection, and scans for key fragments in memory. The `--receipt` option additionally checks matching parity logs and two audit results.
