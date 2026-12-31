# A(27,6,11) release hardening receipt

Paths below are relative to `a27_6_11_exact_record/`.

- P0.1 · `verify_a27_6_11.py:778`, `verify_a27_6_11.py:835`, `run_r4.py:198`, `probe_release.py:77`. Canonical byte comparison. Check and default modes refused the `{}` certificate with its bytes and mtime preserved. Check mode also refused a missing certificate.
- P1.1 · `verify_a27_6_11.py:318`, `verify_a27_6_11.py:348`, `verify_a27_6_11.py:556`, `independent_checks.py:202`, `MANUSCRIPT.md:182`. Each checker verified all 144 target kernel squares. Small eigenfunction checks use nonzero values, and the variance argument uses a general proof with finite probes.
- P1.2 · `independent_checks.py:92`, `independent_checks.py:116`, `independent_checks.py:260`, `independent_checks.py:480`, `MANUSCRIPT.md:188`. Separate eigenvalues, moment inversion, LP witnesses and Farey scan. The dual support is specified.
- P1.3 · `mutate_a27_6_11.py:31`, `mutate_a27_6_11.py:129`, `mutate_a27_6_11.py:176`. Mathematical mutations preserve every acceptance predicate.
- P1.4 · `mutate_a27_6_11.py:148`, `mutate_a27_6_11.py:201`. Dedicated semantic exit, empty stderr and one terminal diagnostic. All 8 classifier probes were rejected.
- P1.5 · `run_r4.py:77`, `run_r4.py:177`, `run_r4.py:234`, `probe_release.py:46`. Exact inventory, canonical receipt and receipt hash in the manifest. Six altered receipts were refused.
- P1.6 · `run_r4.py:93`, `run_r4.py:104`, `probe_release.py:81`. Release-wide text gate, 10 pattern refusals and two end-to-end write-mode refusals.
- P1.7 · `MANUSCRIPT.md:13`, `MANUSCRIPT.md:213`, `README.md:7`. Ordinary LP 66079, published 66078, single-set baseline here 65756, combined bound 65719.
- P1.8 · `verify_a27_6_11.py:51`, `verify_a27_6_11.py:280`, `verify_a27_6_11.py:763`, `probe_release.py:86`. Bound tuple, Johnson distance and theorem text. All five altered certificate parameters were refused.
- P2.1 · `MANUSCRIPT.md:36`. Empty code handled before normalization by M.
- P2.2 · `MANUSCRIPT.md:150`. The factor 691288 clears both sides.
- P2.3 · `verify_a27_6_11.py:55`. The incidence is 165 test sets per word.
- P2.4 · `README.md:56`. Argument refusal is scoped to the three computational scripts.

- Write RC=0. `R4 PASS modes=3 scripts=3 probes=12 stdout=e25ff4ed7ff0dbc8 receipt=written`
- All three check modes RC=0. `R4 PASS modes=3 scripts=3 probes=12 stdout=e25ff4ed7ff0dbc8 receipt=current`. Stdout byte-identical, stderr empty, all bundle SHA256 digests and mtimes unchanged.
- Lean 4.37.1 kernel RC=0. Fresh Lean.Replay checked 69,447 declarations. All 15 theorems have zero axiom dependencies.
- Mutations 65/65 killed (56 mathematical, 4 lint, 3 claim text, 2 refusal). Zero survivors, zero unexpected mutant crashes and zero crash-as-kill.
- `SHA256SUMS.txt` 10/10 OK, covering all 11 files except itself. SHA256 `5653a25fe5d5cf0a3d31d640ccabc5986a9b46b05d530c0dd2948f91c5f4c162`.
- apros 0 failures / 0 warnings. PYCACHE=0.
