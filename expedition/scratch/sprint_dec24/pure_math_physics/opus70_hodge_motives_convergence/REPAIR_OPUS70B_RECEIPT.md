# Repair receipt: 12 P1 and 6 P2 items

All 18 items are addressed. The blinded delta re-audit has not been run. M = `MANUSCRIPT.md`, R = `OPUS70_HODGE_MOTIVES_REPORT.md`, V = `verify_hodge_motives_bridge.py`, T = `mutate_hodge_motives_bridge.py`. `#n` is the n-th mutant in the output of T. "Text" means that no finite check applies.

| Item | Edit | Check / mutant |
|---|---|---|
| P1-01 fibre bound, quantifiers | M:99–127 (Steps 1–5; larger-degree sign, cover X̃, 24 on fibre and primitive generator, 24·abs ℓ(π\*f₁) on selected divisors), M:310, M:324 (test on primitive g, full lattice); R:7–10, R:47 | V:683–684 / #72–75 |
| P1-02 unit vectors | M:171, counterexample M:185; R:12 | V:745 / #82 |
| P1-03 programme and certificate | M:177, M:189–242 (kernels, averaging, expansion, diagonal kernel, Lemma 2 for all degrees); R:13 | V:835–889, group `feasible` (10 checks) / #86–97 |
| P1-04 gap count, provenance | M:179–183, Appendix A M:347–end; R:14. 16 dimensions below ⌊R⌋, 11 equal; "at least 16" for the true maximum | V:921–1287, groups `parity`, `table` (25 checks) / #98–134 |
| P1-05 finite transport quantified | M:254, proof M:262 | V:1355 / #139, #140; Sym² #142, #143 |
| P1-06 base value | M:256, self-contained proof M:264; R:39 | V:1356, V:1413 / #147–150 |
| P1-07 similitude in both branches | M:260, proof M:266; R:40 | V:1431 / #151, #157, #158 |
| P1-08 Rost decomposition | M:296, consequences M:298; R:41 | Text (NSZ Thm 1.1); split polynomial in `cayley` |
| P1-09 why-peel | M:73, M:163, M:308–320 (three separations, no independence claim); R:21, R:23 | separations: `glennie`, V:454, `table` / #33, #40–48 |
| P1-10 Hessian survivor | V:591–621 (finite differences on and off l = 0, symmetry) | **#58** (audit edit), #59, #60 |
| P1-11 upper-table survivor | V:1268 (all 27 entries against certificates) | **#126** (audit edit), #127–130. Separate run: all 54 changes of one entry by ±1 fail this check |
| P1-12 exponential survivor | V:1366–1377 (basis, N² ≠ 0, group law) | **#145** (audit edit), #144, #146 |
| P2-01 descent and cover references | M:103–109 (GPR Remark 12.5, ample pullback, LOP 2.1 and 2.2(ii), face normalisation); "smooth projective" R:7, R:11 | `fibres` / #69–71; rest text |
| P2-02 sign and orientation | M:5, M:79–81 (−D²log abs N, N > 0) | V:445–447 / #28–30 |
| P2-03 witness from the text | M:131–138 (slots 23, 31, 12, octonion basis, H₉, G₉, Glennie 1966), M:140 (invertible target), M:142–149, M:163 | V:358, V:371, V:554 / #5–7, #36–39 |
| P2-04 filtration conventions | M:248 (Wʲ = W₋ⱼ), M:252, M:258, M:268–282; R:19 | V:1388 / #152 |
| P2-05 novelty | M:7–20, M:127, M:244, M:286, M:334–345 (Looijenga–Lunts (4.10), p. 29); R:3, R:19 | Text |
| P2-06 dependency table | M:22–31; R:25–33 | Text |

`run_r4.py` now also compares the 27 table values printed by V with both texts and rejects internal tracking numbers.

## Dependency that remains

Theorem 5(c) is conditional on the unit Glennie inequality (`math0#530`, Theorem 4). Its latest review (Dec 31, 01:17) returned PASS with 0 findings. It is not reproved here and not refereed.

## Verification

```
$ CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 4
R4 PASS: 139 checks, 197 mutants killed, 3 modes, 24 usage tests      (exit 0)
```

- Verifier: 139/139 checks, 14901 items, 18 groups. Output identical in `-I -B`, `-I -O -B`, `-I -B -W error`: `7b477baf8b1da80df68253bd4e296049e73e4597364359997f906a59f2dd8a2f`
- Mutants: 197/197 killed, 0 survivors, 0 misattributed, 0 exception-only, 0 invalid. Output identical in the three modes: `c1efbfb1824064499d8076b8271a848b8f0e2942acaa254746a668251120dc37`
- `find . -name "__pycache__" -o -name "*.pyc"`: empty (PYCACHE=0)
- `sha256sum -c SHA256SUMS.txt`: exit 0, 6 of 6 lines OK: `MANUSCRIPT.md: OK`, `OPUS70_HODGE_MOTIVES_REPORT.md: OK`, `R4_RECEIPT.json: OK`, `mutate_hodge_motives_bridge.py: OK`, `run_r4.py: OK`, `verify_hodge_motives_bridge.py: OK`
