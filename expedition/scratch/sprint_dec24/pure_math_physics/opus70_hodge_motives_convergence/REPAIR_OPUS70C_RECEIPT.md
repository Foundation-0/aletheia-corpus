# Repair receipt: the last 4 P1 and 4 P2 items

All 8 items of `AUDIT_OPUS70B_DELTA_VERDICT.md` are addressed. No new blinded audit has been run on this version. M = `MANUSCRIPT.md`, R = `OPUS70_HODGE_MOTIVES_REPORT.md`, V = `verify_hodge_motives_bridge.py`, T = `mutate_hodge_motives_bridge.py`. `#n` is the n-th mutant in the output of T.

| Item | Edit | Check / mutant |
|---|---|---|
| P1-1 range in the report | R:12 now starts "Let a > 1 and 2 ≤ d < a²", with unit vectors in ℝᵈ on distinct lines and i ≠ j. The narrower range of the three-point programme stays in R:13 | Text |
| P1-2 Hessian homogeneity | V:616 tests ℓ(E) = 0, 1, −1, 2. V:620 tests ℓ = x₁, q = I₂, E = (2,0) against diag(12,4) | T:87, **#61** (ℓ(E) → ℓ(E)²): killed |
| P1-3 exponential linearity | V:1377 adds six scaled and mixed vectors to the series and group-law tests. V:1380 tests act(1,(2,0,0)) = (2,4,2) | T:184, **#149** (z²v₀ → z²v₀²): killed |
| P1-4 Seidel cubic Q | V:1176, new check V:1190: Q = −(S−c)M₁ in every entry, 12 matrices × 3 values of c | T:133, **#102** (S−c−2 → S−c+2): killed, by this check only |
| P2-1 real d in Lemma 2 | M:228–234: normalised Gegenbauer polynomial with λ = (h−2)/2, V with density ∝ (1−v²)^((h−4)/2), DLMF 18.10.4, Beta(½,(h−2)/2) moments, sphere meaning for integer h. Reference M:344 | Text, and the separate test below |
| P2-2 summary of Theorem 4 | R:7 "closed positive cone". R:8 "for each positive integer m, after clearing denominators", and the class is "integral" | Text |
| P2-3 degree wording | M:314 "exact optimum with all degrees imposed" | Text |
| P2-4 clean-room gate | `run_r4.py`:78 scans the report too, under either file name | Separate test below |

**One extra fix, not in the audit.** The leak test for P2-4 showed that the second host-path pattern in `run_r4.py`:25 could never match: it had a capital letter, but the text is lowered before the search. It is now in lower case.

The totals in M:33 and R:55 were updated to the new counts.

## Separate tests (temporary, not part of the bundle)

- Gate: 16 synthetic leaks (2 host paths, 3 tracking numbers, 11 tool names) were put into M and into R, with the report named `OPUS70_HODGE_MOTIVES_REPORT.md` and `STUDY_REPORT.md`. All 64 cases were caught, in the right file. The clean files give no finding under either name.
- Snapshot with the report named `STUDY_REPORT.md`: `--write` and `--check` pass, 6 of 6 hashes OK, `R4_RECEIPT.json` identical.
- Lemma 2: for h = 5/2, 4, 9/2, 31/3, 87/4 the moment formula equals the three-term recurrence in degrees 0–12. At 5 pairs (d,a) with non-integer d, B₁ = B₂ = 0 and B_k ≥ 0 for 3 ≤ k ≤ 24. These are samples; the proof is in M.
- Eight more variants of the three edits (cubes, absolute values, squares of the other coordinates, shifts of c by other multiples of 4) all fail the intended check.

## Verification

CPU only, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

```
$ python3 -I -B run_r4.py --write --jobs 4
R4 PASS: 140 checks, 200 mutants killed, 3 modes, 24 usage tests      (exit 0)
$ python3 -I -B run_r4.py --check --jobs 4
R4 PASS: 140 checks, 200 mutants killed, 3 modes, 24 usage tests      (exit 0)
```

- Verifier: 140/140 checks (was 139), 15371 items (was 14901), 18 groups. Output identical in `-I -B`, `-I -O -B`, `-I -B -W error`: `e4ad0cb25eaf05622213c6d41ccc94d15c96a57c62a501e7ac83040da8dd3794`
- Mutants: 200/200 killed (was 197), 0 survivors, 0 misattributed, 0 exception-only, 0 invalid. 192 change a formula or input, 8 a claimed value. Output identical in the three modes: `8de328f1f5ce17b8e7eb092a81e513e2f2066e937e070a118eb95f05ae5d9ce1`
- `find . -name "__pycache__" -o -name "*.pyc"`: empty (0)
- `sha256sum -c SHA256SUMS.txt`: exit 0, 6 of 6 OK

```
35b40c20c81a7c3d0a8bd42d694b13394db3ee0be52cfb9ceccb20fb5abf323e  MANUSCRIPT.md
87324f4996c61457c4b8bad8161058f60baf0138142514ad85cc57426ac5785b  OPUS70_HODGE_MOTIVES_REPORT.md
453ff59ee808a6c15f195d9a6bcf45afe9c6a5966cca274fc9bbc2df36013bbb  R4_RECEIPT.json
81a83acca82569005d6f92d0619bad01642683011a05b7bc767c4e478147a414  mutate_hodge_motives_bridge.py
285b1f23db07899be78b89be4b46a3d31a775cab4cc9d1f7a3ce0ee548db7ccf  run_r4.py
ba5723053a18aa1ad886e8df150460a2b7ecf25179aa9e5ca5965349a0371b4b  verify_hodge_motives_bridge.py
```
