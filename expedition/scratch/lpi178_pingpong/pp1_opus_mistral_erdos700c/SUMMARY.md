# Ping-Pong 1 (Opus 5.5 ↔ Mistral 5 Flash) — Erdős #700(c) — Final Summary

- **Status: PARTIAL.** 700(c) itself remains open (no exponent beyond A=1); the combo delivered verified structural lemmas + one new exact data point.
- **Suggested PR title:** "Savings in the least binomial gcd (Erdős 700): unitary kicker, saving bounds, and the least six-prime hit 275730"
- **Branch:** `feat/pp1-erdos-700c-binomial-gcd` · **Commit:** `d684b7a4200ef49c45f0936ca7879f531bd62371` (author Ahraz Arifuddin; not pushed, no PR opened)
- **Study:** `studies/erdos-700c-binomial-gcd-savings/` (6 files, 470 insertions)
- **Lean theorems (8, all kernel-checked, Lean 4.36.0 + narrow Mathlib imports):** `div_gcd_dvd_choose`, `div_gcd_dvd_gcd_choose`, `saving_dvd_gcd`, `pow_dvd_of_not_dvd_choose`, `choose_pow_mul_modEq`, `gcd_choose_unitary`, `exists_index_unitary`, `saving_of_absent_pair`
- **Headline formal result:** `gcd(p^a m, C(p^a m, p^a)) = m` for `p ∤ m` (via Lucas), giving `f(n) ≤ n/Q(n)` exactly when `n` is not a prime power; saving at `k` divides `gcd(n,k)`; absent prime powers divide `k`.
- **Headline data result:** least product of six distinct primes with `f(n)=n/P(n)` is **275730 = 2·3·5·7·13·101**, `f = 2730` (all 147 products ≤ 275730 tested; independently reproduced).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound` on all 8 theorems; no `sorry`/`native_decide`/`partial`/custom axioms.
- **leanchecker receipt:** `-v` rc=0 and `--fresh` rc=0 (~9 min on the narrowed import closure), both re-run by Round 4 on the exact staged content; end-to-end `verify.sh` rc=0 ("all checks passed").
- **Python verifier:** 11 checks, 0 failures, 0 floats, 0 asserts (AST-audited), byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`.
- **SHA-256 (verifier stdout = expected_output.txt):** `2f45f42ad3d83702f6ceb2120f20f53fc529e9b277e4e1ba29f7d96855a77dcc`
- **SHA-256 (pre-audit stdout, reproduced exactly):** `651ceb4072f1c8b27a09267d14f4b51eb46418468b6e8357c0d468f790966a69`
- **Round-4 independent audit:** 17/17 checks PASS with a fully separate code path (direct `comb`/`gcd` + incremental recurrence; no shared Legendre/Kummer code).
- **Round-4 fixes amended in:** (a) `verify.sh` now builds in a temp dir outside git (was writing `.olean` into the repo); (b) added `prime_power_caveat` check closing the unverified `f(p^a)=p` README claim; (c) narrowed `import Mathlib` → 5 targeted imports, which made the previously-never-finishing `leanchecker --fresh` (R3's run died at timeout, rc=124) actually complete rc=0 — turning PR_BODY's overclaim into a verified receipt.
- **What the combo uniquely unlocked:** R2 caught R1's false `f(n) ≤ n/Q(n)` bound (prime-power counterexamples) → R3 formalised the corrected `m ≥ 2` statement; R2's absent-prime lemma → R3's prime-power generalisation + divisibility-form saving bound (both kernel-proved); R3 correctly rejected R2's `Q(n)` lower-bound misreading; R4 caught the unsupported `--fresh` claim and fixed its root cause, plus 17/17 independent reproduction of every staged claim.
- **Honesty:** no 700(c) exponent progress claimed; the `P ≤ 97` six-prime search and next-hit `10227282` are labeled uncertified; five-prime minimum attributed to the earlier wave (`#259`).
