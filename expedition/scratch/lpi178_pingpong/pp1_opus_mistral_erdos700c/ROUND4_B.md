# Ping-Pong 1 · Round 4 (Model B, Mistral) — Independent Final Audit

Date: 2026-12-19/20. Role: Model B — independent re-verification from scratch, gap fixing, polish, combo scorecard.
Staged PR: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c`, branch `feat/pp1-erdos-700c-binomial-gcd`.
Final commit after audit amendments: **`d684b7a4200ef49c45f0936ca7879f531bd62371`** (author + committer Ahraz Arifuddin `<ahraz.arifuddin@gmail.com>`). **Not pushed. No PR opened.**
Audit workspace (outside git): `.../pp1_opus_mistral_erdos700c/r4_audit/`.

## 0. Verdict

**PASS with amendments.** Every mathematical and computational claim in Rounds 1–3 and in the staged PR was independently reproduced from scratch with separate code. Three real defects were found and fixed cleanly (details in §4); one prose overclaim in `PR_BODY.md` was traced to its root cause and made true rather than deleted (§4c). Erdős 700(c) itself remains open, exactly as the PR honestly states.

## 1. Environment finding (affected all Lean checks)

`lean`/`leanchecker` on PATH are elan shims whose default toolchain is **4.37.1**, while the study pins `leanprover/lean4:v4.36.0`. Running `leanchecker` from a directory without the `lean-toolchain` pin fails with `incompatible header` on 4.36.0 oleans. All audit compilations therefore used the pinned 4.36.0 toolchain binary (or a directory containing the pin). My first `leanchecker -v` failure was this environment issue, not a defect in the PR; the olean I produced was byte-identical (177232 B) to Round 3's accepted `work/olean/BinomialGcd.olean`.

## 2. Lean re-verification (all from scratch, temp dirs outside git)

| check | result |
|---|---|
| `lean -DwarningAsError=true` (4.36.0, Mathlib v4.36.0 build) | rc 0, zero warnings |
| `#print axioms` on all 8 public theorems | only `propext`, `Classical.choice`, `Quot.sound` — matches Round 3's table exactly |
| `leanchecker -v BinomialGcd` | rc 0 (`replaying BinomialGcd`) |
| `leanchecker --fresh BinomialGcd` | **rc 0** — see §4c; took ~9 min on the narrowed import closure |
| hygiene greps | no `sorry`, `native_decide`, `partial`, `axiom`, `set_option`, `unsafe`, `implemented_by`, `extern`, `opaque`; exactly 8 theorems |
| artifacts | zero `.olean`/`.ilean`/`__pycache__` anywhere in the staging repo |

All builds ran in `mktemp` directories outside the repository; the staging repo never contained a build artifact at any point.

## 3. Independent mathematical re-verification (separate code path)

I wrote `r4_audit/r4_independent.py` sharing **no code** with the staged verifier: exact `math.comb`/`math.gcd` on big integers plus an incremental binomial recurrence `C(n,k+1)=C(n,k)(n-k)//(k+1)`, and `itertools.combinations` for the six-prime enumeration. No Legendre digit sums, no Kummer code. **17/17 checks PASS** (21 s):

- kicker identity `gcd(n, C(n,q)) = n/q` on all **3013** unitary prime powers of non-prime-powers `n ≤ 1500` — 0 failures; negative control first exception `(n,q)=(30,6)`, **76** exceptions below 200.
- Every Lean theorem statement brute-forced, including edge cases the proofs must handle: `div_gcd_dvd_choose` on 46655 `(n,k)` incl. `n=0` and `k>n`; `saving_dvd_gcd` on 46650 pairs incl. `k>n` (the `0 < n` hypothesis is necessary and present); `pow_dvd_of_not_dvd_choose` on 39118 triples; `choose_pow_mul_modEq` on 2271 `(p,a,m)` incl. `a=0`, `m=0`; `gcd_choose_unitary` on 1605 triples; `saving_of_absent_pair` on 57656 quadruples. **0 failures everywhere.**
- `saving_dvd_gcd` + absent-prime-power lemma on all **80199** pairs `n ≤ 400` — 0 failures.
- `f(4r)=4` for all **76** primes `5 ≤ r < 400`, by direct gcd scan — 0 failures.
- Six-prime products `≤ 275730`: independent enumeration gives exactly **147** products; independent early-exit scan gives hits `= [275730]`; full incremental-recurrence scan of 275730 gives `f = 2730`, `n/f = 101`, first maximising `k = 101`. Control: `30030` at `k=14` saves `14 > 13` (`gcd = 2145`).
- Spot check of the prior-wave five-prime minimum: `f(21630) = 210`, `n/f = 103` (it is a hit; minimality rests on `#259`, out of scope here).
- Prime powers: all **28** prime powers `p^a ≤ 1500`, `a ≥ 2` satisfy `f = p` and `n/f = p^(a-1) ≥ √n`.

The staged verifier itself was re-run in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical stdout, and an AST audit confirms **0 float literals, 0 `Assert` nodes, 0 true-division operators**.

## 4. Defects found and fixed (amended into the commit)

**(a) `verify.sh` built inside the git repo.** The original script ran `lean -o BinomialGcd.olean` in the study directory; `.gitignore` does not cover `*.olean`, and `set -eu` would leave the artifact behind on any mid-script failure. Fixed: all builds now happen in a `mktemp -d` directory (with the `lean-toolchain` pin copied along) removed by an `EXIT` trap. Tested end-to-end (§5).

**(b) Unverified README claim `f(p^a) = p`.** The prime-power caveat is central to the PR's correctness story, but the staged verifier never checked it. Fixed: added check `prime_power_caveat` (28 prime powers `n ≤ 1500`, `a ≥ 2`, `n/f = p^(a-1) ≥ √n`) to `verify_binomial_gcd.py`, regenerated `expected_output.txt`, updated the README bullet list. New verifier stdout SHA-256: **`2f45f42ad3d83702f6ceb2120f20f53fc529e9b277e4e1ba29f7d96855a77dcc`**, byte-identical across the 3 modes (old hash `651ceb40…966a69` reproduced exactly before the change). My independent audit had already confirmed the claim separately (28/28).

**(c) `PR_BODY.md` overclaimed `leanchecker --fresh`.** Round 3's hand-off left `--fresh` running under `timeout 1500`; that process has now been killed by its own timeout (`work/r3_fresh.log` reads `fresh rc=124`), so the claim "both exit 0" was **unsupported** at hand-off. Root cause: `BinomialGcd.lean` did `import Mathlib` (the whole library), making `--fresh` replay everything — hours, 6+ GB RSS, never finishing. Every other study in this repo uses narrow targeted imports. Fixed the root cause: narrowed the imports to `Mathlib.Data.Nat.Choose.Lucas`, `Mathlib.Data.Nat.GCD.Basic`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`. The file compiles with **identical axioms** (all 8 `#print axioms` lines unchanged), `leanchecker -v` rc 0, and **`leanchecker --fresh` now completes rc 0 in ~9 minutes** on the exact staged file content (byte-identical, `diff`-confirmed). The PR_BODY claim is therefore now true and verified, not merely edited. README updated to document the narrow imports.

## 5. End-to-end receipt

The shipped `verify.sh` (temp-dir build, `-DwarningAsError=true`, `leanchecker -v`, `leanchecker --fresh`, 3 Python modes vs `expected_output.txt`) was run end-to-end from the study directory: see `r4_audit/r4_verify_sh.log` — **rc 0, "all checks passed"** (log line appended by the wrapper). No artifact was left in the repo (`git status` clean throughout).

## 6. Leak scan

Grepped all 6 staged files and `PR_BODY.md` for `/home/`, `/Users/`, `/tmp/`, `lpi\d+`, `pp1`, model/CLI/vendor names (opus, mistral, claude, anthropic, vibe, gpt, openai), `co-authored`, author name/email, `foundation-0`, `math0`, `ping-pong`, `round\d`, `scratch`, `pr_stage`: **zero matches** (the only hit is the standard utility name `mktemp` in `verify.sh`). Commit message carries no `Co-Authored-By` trailer, per this repo's convention. `HEADLINER_ENTRY.json` and `PINGPONG_STATUS.json` live outside the PR repo and were updated for accuracy (new commit SHA, 11 checks, new stdout hash, `leanchecker_fresh: rc=0`).

## 7. Honesty audit of claims (Law 4)

- The PR claims no progress on the 700(c) exponent — correct; nothing in Rounds 1–4 closes the simultaneous-absence step.
- The README labels the "no six-prime hit with `P ≤ 97`" search and the next hit `10227282` as **not certified here** — accurate labeling; I did not re-certify those (full scans infeasible) and confirm the labeling is honest.
- The five-prime minimum `21630` is attributed to the earlier wave — correct attribution; I spot-verified it is a hit.
- Round 2's correction of Round 1 (`f(n) ≤ n/Q(n)` fails for prime powers) is properly reflected: `exists_index_unitary` requires cofactor `m ≥ 2`, and the README states the caveat precisely. Round 3's rebuttal of Round 2's "`Q(n) ≥ (1-o(1)) log n` is false" is mathematically right (it is a lower bound; large `Q` satisfies it).
- Counts cross-checked independently: 3013, 80199 (= Σ_{n=2..400} n), 76, 76, 147, 28 — all exact.

## 8. What the ping-pong combo uniquely unlocked (scorecard input)

1. **R1→R2 catch:** R2 falsified R1's "known bound" `f(n) ≤ n/Q(n)` for prime powers with explicit counterexamples (4, 8, 9, 25, 27, 16807) — R3 formalised the corrected statement with the `m ≥ 2` hypothesis.
2. **R2→R3 unlock:** R2's absent-prime lemma (`p ∤ C(n,k) ⇒ p | k`) generalised by R3 to prime powers (`pow_dvd_of_not_dvd_choose`) and strengthened R1's "saving ≤ gcd" to the divisibility form `saving_dvd_gcd` — both kernel-proved.
3. **R2→R3 adjudication:** R3 correctly rejected R2's misreading of `Q(n) ≥ (1-o(1)) log n` (a lower bound) while accepting the genuine L3 prime-power hole.
4. **R3→R4 catch:** R4 found the `--fresh` claim unsupported (timeout kill, rc=124) and the `import Mathlib` root cause; narrowed imports made `--fresh` actually pass (rc 0, ~9 min), turning an overclaim into a verified receipt.
5. **R4 additions:** temp-dir build hygiene in `verify.sh`; the `prime_power_caveat` check closing the `f(p^a)=p` verification gap; 17/17 independent reproduction of every staged claim.

## 9. Artifacts

| path | content |
|---|---|
| `r4_audit/r4_independent.py`, `r4_independent.out` | independent verifier, 17/17 PASS |
| `r4_audit/r4_lean.log`, `r4_leanchecker_v.log` | compile + axioms + `leanchecker -v` receipts (pre-narrowing) |
| `r4_audit/narrow/` | narrowed-import build: `r4_narrow_lean.log`, `r4_narrow_fresh.log` (`fresh rc=0`) |
| `r4_audit/verify_run/` | post-amendment re-verification of staged files (lean rc 0, 8 axiom lines, `-v` rc 0, 3 Python modes OK) |
| `r4_audit/r4_verify_sh.log` | end-to-end `verify.sh` receipt |
| `r4_audit/r4_py_*.out` | 3-mode Python outputs, SHA-256 `651ceb40…` (pre-fix) |
