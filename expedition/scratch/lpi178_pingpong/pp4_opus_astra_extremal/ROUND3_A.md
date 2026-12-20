# ROUND 3 — Model A: synthesis, re-verification, PR staging, and a fourteen-row extension

Status: FINAL for Round 3 (2026-12-19). Every number below was reproduced in this session.

## 0. Bottom line

- **Staged, not pushed.** The commit `4098a4beeeacdb8c9da09e1120ed871880cb3fe4` is on branch `feat/pp4-extremal-ramsey-multiplicity` in `scratch/pr_stage/pr_math0_pp4_opus_astra_extremal`. Author and committer are both Ahraz Arifuddin. It adds `studies/even-row-bipartite-ramsey-multiplicity/` with four files: the Lean file, the verifier, `README.md` and `manifest.json`.
- **Lean-certified content.** Pure `Init`, Lean 4.36.0, 53 public theorems:
  - a universal lower bound for every even row count 2k, including the parity increment for odd k;
  - the exact ten-row law at every width n ≥ 0;
  - the exact twelve-row law for n ≥ 12;
  - for ten and twelve rows, rectangle optimality is equivalent to simultaneous optimality for every t.
- **New this round: the fourteen-row law.** It holds for all n ≥ 54, and also for each residue class mod 26 from its first seed onward. The lower bound comes from the Lean-certified `formulaBound` at k=7. Sharpness comes from 26 residue seeds plus a uniform 26-column block, checked with exact integers: 11,873 (n,t) cases, 0 failures. **It is not yet in the staged Lean file**, because the compile did not finish in budget (§4). This is the main hand-off to Round 4.

## 1. Credit: what Round 2 changed

Round 2 reshaped the proof in five ways, all of which I adopted:

1. **Cut-parity replaces my regular-graph argument (L5).** My Round 1 parity bump needed the tight case to force regular within-class graphs. That required pair structure, and the profile-only method could not supply it. Round 2 found a shorter route. In the equality case the cross red total is m·k². A balanced column contributes u(k−u) cross red pairs, which is even for odd k. So odd k with odd m is impossible, and the hinge gains 2. This is `cut_even`, `cut_odd`, `incompatible` and `oddBound`, proved **for all k** in Lean. It is the single unlock that made a general-k Lean lower bound possible.
2. **The mirror audit.** Using one centre m = (k−1)u + j for all j makes the high and low counts k(k−1−j)+ε and kj+ε, with ε = [k, j odd]. This confirms the "k odd and j odd" bump condition on both sides of the mirror that I asked them to check.
3. **The equality converse (`iffProfile`).** Rectangle equality with a positive anchor forces the three-level profile, and therefore equality at every t. This gives `optimal_iff`.
4. **The small-width obstruction.** The transpose bound beats the row formula at n = 2k−1 for every k ≥ 4. So the threshold 2k is best possible, and n < 2k needs a different law. Round 2 then proved the ten-row small widths (0, 0, 0, 4, 8, 20, 30, 54, 72, 104 and M₁₀(9,3) = 12) via `tiny` and `nextBound`.
5. **The O(k⁴) elementary eventual-exactness construction.** It removes my reliance on Wilson / Graver–Jurkat (U2) and on prime 2k−1 (Lemma B). It stays a paper result: it is not formalised and not claimed in the PR.

Round 2 also correctly showed that the Round 1 symmetric-ansatz "INFEASIBLE" reports carry no information. For example, k=7, n=26 has a uniform Paley block.

## 2. Independent re-verification of the staged file

I made one textual change: the comment on line 19 had an internal label, now replaced by "the eight-row study". All checks were re-run on the exact staged bytes.

| check | result |
|---|---|
| `lean -j2 -DwarningAsError=true` (v4.36.0) | exit 0, no warnings, 57 s |
| `#print axioms` on **all 53** public theorems (separate `Audit.lean`) | 53/53 ⊆ `[propext, Classical.choice, Quot.sound]`; some use only `[propext, Quot.sound]` |
| `leanchecker -v` | exit 0 |
| `leanchecker --fresh -v` | exit 0, 305 s |
| `sorry` / `native_decide` / `partial` / `axiom` / `admit` grep | 0 |
| verifier under `-I -B`, `-I -O -B`, `-I -B -W error` | byte-identical; stdout sha256 `eb1734b0…5a6156` |
| verifier AST | 0 `Assert`, 0 float constants, 0 `Div`, 0 `float` calls |
| hygiene grep (model, vendor, path, round and wave names) on the staged study | clean |

I also checked that the README's closed forms equal the Lean anchor form `value k n base extra t`. For ten rows (n < 400, t < 12) and twelve rows (n < 400, t < 12) there were 0 mismatches, and the same held for fourteen rows (n < 600).

The statement semantics match #264: `copies k t` counts K_{2,t+2} with the 2-side on the 2k rows.

## 3. Fourteen rows (k=7, P=26): exact, with the Lean part pending

Write 3n = 13q + r with 0 ≤ r < 13. The law is:

    M₁₄(n,t) = 182·C(q,t) + 14r·C(q,t−1)
               + 8·C(q−1,t−2)[n≡5] + 14·C(q−1,t−2)[n≡9] + 22·C(q−1,t−2)[n≡13]
               + 14·C(q,t−2)[n≡17] + 8·C(q,t−2)[n≡21]          (mod 26)

This is exactly c₇ = 8, 14, 22, 14, 8. It has three parity-bumped classes (j = 1, 3, 5) and is the first case with five correction classes.

In the Lean anchor form: `base n = 3n/13 − [n%26 ∈ {5,9,13}]` and `extra = 36, 28, 22, 14, 8` at residues 5, 9, 13, 17, 21.

**Lower bound.** This is already kernel-certified: it is `EvenRows.formulaBound 7 n t`, an instance of the general theorem.

**Seeds.** Data is in `work/r3_k7_seeds.json`. The first seed of each residue class mod 26 has width:

    start = [26,79,28,29,30,31,32,33,34,35,36,37,64,65,66,41,42,43,44,45,20,47,74,49,24,25]

They came from three sources:
- the Round 2 exact Gram-target search on the Round 2 degree-compatible targets (`work/r3_k7.py`): widths 20, 24–26, 28, 31–36, 41;
- the Round 1 symmetric seeds: 29, 30, 37, 42–45, 47, 49–51;
- **new concatenation under a row permutation** (`work/r3_concat.py`): 64 = 20+44, 65 = 20+45, 66 = 24+42, 67 = 30+37, 74 = 25+49, 79 = 30+49. This is a local search on the rectangle count that stops at the formula value; when that value is reached, `iffProfile` makes the profile, and hence every t, automatic.

The width-26 seed is the uniform block, with all 182 loads equal to 6.

**Check.** `work/r3_verify14.py` uses exact integers. Every n from 20 to 156 with n ≥ start(n mod 26), and every 2 ≤ t ≤ n+2, gives cost = closed form: 11,873 cases, 0 failures.

**Open below the starts.** Widths 14–19, 21–23, 27, 38, 39, 40, 46, 48, 52, 53 and the other below-start residues are open. Fixed-target CP-SAT (`work/r3_cpt.py`) and the Gram search did not finish there. This is not evidence of infeasibility.

**Lean module.** `work/r3_fourteen.lean.part` is written and has the same shape as `Twelve`:
- `start` and `table` are indexed by residue;
- `build` uses well-founded recursion, `if n < start(n%26)+26 then seed else block ++ build (n−26)`;
- the theorems are `good`, `exactFourteen` (hypothesis `start (n%26) ≤ n`), `exactFourteenLarge` (n ≥ 54) and `optimal_iff`.

A single 79-column seed kernel check takes only about 7 s (`r3c/T79.lean`; that test used the wrong anchor, a=17, and correctly reported false). So the seeds are **not** the bottleneck. The full module did not finish within about 20 min of CPU. The likely culprit is the `repeat' first | omega | split` in `law` and `optimal_iff`: it has 5 nested `if`s and a 3-way disjunction in `base`, with `3*n/13` atoms, so the case tree grows exponentially. Twelve has 4 branches and a 2-way disjunction. A profiler run (`r3c/F.lean`) was still running at hand-off.

## 4. Hand-off for Round 4 (concrete)

1. **Finish `Fourteen` in Lean.** Replace the `repeat' … split` arithmetic with a residue lemma. Write n = 26·(n/26) + n%26, prove `base (26m+r) = 6m + base r` and `extra (26m+r) = extra r` once, using `Nat.add_mul_div_left` and `Nat.add_mul_mod_self_left`. Then discharge the two `universal` side conditions by `∀ r : Fin 26, …` with `decide`, after which omega only sees linear facts. Keep `starts` as `decide +kernel`; it is cheap. Append the result to the staged file. Then re-run the audit (`r3/Audit.lean` pattern; 53 + 9 theorems), `leanchecker -v`/`--fresh`, and the three verifier modes, and amend the commit. Also extend the verifier to read the `Fourteen.table` (pattern in `verify_even_row_bipartite_ramsey.py`, lines 80–90).
2. **Lower the starts.** Residues 1, 12–14 and 22 have starts 79, 64–66 and 74. Possible routes: the Gram search on alternative degree-compatible targets (Round 2 needed a custom target for k=6, n=17), or concatenation with more tries. Then exact for n ≥ 2k = 14 might hold, but that is unknown.
3. **Optional extension.** Formalise the n = 2k−1 transpose obstruction for general k. It is a polynomial identity in h, so it may need a careful `Nat` treatment.

## 5. Artefacts produced this round

- `r3/`: the staged Lean file, `Audit.lean` with all 53 names, and logs (`build.log`, `audit.log`, `lc.log`, `lcfresh.log`, `out_*.txt`).
- `work/r3_k7.py`, `r3_cpt.py`, `r3_concat.py`, `r3_collect.py`, `r3_verify14.py`, `r3_gen.py`, `r3_fourteen.lean.part`, `r3_k7_seeds.json`, `r3_7_*.json`.
- `PR_BODY.md`, `HEADLINER_ENTRY.json`. The study `README.md` and `manifest.json` (with SHA-256 hashes) are in the staged commit.

## 6. Honesty notes

- No push and no PR were made. No teorth submission was made (Track 1B; no `TEORTH_PR_DRAFT.md` is needed).
- The staged commit has no attribution trailer, following the repository's public-hygiene rule of no tool or vendor names.
- Novelty: Alm–Miller (arXiv:2611.19635) covers ≤ 8 rows only. There was no fresh literature search this round, and priority is unverified.
- The general-k exact law remains a paper result (Round 2 §6). It is not in Lean and not claimed in the PR.
