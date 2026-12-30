# READY-3 Extended F4 Hermitian Grassl Sweep — Final Report

**Task:** Finish & certify the READY-3 extended F4 Hermitian sweep (3,490 Grassl cells,
n <= 256, k <= 20) with zero-float exact Farkas verification, adversarial audit, and
honest mathematical licensing.
**Workdir:** `.../codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve`
**Pinned table:** `pinned_gf4_grassl.csv`, SHA-256
`1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba`
**Status:** SWEEP COMPLETE — ALL HITS EXACTLY CERTIFIED — AUDIT PASS — LICENSES HONESTLY TAGGED

---

## 1. Sweep completion

`f4_sweep_full.py` (15 workers) finished the full 3,490-cell grid in 551 s:

| metric | value |
|---|---|
| cells screened | 3,490 (n <= 256, 1 <= k <= 20, lo < hi) |
| cells improved (new upper bound < Grassl d_UB) | 112 |
| exclusions recorded in improved cells | 127 |
| strict Hermitian wins (ordinary Delsarte LP feasible, cut closes) | 6 |
| Delsarte-already-closes (ordinary LP infeasible on its own) | 121 |
| cell errors | 0 |
| modes used | 115 x `1D-hermitian(case-split)`, 12 x `2D-hermitian(extension-licensed)` |
| m=3 / m=4 modes fired | 0 (no m=3 license cells in grid; 0 m=4 license cells in the entire table) |

Outputs: `f4_sieve_full_results.jsonl` (all 3,490 cells), `f4_hermitian_full_hits.json`
(112 improved cells, now augmented with certification — see §6).

## 2. Certified strict wins (exact table)

Every exclusion carries an exact integer Farkas certificate (dual positivity, all dual
rows >= 0, strictly negative objective) re-verified independently (§3). "Margin" is the
exact rational `-objective/scale`.

| n | k | Grassl [lo,hi] | d excluded | new d_UB | mode | license tag | exact margin | dependency (pinned table cell) |
|---|---|---|---|---|---|---|---|---|
| 98 | 16 | [50,61] | 61 | **60** | 2D ext-licensed | **EXTENSION_LICENSED** | 5973581925122048/218980673 | (99,16): d_U=61 <= 61 |
| 116 | 7 | [80,83] | 83 | **82** | 2D ext-licensed | **EXTENSION_LICENSED** | 54840/337 | (117,7): d_U=83 <= 83 |
| 143 | 13 | [86,97] | 97 | **96** | 2D ext-licensed | **EXTENSION_LICENSED** | 153787741631569920/621483100037 | (144,13): d_U=97 <= 97 |
| 191 | 10 | [128,136] | 136 | **135** | 1D case-split | **UNCONDITIONAL** | 338631296/146603 | none |
| 195 | 10 | [130,139] | 139 | **138** | 2D ext-licensed* | **UNCONDITIONAL** | 1185352729536/49198531 | (196,10): d_U=139 <= 139 |
| 196 | 7 | [139,143] | 143 | **142** | 2D ext-licensed | **EXTENSION_LICENSED** | 25760/71 | (197,7): d_U=143 <= 143 |

\* (195,10,139): the sweep's cross-check found the **unconditional m=1 case split alone
also excludes d=139** (`unconditional_m1=true`), so this win does not need the m=2 cut.

Of all 127 exclusions: **123 UNCONDITIONAL** (121 because the ordinary Delsarte LP is
already exactly infeasible; 2 via the unconditional m=1 case split) and **4
EXTENSION_LICENSED** (the strict wins at (98,16,61), (116,7,83), (143,13,97),
(196,7,143), each conditional on exactly one pinned-table cell at n+1, listed above).

## 3. Zero-float exact certification (3x R4 parity)

Standalone verifier `f4_full_hits_verify.py` (shares no code with the sweep/LP modules;
zero floats, zero bare asserts — explicit `require()` so `-O` cannot weaken checks):

- own Krawtchouk entries computed **two independent ways** (direct binomial definition
  and 3-term column recurrence) and required to agree on every entry used;
- re-verified **all 127 exclusions / 363 certificates**: dual multiplier positivity,
  every dual row inequality over the reconstructed `xs`, strictly negative objective,
  recorded margin == `-obj/scale` exactly;
- re-checked every m=2 license cell against the pinned CSV (d odd, k >= 2,
  d_U(n+1,k) <= d) and the recorded dependency cells;
- re-verified every ordinary-LP **witness** exactly (nonneg, sum = M-1, all MacWilliams
  inequalities) — proving the 6 strict wins are strictly due to the Hermitian cut;
- re-checked cell/chain arithmetic (lo, hi vs table; consecutive descent from hi;
  new_hi; improved flag; new_hi >= lo).

**3x R4 parity** — three runs under `python3 -I -B`, `python3 -I -O -B`,
`python3 -I -B -W error` produced **byte-identical** output:

```
sha256  9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7
        f4_full_verify_out_IB.json = f4_full_verify_out_IOB.json = f4_full_verify_out_IBWerror.json
```

Result: **PASS** — 127 exclusions, 363 certificates, license tags 123 UNCONDITIONAL /
4 EXTENSION_LICENSED.

## 4. Mathematical license determination (adversarial audit)

### 4.1 Why the v1 targeted audit failed

`f4_lemma_targeted_audit.py` v1 sampled 60,000 **random** systematic codes and found no
non-extendable odd-d code. The check was not broken — the search space was wrong:
non-extendability at odd d requires the min-weight messages to block **every**
hyperplane of PG(k-1,4) (a blocking set) without containing a full projective line
(a full line forces a 2-dim subcode whose 15 nonzero words all have weight d, and
15d = 12n' forces 4 | d). Random codes almost never have that many min-weight words.
Re-verified exhaustively in v2 (part A):

- all 337,575 systematic codes with n <= 6, k <= 3: **0** non-extendable odd-d;
- all 1,118,481 systematic [n,2] codes with n <= 7: **0** (k=2 odd-d non-extendable is
  impossible: 2,430 constant-weight k=2 codes all had 4 | d, confirming the proof);
- `is_extendable` cross-validated against an independent full-enumeration extension
  search on 1,473 random codes: full agreement.

### 4.2 Genuine non-extendable odd-d codes (the v2 fix)

Constructed at pinned-table **license cells** (d_U(n+1,k) = 3 <= d = 3, so any [n,k,3]
code is non-extendable — its extension would be a forbidden [n+1,k,>=4]_4): the F4
Hamming code **[21,18,3]** and its shortenings **[20,17,3], [19,16,3], [18,15,3],
[17,14,3]**. For each, verified exactly (part B of `f4_lemma_targeted_out.json`):

| code | d (exact) | A_3 | Hermitian rank | orthonormal wt-3 pair | m=1 cut | m=2 cut | m=3 cut |
|---|---|---|---|---|---|---|---|
| [21,18,3] | 3 | 630 | 15 | yes | holds | holds | holds |
| [20,17,3] | 3 | 540 | 15 | yes | holds | holds | holds |
| [19,16,3] | 3 | 459 | 15 | yes | holds | holds | holds |
| [18,15,3] | 3 | 384 | 14 | yes | holds | holds | holds |
| [17,14,3] | 3 | 312 | 12 | yes | holds | holds | holds |

(Min dist via column-dependency argument; weight distributions via exact MacWilliams
from the simplex / punctured-simplex dual, with the MacWilliams implementation
cross-validated by brute force on 60 random codes; A_3 cross-checked against direct
enumeration of dependent column triples.) **Zero false exclusions** on all genuine
codes tested. Note the ranks (12–15) confirm the part-F proof's conclusion rank >= 3.

### 4.3 License status of each cut — honest answer

**(a) m=1 Hermitian weight-parity cut WITH the case split: UNCONDITIONAL.**
If C has an odd-weight word v, cosets of <v> split (1,3) with forced zero-coset
orientation (1 even, 3 odd), giving N_even <= 3M/4-3, N_odd <= 3M/4. If C is all-even,
then q(c) = wt(c) mod 2 is a nondegenerate quadratic form on F4^n ~= F2^{2n} (orthogonal
sum of n anisotropic norm planes of F4/F2), so an all-even code is a totally singular
subspace and **2k <= Witt index <= n**. Verified on 79,431 universe codes
(`f4_math_audit`) plus 3,002 fresh codes in v2 part D (2,622 odd-word codes all within
bounds; 380 all-even codes all with 2k <= n). The raw m=1 bounds alone are NOT
unconditional (hexacode violates them) — the case split is essential and is what the
sweep implements.

**(b) m=2 cut: strictly EXTENSION-LICENSED — and proved sound under the license.**
The raw m=2 bounds are **not** unconditional — genuine counterexamples without license
(part C): hexacode [6,3,4] (N_even=63 > B0(2,64)=39, rank 0), [5,2,4] (15 > 9),
rank-1 [4,2,1] (N_odd=12 > B1(2,16)=6), rank-1 [7,2,3] (N_odd=12 > 6, d=3 odd).
None of these cells is licensed. A census found 24,556 rank-1 odd-d codes (d = 1..9) in
the searched universes — all outside license cells.

**Proof of soundness under the license** (part F, every step computationally verified):
let d be odd and suppose the pinned table certifies that no [n+1,k,>=d+1]_4 code exists.

1. min dist >= d+1 would zero-column-extend to [n+1,k,>=d+1] — forbidden; so every code
   with min dist >= d has min dist **exactly** d.
2. **Extension lemma:** if C (min dist >= d) has a codim-1 subcode C0 with min dist
   >= d+1, then for any v ∉ C0, C' = {(c0 + a·v | a) : c0 ∈ C0, a ∈ F4} is an
   [n+1,k,>=d+1] code — forbidden. *Verified:* on the rank-1 [7,2,3] code the
   construction yields an exact [8,2,4] code (and the table indeed allows d_U(8,2) >= 4,
   i.e. the license fails there — consistent).
3. rank 0 => form identically 0 => all words even => min dist even ≠ d. Excluded.
4. rank 1 => <x,y> = λφ(x)conj(φ(y)) and p(x)=<x,x> ∈ {0,1} with odd words existing
   forces λ=1, so p(x) = [φ(x)≠0]; then C0 = ker φ is all-even, codim 1, min dist
   >= d+1 => excluded by (2). *Verified:* 60 rank-1 odd-d codes all had N_odd = 3M/4
   exactly and even words forming a subcode of size M/4.
5. rank 2 => radical R (dim k-2) is all-even. If an even word w ∉ R exists, R+<w> is
   all-even codim-1 with min dist >= d+1 => excluded by (2). Otherwise all words outside
   R are odd, so N_odd = M - 4^(k-2) = 15M/16, contradicting the coset-split m=2 bounds
   (valid at rank >= 2) N_odd <= 5M/8-4. *Verified:* 60 random rank-2 odd-d codes —
   all 60 were case A (even word outside radical exists, subcode all-even with
   min dist >= d+1); m=2 bounds held on all.
6. Hence **rank >= 3** => a nondegenerate 2-dim Hermitian U ⊆ C exists => the audited
   coset-split bounds B0(2) = 5M/8-1, B1(2) = 5M/8-4 hold. **QED.**

So the 4 EXTENSION_LICENSED wins are sound **conditional on exactly one pinned-table
cell each** (Grassl-certified upper bound at n+1); they are correctly NOT claimed as
unconditional Grassl improvements.

### 4.4 Higher-order m=3 / m=4 cuts on near-miss cells

32 tests (`f4_higher_order_cuts_out.json`): the 6 strict-win cells at levels below their
new_hi, plus the 20 best near-miss open cells (smallest hi-lo gap) at d = hi, each with
m=3 and m=4 cut bounds. **All LPs feasible — 0 additional exclusions.** No m=3 license
cells exist in the grid under the sweep's j=0..m-2 rule (0 in the whole table for m=4).
Note: the part-F proof actually gives rank >= 3 under the j=0 license alone, which would
license m=3 cuts more broadly; m=4 (rank >= 4) remains unproven. Nothing was claimed
from these experiments.

## 5. Residual risks (stated honestly)

- The 4 EXTENSION_LICENSED wins depend on pinned Grassl table cells at n+1 (certified
  upper bounds). The soundness proof (§4.3) is human-derived with every step
  computationally verified, but is **not yet machine-formalized** (no Lean kernel check
  yet) — this is the item for the Pure-Init Lean pass.
- m=4 cut soundness (rank >= 4) is unproven; it never fired in this grid.
- The ordinary-LP witnesses prove LP feasibility, not code existence; the strict wins
  lower the *upper bound* only, they do not construct codes.

## 6. Outputs and SHA-256 manifest

| file | SHA-256 |
|---|---|
| `f4_hermitian_full_hits.json` (certified + license-tagged, 127 exclusions) | `4f447b73baa64d2a8a7b39e6266ca29c1abfd3fdf1a0bfaa9ab01604bd013828` |
| `f4_hermitian_full_hits_raw.json` (sweep output, byte copy) | `4acf6f985de67da436a929507199d38fa0d5ece903eb058a765af65fc0192c1d` |
| `f4_sieve_full_results.jsonl` (all 3,490 cells) | `a184565dda1333d360e0b5dbbdf54ec9830a890512b1249705f38999b8905a8a` |
| `f4_full_verify_out_IB.json` | `9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7` |
| `f4_full_verify_out_IOB.json` | `9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7` (identical) |
| `f4_full_verify_out_IBWerror.json` | `9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7` (identical) |
| `f4_lemma_targeted_out.json` (audit v2, PASS) | `2ec3130d52ce3cef982a148393688e37208fbcab7c8a5b6fae8ad24ee337171d` |
| `f4_higher_order_cuts_out.json` | `c4ec452c0c68d8b6ed945af184d702af1b8d816b1b6d42cf6a09e9adf28e1a74` |
| `rank1_search_out.json` | `8a75a54a67b5192a05bdc6a214296662c112cf335ae2672d5df26cc573ae7a28` |
| `f4_full_hits_verify.py` | `9d3ee22415c223a72e775a6627073d61766c9c7dc8fdd361ef442e9209ed5081` |
| `f4_lemma_targeted_audit.py` (v2) | `33f2f24deba586cae364eb9db02933184dfed27e4e1313157f2031361172cadd` |
| `f4_sweep_full.py` | `e1bf9a47696d748ce4857033ca3b6a18879fe1d7db24dd5bc4c06d5a994cf0e8` |
| `pinned_gf4_grassl.csv` | `1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba` |
| `f4_certify_manifest.json` | `c6813e38f48fb9fca2479e37edae73fac8aa39aed699915e91c3123bf02434b3` |

**Bottom line:** 3,490/3,490 cells screened, 0 errors; 112 cells improved; 6 strict
Hermitian wins, all exactly certified under 3x R4 parity with identical hashes; 2 wins
UNCONDITIONAL (m=1 case split), 4 wins EXTENSION_LICENSED with exact single-cell table
dependencies and a complete (computationally verified) soundness proof for the m=2
license; the v1 audit failure is explained and fixed with genuine non-extendable odd-d
Hamming-family codes; zero false exclusions observed anywhere; higher-order m=3/m=4
cuts yield no additional exclusions on the tested near-miss cells.
