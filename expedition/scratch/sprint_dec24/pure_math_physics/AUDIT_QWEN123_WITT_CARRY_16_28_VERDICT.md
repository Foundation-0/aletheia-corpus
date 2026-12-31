VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 3

# Blinded Referee Report — Binary [16,28] / Ternary [12,32] Witt Carry Thresholds

## 0. Scope and method

Read-only adversarial audit of `report_witt_carry_16_28.md` (403 lines) and `verify_witt_carry_16_28.py` (1629 lines), both read in ≤450-line slices (report re-sliced to ≤90 lines because long LaTeX lines truncated the first pass). Every claimed theorem was traced to its proof and to the implementing routine. **No execution was performed**: this session exposes no shell/execution tool and is in plan mode, so the script was audited statically. Census totals were re-checked by hand for internal arithmetic consistency (all match, see §5). The mathematical reductions were verified by independent re-derivation, not by trusting the prose.

Overall: the proof architecture is sound. The central obstruction test is a correct dual formulation of simultaneous mod-`p²` liftability; the symmetry reductions are canonical-augmentation / subgroup-orbit covers that never discard the global minimum; the averaging arguments run in the correct direction (average the *form*, list invariant). I found **no unsound theorem, false reduction, or skipped isomorphism class (P0 = 0)**. One material reproducibility defect (P1) and three minor items (P2).

---

## 1. Binary lower bound `L_2* ≥ 16` and shape exhaustion

### 1.1 The lift obstruction is exactly zero carry — VERIFIED
Report §3 (lines 70–84) claims consistency of system (2) ⟺ simultaneous lift of all pure points into a common free rank-`r` span ⟺ lifted cancellation mod `p²` ⟺ vanishing carry. Re-derivation confirms: basis corrections `d_i ∈ T(P_i)` absorb each target discrepancy modulo `W + T(P)`; spanning of `W` mod `p` then cancels the third-factor residuals by `p`-multiple row changes. Length-independence is genuine (it is a property of the span, not of `L`), which is what licenses the all-length claims.

The code implements the **dual** criterion correctly:
- Binary `lift` (`verify…py:266–324`): `put(k,1)` and `put(v, 2<<…)` build, for each quotient coordinate `j`, a row whose bit 0 is the constant and whose higher bits are the projected tangent-variable columns. Elimination into `eq` followed by `need(1 not in eq)` (line 323) asserts the constant-alone vector is **not** in the row span. By duality this holds iff the constant lies in the span of the variable columns, i.e. iff (2) is consistent. I checked the sign/duality carefully: `(1,0,…,0) ∈ rowspan ⟺ c ∉ span{v_α} ⟺ inconsistent`. The assertion therefore raises exactly on a detected counterexample. Correct.
- The running-XOR carry `k ^= w & L[i]; w ^= L[i]` equals `∑_{i<j} L_i∧L_j`, and `m/2 ≡ binom(m,2) (mod 2)` for even `m` (report §1, line 24) — verified for `m=2k`: `k ≡ k(2k−1)`. Correct.
- Overcomplete tangent generators (`tangents`, line 257, lists `a+n` generators with the product appearing twice) span `T(P)` with one redundancy; redundancy does not affect span-consistency. Harmless.

### 1.2 Exhaustive shape/rank coverage at L=15 — VERIFIED
The reduction (§1, lines 30–44) to a minimal tuple with injective detector flattenings, no full fiber, projectively distinct pair points, no split, no proportional pair, is standard and correctly argued. Bound (1) `a+n−1 ≤ r ≤ L−c`, `c ≤ an−r`, and the connectedness corollary `a+n+c ≤ L+1` are proved (the edge/purity rank argument is terse but valid).

I enumerated **all** ordered shapes at `L≤15` (sum `≤16`, all dims `≥4`, no two 4s) and matched each to a covering row via `r ≤ 15−c`:

| Shape | c | r ≤ | Covering row (threshold) |
|---|---|---|---|
| (4,5,5) | 5 | 10 | (4,5,10) t5 |
| (4,5,6) | 6 | 9 | (4,5,9) t4 |
| (4,5,7) | 7 | 8 | (4,5,8) t4 |
| (4,6,6) | 6 | 9 | (4,6,9) t4 |
| (5,5,5) | 5 | 10 | (5,5,10) t5 |
| (5,5,6) | 6 | 9 | (5,5,9) t4 |

The mission’s example cases `(4,5,6)`, `(4,5,7)`, `(4,5,5)`, `(5,5,5)` and higher/degenerate modes are all covered; degenerate/reducible modes collapse via §1. The report argues this by cap-union minimization (§5.2, lines 152–176) rather than an explicit table — logically complete, but see P2-3. `L≤14` is excluded by the threshold-4 cap union; `L=15` by the three threshold-5 rows plus (4,6,9)/(5,5,9). Hence `L_2* ≥ 16`. Sound.

### 1.3 Two 4-dim modes force zero carry at every length (4×4×k) — VERIFIED, no hidden cap
§5.2 (lines 168–170): minimal example with two 4-modes has `c≥5` (thin and four-cube excluded), `c ≤ 16−r`, and `r≤10` excluded by threshold-4 rows ⇒ `r=11, c=5`. The `(4,4,11)` threshold-5 row (`task`, line 424; `BINARY`, line 1543) tests the length-independent obstruction (2), so it excludes **all** `k`. The report explicitly avoids the invalid hyperplane-restriction inference. The `p[0]==1` partition skip in `main` (line 1583) is justified by the ≥16-distinct-point requirement vs. the ≤15 bound from (3) with no left repeats (§4.2, line 116). Rigorous, zero dimension cap.

### 1.4 Pair ranks ≥ 11 for (4,5) and (5,5); the 440,893 lift tests — VERIFIED
- `(4,5)`: minimize under (4,5,10), `c≥5` ⇒ threshold 5; excludes `r=10` ⇒ rank ≥11.
- `(5,5)`: at `r=10`, even `c=4` gives `L≥16` (just proved) ⇒ extras `≥6≥5`; `c≥5` ⇒ extras `≥5`. Threshold 5 valid at any length ⇒ rank ≥11. The report correctly notes this does **not** assume `c≥5` survives projection.
- Census (report line 150): new-row systems `296,351 + 98,615 + 45,927 = 440,893` ✓; adjusted `49,321+19,215+9,624 = 78,160` ✓; list pairs `489,738,658+583,615,980+1,953,661,618 = 3,027,016,256` ✓.

### 1.5 Orbit / canonical cover exhausts all isomorphism classes — VERIFIED
This is the highest-risk area the mission flags. I checked each pruning is a *necessary-condition* filter that never removes the global minimum:
- `lefts` (96–125) yields subgroup-canonical sorted left lists; the moves (adjacent permutations + swap-transvections `v↦v+v_i(x+e_i)`) are invertible and BFS-marked both ways, so the subgroup-minimum of each orbit survives.
- `forbid`/`better` (327–350) prunes only candidates with a **strictly better attainable** single-exchange representative; the globally lex-least list (over *all* pure bases, §4.1 line 92) is never pruned.
- The two-fiber bound (3) (§4.2, lines 108–116; `lift` fiber block ~270–295) is proved from **global** canonical minimality, not from single-exchange survival: the fiber re-basis + coordinate change to `e_1,e_2` would lex-improve the global minimum if (3) failed. I specifically checked the multi-exchange worry — it is resolved because (3) is a property of the global minimum, which the algorithm enumerates and keeps. The code’s augmented counts (basis multiplicity + used extras) are ≤ full fiber counts `2^f−1`, so the test is a valid necessary condition. `removed=0` for non-square rows matches (3) being square-only.
- `subs`/`flags`/`extend` (33–94): reduced-pivot subspace enumeration is complete; `flags` orbit-marking under a (possibly proper) stabilizer subgroup keeps ≥1 per true orbit (over-cover, safe); `iso(5)=identity` (line 49) is a deliberate under-reduction that cannot skip classes (see P2-2).
- `right3` (912–936): I verified the prune `if n−d ≥ r−len(V): return` triggers exactly when all `r−n` dependent columns are placed (remaining-dependents ≤ 0), so every full-rank right list is covered in all interleavings; yielded lists all have rank `n`. The component-rescaling canonical form (first nonzero entry = 1 per touched component, skip if any = 2) matches §4.3. Correct.
- Cube search stabilizer guards `need(…"pencil stabilizer")` (519) and `need(…"net stabilizer")` (639) **verify** each recorded orbit element actually stabilizes, preventing false orbit identification — exactly the safeguard against the “false per-orbit necessity” bug. Subgroup truncation (16/10 elements) only under-reduces. Sound.

Conclusion: the canonical/orbit cover exhausts all isomorphism classes, and the mod-4 simultaneous lift system is mathematically equivalent to zero Witt carry. **No P0.**

---

## 2. Simultaneous order-5 action: exact minimum 36

### 2.1 Averaging reduction — VERIFIED (correct direction)
Report §7.1 (line 244): for a C5-invariant list detected by an *arbitrary* form Φ, average `Φ̄ = ∑_{g} gΦ`. In char 2, `5≡1`; `J` invariant and `K` fixed (functoriality + list invariance) give `Φ̄(K)=5Φ(K)=Φ(K)≠0` and `Φ̄|_J=0`. So an invariant detector suffices. The search imposes symmetry on the **form only** and tests *every* cancellation on its singular locus (`sing5`, 1371–1394, enumerates both kernels and full orthogonality; `relations`, 1464–1478, no list symmetry). This is not a symmetry-constrained list search; no false per-orbit necessity. The invariant-form space (25-dim) and the coefficient-scaling orbit cover are proved complete (§7.1 weight/Frobenius argument; `c5forms`, 1324–1368, `need(…"cyclic subgroup")` at 1349 guards the subgroup-step claim). Sound.

### 2.2 Exact 36 and the explicit witness — VERIFIED
`cyclic5` (1481–1494) asserts counts `(49804, 620652, 324222, 4)` (line 1493, matches report table line 240) and for each hit `need(len(U)==36 and rel==[(1,(1<<36)-1)])` — exactly one relation, using all 36 columns, divided value 1 (rank 35/nullity 1). `check36` (1497–1531) independently:
- decodes each column to a triple and checks `pair(x,pair(y,z,5),25)==u` (1505);
- checks all three pair ranks = 20 (1508–1513);
- checks every integer coordinate sum even (`C5 cancellation`, 1516) ⇒ genuine mod-2 cancellation;
- builds carry `t//2%2`, checks every elementary derivative pairs 0 with Φ, tangent rank 124/125, `red(carry,T)` nonzero and `(phi&carry)` odd (`C5 detection`, 1528) ⇒ nonzero Witt carry detected.
The 5-dim span of each mode is argued from tangent codimension (a 1-dim quotient would drop tangent rank to 20). The printed 36 triples and mask `304246408937502433491983302037901316` (report lines 250–262) are tied to Φ by the decode check. The claim is correctly scoped: “36 is exact **for this detector family**” and excludes invariant lists <36; it is **not** claimed as `L_2*`. No overclaim. Sound.

---

## 3. Ternary lower bound `L_3* ≥ 12` and diagonal minimum 32

### 3.1 p=3 carry criterion — VERIFIED
§1 (lines 26–29): cubing lifts, `S≡0 (mod 3) ⇒ S³≡0 (mod 9)`; expanding and dividing by 3 gives `K' = −∑_{i≠j} u_i^{⊙2}⊙u_j + ∑_{i<j<k} u_i⊙u_j⊙u_k` (since `−2≡1`). `a³≡a (mod 3)` so cubed lifts represent the same class mod `J`. `witness3` (1284–1290) checks this identity exactly with integer entries (including −1), using exact `//3` (sums divisible by 3). Mod-9 vs mod-3 handled correctly. The pencil lemma (§2, lines 60–68) excluding modes ≤2 is proved inline (Schur-complement `F=0, EC^jD=0`, invariant `W_0⊂H`, eigenspace lifting, residual removal via `(C−λ)W_0+im D=W_0`). Sound.

### 3.2 L=11 excluded in unrestricted dimensions — VERIFIED
§6.1 (lines 180–193): `L≤11 ⇒` sum `≤12`, min `≥3`, no two 3s. Only smallest pairs: `(3,4)` with `r≤7` (rows (3,4,6)/(3,4,7)) and `(4,4,4)` with `r≤7` (row (4,4,7)). `(3,5,·)` forces sum `≥13`. `(3,3)` all-length vanishing from pencil + (1) forcing `r∈{5,6}` (rows (3,3,5)/(3,3,6)). Ternary census `82+1964+808+64187+5391+8936 = 81,368` ✓ (line 191). Hence `L_3* ≥ 12`. The ternary obstruction `solve3` (1146–1189) uses `ann3` annihilators (1101–1121) and `insert3` (1086–1098); I verified `insert3`’s sign bookkeeping — the unpack `b,a = B[i]` swaps +1/−1 masks so the reduction **subtracts** the stored +1-pivot row, correctly canceling the pivot; `~` complements are safe on finite non-negative masks. `need(0 not in E)` (1188) is the correct constant-in-span dual test (bit 0 = constant). `right3`/`masks3`/`better3` mirror the verified binary logic. Sound.

### 3.3 Diagonal family minimum exactly 32 — VERIFIED (both directions)
- **Lower ≥32**: `plane3` (1222–1246) checks all `C(13,7)=1716` seven-point selections; `need(0 not in B)` (1244) shows the value coordinate is never in the constraint span ⇒ ≥8 active points. The “≥4 terms per active row” step (§6.2, line 206) I re-derived in full: with 3 terms/3 rank-1 blocks, `AB^t=I ⇒ B^tA=I`; the x-partial at term k gives label dependence coefficients `(w_j A_{jk}B_{jk})_j ∝ (w_j)_j`, and since `w_j≠0` this forces `A_{jk}B_{jk}=λ_k` **equal across j** (the `w_j` cancels — the step is valid, not a gap); then `∑_j A_{jk}B_{jk}=3λ_k=0` contradicts `(B^tA)_{kk}=1`. Hence ≥4 terms/row, total ≥32. Rigorous.
- **Upper ≤32 / witness**: `witness3` (1249–1300) builds the 32 triples of §6.3, checks cancellation mod 3 (1284), the carry identity, every derivative pairs 0, tangent rank 191, augmented 192, and `dot(phi,K)%3==2` (≡−1, nonzero) (1297–1299). The single wrapped `d_{i−1}` incidence at `i=0` giving integer dot −3 ⇒ pairing −1 is consistent. Exact 32 established; unrestricted `L_3*≤32` follows. The report correctly leaves the unrestricted ternary minimum open. Sound.

---

## 4. Verifier integrity

- **No floating-point / assert / true-division leak**: grep for `assert`, `pow(`, `**`, true `/`, float/complex literals returned only the shebang, the docstring, and the *string* `"146 / 147"` (line 822). All arithmetic is integer (`//`, `%`, `<<`, `bit_count`); failures use `need` (raises `ValueError`), never `assert`. Confirms the §8 AST-scan claim (line 397) structurally.
- **No silent truncation**: `wh_table` bit-packing `∑_k int.from_bytes(b[k::8],"little")<<k` (137–162) reconstructs `∑_j b[j]<<j` exactly at arbitrary precision; batching `islice(it,32768)` (419) drains fully; worker split `idx % j == i` (415) covers every residue.
- **No skipped branch**: the only enumerative skips are `partition`’s `p[0]<n` (full-fiber exclusion, 132), `chunks`’ limit prune (362, justified by (3)), `main`’s `(4,4,11) p[0]==1` (1583, justified §4.2), and `right3`’s dependent-count prune (922, verified complete). All are necessary-condition filters preserving the global minimum.
- **No tautology**: the obstruction assertions (`1 not in eq`, `0 not in E`, `0 not in B`) are genuine consistency tests that raise on a detected counterexample; the census `need` equalities (1493, 1540, 1570, 1614) pin exact counts.
- **C3 search** (`forms3`/`cyclic3`, 1417–1541): iterates all 65536 H-values with orbit marking (exhaustive), `gov` actions preserve pair matrices by construction (`change(M,A,B)==M`), odd-order averaging valid in char 2. The 4-case matrix classification (I,I)/(P,I)/(P,P)/(P,Q) is a complete rank/relative-position classification for 2×2 over F4 up to the stated equivalence. Sound.
- **§7.4 alternating-slice probe** (`audit`, report lines 321–384): explicitly auxiliary, “no main bound depends on it”; even if imperfect it cannot affect the theorems. It inherits the filename defect (P1).

---

## 5. Census arithmetic cross-check (hand-verified, not executed)

| Quantity | Report | Recomputed | OK |
|---|---|---|---|
| New binary systems | 440,893 | 296,351+98,615+45,927 | ✓ |
| New adjusted | 78,160 | 49,321+19,215+9,624 | ✓ |
| New list pairs | 3,027,016,256 | 489,738,658+583,615,980+1,953,661,618 | ✓ |
| Ternary systems | 81,368 | 82+1,964+808+64,187+5,391+8,936 | ✓ |
| Cube augmented | 6,649 | 5,754+895+0 | ✓ |
| C5 counts | (49804,620652,324222,4) | matches `need` at 1493 | ✓ |
| C3 counts | [1168,518,88,206] | matches `need` at 1540 | ✓ |
| plane3 selections | 1,716 | C(13,7) | ✓ |

The delivered script **is** the 16_28 version: threshold-5 rows present (424), `BINARY` includes (4,4,11)/(4,5,10)/(5,5,10) (1543–1551), final line `PASS 16 <= L2 <= 28, 12 <= L3 <= 32` (1624). The stale references are a naming defect, not a content gap.

---

## 6. Findings

### P1-1 — Stale verifier filename breaks reproduction as written
`report_witt_carry_16_28.md:16` (standalone-program link), `:318` (`run_path("verify_witt_carry_15_28.py")` in the §7.4 driver), and `:392–394` (all three §8 commands) reference **`verify_witt_carry_15_28.py`**, but the delivered file is **`verify_witt_carry_16_28.py`**. Running §8 or the §7.4 driver verbatim raises `FileNotFoundError`. The script content is correct and complete (see §5); this is purely a rename-consistency defect.
**Fix:** update the link, the `run_path` argument, and the three commands to `verify_witt_carry_16_28.py` (or rename the file to match the report). Re-run §8 afterward and re-confirm the source SHA-256.

### P2-1 — Reproducibility metrics not independently confirmable read-only
`report…md:397–402` asserts wall times (201.388/195.600/191.010 s), byte-identical stdout across `-B`/`-O`/`-W error`, stdout SHA-256 `aa1d16…`, and source SHA-256 `f1de4a…`. This audit could not execute the script (no execution tool; plan mode), so these are unverified. In particular the source hash must be checked against the file **after** the P1-1 rename. Recommend the authors re-run and confirm; a referee with execution should replay all three modes.

### P2-2 — `iso(5)` under-reduction should be flagged as safe, not silent
`verify…py:49` returns the trivial subgroup for 5 new directions (“trivial subgroup suffices”); report §4.2 (line 110) says “For five new directions use just the identity on the quotient.” This is an over-cover (keeps more representatives) and cannot skip isomorphism classes, but the report should state explicitly that it is a deliberate *under*-reduction, to preempt the necessity-vs-sufficiency concern. Clarity only.

### P2-3 — Shape exhaustion argued implicitly; add an explicit L≤15 table
`report…md:152–176` establishes coverage by cap-union minimization. It is complete, but the mission’s example shapes `(4,5,6)`, `(4,5,7)`, `(5,5,6)` are covered only implicitly via `r≤15−c`. Adding the short shape→row table (as in §1.2 above) would make exhaustion auditable at a glance. Documentation only.

---

## 7. Verification status and residual risk

- **Verified by re-derivation (static):** lift-obstruction duality (binary & ternary), `insert3`/`ann3` sign correctness, `right3` coverage, fiber bound (3) from global minimality, orbit/stabilizer guards, C5/C3 averaging direction, §6.2 “≥4 terms” step, p=3 carry identity, all shape/rank coverage, census arithmetic.
- **Not verified (requires execution):** actual runtime counts, wall times, stdout/hash equality, and the decode of the printed 36-term mask to the printed triples. These are asserted by `need`-checks in the script and are internally consistent, but a referee should run `python3 -I -B verify_witt_carry_16_28.py` (after P1-1) to confirm.
- **Residual risk:** low. The only correctness-critical prunings are necessary-condition filters that provably retain the global minimum, and the orbit suppressions are guarded by explicit stabilizer `need`-checks. No P0 identified.

**Recommendation: PASS_WITH_FIXES** — accept the mathematics; require the P1-1 filename fix and a confirming execution before publication.
