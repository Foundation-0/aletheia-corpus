# LPI-297 · Stage 2B | Math transfer report

Upstream is pinned at `solved-conjectures@28328e858`. "Rebuilt" means compiled here with Lean and Mathlib v4.35.0. "Grep" means a text scan for `sorry`, `axiom` and `native_decide` with no rebuild. Finite checks are in `verify_lpi297_transfers.py`.

## Main findings

1. **#361: our open Q3 is covered for large n by upstream's written theorem.** `results/erdos-361-critical/PROOF.md`, Theorem 1 with k=2 and N=t/2, gives F = t/2 − ⌊(t−3)/3⌋ for all sufficiently large even t. That equals ⌈t/6⌉+1, the Q3 formula in our merged math0 PR #187. Exhaustive search to t=48 gives exactly our exception set {2,12,16,18,22,24,30}. The upstream proof is unreviewed, has no Lean and gives no threshold.
2. **#361: the sparse Freiman hypothesis is now proved.** `lean_freiman/Conjectures/FreimanSparse.lean` derives it from the Kneser theorem already in upstream's `PlagneExactOrder.lean`. Conjecture 9.4 (odd targets) is therefore unconditional in Lean. The brief's premise that this hypothesis stalls the interior is out of date.
3. **#616: upstream improves the leading coefficient, but our bound is at least as good for every 3 ≤ r ≤ 1,500,000,000.** The two results complement each other.

## 1. Active Erdős target audit

### #616: partial result, unconditional upper bound

| Item | Status |
|---|---|
| `transversalNumber_le`: τ ≤ ⌈(r+2)/(5+10⁻⁸)⌉, r ≥ 3 | Rebuilt. 0 `sorry`. Axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Hypotheses | r-uniform. Every nonempty subfamily spanning ≤ 3r−3 vertices has a common vertex. Families may be infinite |
| 3/16 lower construction (Erdős–Hajnal–Tuza) | Cited, **not formalized** (`FORMALIZATION.md:63`) |
| Older 10⁻²⁸ finite-row lemma | Not formalized, and no longer needed |
| Optimum coefficient | **Open** in [3/16, 1/(5+10⁻⁸)] |

* The improvement removes exactly 16/500000001 of the 1/80 gap, about 3.2·10⁻⁸ of it.
* Our PR #188 theorem `erdos616_full_pairwise_closure` gives 5t ≤ r+4 when τ ≥ t ≥ 2, so τ ≤ ⌊(r+4)/5⌋. Its local condition (`HasLocal3r3`) is the same one, stated for finite families.
* Upstream first beats that bound at **r = 1,500,000,001**. In the tested range 6 ≤ r ≤ 20,000 ours is strictly better exactly when r ≡ 0 or 4 (mod 5).
* **Effect on our stated opening:** PR #188 leaves the r=5t pentagon and six-edge LP configurations alive. Upstream excludes any actual family with r=5t and τ ≥ t once t ≥ 700,000,001. The LP points themselves still exist, and smaller t is untouched.

### #361: three separate statements

| Statement | Proof | Lean |
|---|---|---|
| Odd t, q=2, N=⌊ct⌋, 0<c<1 fixed: F=⌊N/2⌋, evens the unique optimum | Written | Upstream is conditional on `FreimanSparseLemma`. **Unconditional here** via `FreimanSparse.lean` |
| c=1, odd t | Written | Unconditional upstream (`F_self_of_odd`) |
| Fixed k, q≤k: F(N,t)=⌊N/q⌋+q−2, t large | Written, unreviewed | None |
| Fixed k, q>k: interval formula (contains our Q3) | Written, unreviewed | None |

* Evidence for the discharge: the local copies of both upstream files are byte-identical to the pinned ones. `FreimanSparse.lean` compiles, `leanchecker` returns 0, and all three `#print axioms` lines show the standard axioms only. SHA-256 `194099d775dbc5406e5eafe2c2d57427a1f6d1c7009fb45db91e409c0b574bc3`.
* Its scope is **odd targets only**. For q ≥ 3 the written proof uses Lev's multiple-addition theorem, which this does not supply.
* ⌊N/q⌋+q−2 is not a universal formula. When q>k the interval value can be larger, and both cases need t large.
* Our result V_G(ν;d) = (d−½)+B_G(ν;1−d) concerns a continuous group-labelled problem. It is not superseded.

### #554, #1192, #1194

| # | What is proved | Lean (grep, not rebuilt) | Relation to us |
|---|---|---|---|
| 554 | R_k(C_{2ℓ+1})/R_k(K₃) → 0 for fixed ℓ≥3. **C₅ stays open** | 0 `sorry`, 0 axioms, "full for the partial results" | **No collision.** Ours is max-cut distance under odd girth (#23), theirs is multicolour Ramsey growth. Only the word "odd cycle" is shared |
| 1192 | Sharp energy threshold h* = k(r−1)−k(k+1)/2 for polynomial graphs, plus translate counts. General existence open | 0 `sorry`, 0 axioms | None. The match with our C₇ cut row n² is n²=2Tₙ−n, a coincidence of quadratics |
| 1194 | One perfect difference set with aₙ ≪ n^2.9999. Optimal exponent open in [2, 2.9999] | 0 `sorry`, 0 axioms. Counting function not formalized | None |

### Collision status of our 14 targets

Search was by problem number in file names under `results/` and `lean/Conjectures/`. A result filed under another name would be missed.

| Target | Verdict |
|---|---|
| **#361** | **Collision.** Q3 tail covered by a written upstream proof. Our finite range 32–112 and the V_G law stand |
| **#616** | **Partial overlap.** Better asymptotic coefficient upstream, better bound at practical r from us |
| #151 #195 #243 #273 #311 #600 #628 #642 #644 #686 #1056 #1082 | No file found |

## 2. Cross-pillar bare-form transfer

The four steps are: (1) strip to the bare operator, (2) exact match with an object of ours, (3) one concrete check, (4) verdict. **PASS covers only the identity stated**, never the surrounding theorem.

| Source | Bare operator | Match in our repos | Concrete check | Verdict |
|---|---|---|---|---|
| Weetman C₅ | A²+A−I=J | math0 odd-girth C₅, Horn J−2A, pentagon Gram J+2I+A | All entries equal | **PASS** (identity). Finiteness theorem **FAIL**: C₅ has λ=0, the new case is λ>0 |
| Rainbow C₇ | C₇ adjacency | math0 #23 C₇ blow-up at size one | χ=(x−2)(x³+x²−2x−1)² | **PASS** (identity). Method **FAIL**: edge-colour counting against bipartization |
| Bell–Skandera | Real-rooted, nonnegative integer coefficients, constant term 1 | det(I+zG) for an integer PSD Gram G (`continuum`) | Minor sums of 4 Grams satisfy Kruskal–Katona | **PASS**. Every integer PSD Gram has principal-minor sums that form an f-vector |
| Bétermin FCC/BCC | G·G*=I | `continuum` cubic-cusp Grams | (I+J)(4I−J)=4I | **PASS** (duality identity). Cold-spot theorem **FAIL**: it minimizes a theta sum over translations, and we have no such functional |
| Adjacency Nordhaus–Gaddum | Seidel S=J−I−2A | Horn matrix | S(C₅)=Horn−I | **PASS** (identity). Bound is strict at C₅ (5<17/2), so no extremal transfer |
| Jalan–Moshkovitz H₄ | Trace-zero involution | Folkman F, axial Gram 3I+F | H₄P=2PF, det P=8 | **PASS** (similarity). **H₄ ≠ 3I+F entrywise**. Expander theorem **FAIL** |
| AFKK 2.8/2.9/5.1 | Independence number under random sampling | None | Fails at step 2 | **FAIL** |
| Cosimple zonotope | Integer relation lattice, Gram diag(154,385) | `incentre-lattices` | Fails at step 2: any positive diagonal 2×2 form would match | **FAIL** |
| Permutation expanders (1/4) | Averaging operator on a permutation group | Hadamard/FWHT tooling | Fails at step 2: ours is a fixed abelian transform with no generator selection | **FAIL** |
| `review/tutte-growth-sequences-1222` | Limit of T_G(x,y)^{1/n} for d-regular graphs, d≥3 | None | Fails at step 2. A growth limit is not a Gram or spectral identity | **FAIL** |
| `review/planar-distance-moments` | Gaussian moments with weight 1/(t+(r−1)²), Erdős #1085 | `continuum` envelopes | Fails at step 2. Only the factor (r−1)² is shared | **FAIL** |

`bayt-al-hikma`: no transfer. The Karajī and Shen Kuo sequence matches in the field test are elementary quadratic and cubic counting.

**Status notes.** The general Bell–Skandera PASS rests on upstream's theorem (0 `sorry` by grep, not rebuilt here); I checked only the 4 Grams. Permutation expanders is conditional: `perm_group_quarter_expander_set` takes five hypotheses (Kassabov, Maróti, Golden–Thompson, Feit–Thompson, walk scaffold). Jalan–Moshkovitz and Weetman are labelled partial Lean upstream. D_n cold spots for n≥4 have priority with Li and Wang (Zenodo, 22 October 2026).

**Correction to the brief.** FCC has *basis* determinant 2 and **Gram determinant 4**. The scaled BCC Gram has determinant 16. The product identity 4I is correct with BCC scaled as 4G*.

## 3. Top two strikes

**Strike 1: math0, #361.**
* Change Q3 in the `erdos-361` README from "open" to "large n covered by an unreviewed written proof with no threshold", and cite it.
* Add the Freiman discharge as a Mathlib study. It cannot go into the current pure-`Init` package.
* Then aim at the remaining gap: an explicit threshold for the k=2 case, or our charging lemma q+r ≤ h+1 for even n ≥ 114.
* Stop if the threshold extracted through Roth's theorem is far beyond computation. The charging lemma is then the only route.
* Offering `FreimanSparse.lean` upstream would be a public contribution, so that is your decision.

**Strike 2: aletheia, `alg-sieve` exact witnesses.**
* Add primitive gcd with multiplicity, and a rational solver for B=aA+bI+cJ.
* Accept when it returns the C₇ cubic with multiplicity 2, Horn=(−2,0,1) and pentagon=(1,2,1), and rejects the tampered versions in our verifier.
* Fix the Dukes row 10 `__int128` overflow separately with multi-limb remainders.

A smaller edit: add the r = 1,500,000,001 crossover to the #616 README.
