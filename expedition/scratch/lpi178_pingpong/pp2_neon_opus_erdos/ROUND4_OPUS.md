# Round 4 Adversarial Audit — Erdős Problem #811 (Axenovich–Clemen Conjecture)

**Auditor:** Round 4 independent adversarial review (Lean 4.36.0 + exact-arithmetic Python)
**Date:** 2026-12-19
**Target:** `FormalConjectures/ErdosProblems/811.lean :: erdos_811.variants.cliques_conjecture`
**Staged study (read-only, untouched):** `scratch/pr_stage/pr_math0_pp2_neon_opus_erdos/studies/erdos-811-rainbow-cliques-conjecture/` @ commit `522c37ee829e5e568e513f28d4a85ef90573f63f`
**Scratch work:** `scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/r4/` (`src/`, `build/`, `py/`, `SanityAudit.lean`, `Mutation.lean`, logs)

---

## Overall Verdict: **PASS_WITH_MINOR_NOTES**

- **Formal mathematics: PASS, no reservations.** I rebuilt all 7 modules from source, including `Erdos811CertCore` (I did *not* reuse any Round 3 `.olean`), with `-DwarningAsError=true`. All produced zero output. `#print axioms` gives only `[propext, Classical.choice, Quot.sound]`, or `[propext]` for the pure-`Init` certificates. `leanchecker -v` replays every module. The statements match `FormalConjectures` exactly: I proved this mechanically by restating the FC text in a fresh namespace and closing it with the study's theorems. A mutation control shows that test is not vacuous. My non-vacuity probes compile.
- **Prose: one REQUIRED pre-push fix (R4-1).** The README misstates the prior art. It says that before this work every $q \ge 5$ with $q \equiv 0, 1 \pmod 4$ was open. That is false. Axenovich–Clemen's **Theorem 1.2 and Lemma 4.1** (perfect difference sets, plus Peluse's theorem) already settle a density-one set of $q$, which includes $q = 13$ and $q = 16$. The genuine novelty is still very large: it is the *complete* resolution, and every individual case $q \in \{5, 8, 9, 12, 17, \dots\}$ (all $q \equiv 0,1 \bmod 4$ with $q-1$ a prime power) was previously unreachable. But the README sentence has to be corrected before anything goes public.
- I found no soundness bug, quantifier mismatch, vacuous predicate, float contamination, or hygiene leak.

---

## 1. Verbatim Statement Fidelity & Non-Vacuity — **PASS**

### 1.1 Reference source
All five copies of `FormalConjectures/ErdosProblems/811.lean` under `scratch/` are byte-identical (SHA-256 `2b87ae10…fe9568b`). The formal-conjectures checkout is at `60dd0304` (2026-12-18). `IsRainbow` comes from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean:235`, in namespace `SimpleGraph`. Both FC and the study use **Mathlib's** `SimpleGraph.EdgeLabeling` / `TopEdgeLabeling` (`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`), so there is no shadow labelling type.

### 1.2 Line-by-line comparison
| Item | FC | Study | Match |
|---|---|---|---|
| `IsRainbow` | `Function.Injective (c.pullback f)` (`SimpleGraph.IsRainbow`) | `Erdos811.IsRainbow`, identical body (`Erdos811Blowup.lean:29-31`) | ✔ (namespace differs only) |
| `IsBalanced` | `∀ i v, ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m` | identical (`Erdos811Blowup.lean:35-36`) | ✔ |
| `HasRainbowProperty` | `∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] → ∀ C, IsBalanced C → ∃ f : H.Copy ⊤, IsRainbow f.toHom C` | identical (`Erdos811Blowup.lean:41-44`) | ✔ |
| `variants.clemen_wagner` | `(k) (hk : 1 ≤ k) : ∃ C : TopEdgeLabeling (Fin (13^k)) (Fin 6), IsBalanced C ∧ ∀ f, ¬ IsRainbow f.toHom C` | `erdos_811_variants_clemen_wagner` (`FiniteCases.lean:715`) | ✔ |
| `variants.k4` | `¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4))` | `erdos_811_variants_k4` (`FiniteCases.lean:722`) | ✔ |
| `variants.axenovich_clemen` | `(ℓ k) (3 ≤ ℓ) (Odd ℓ) (1 ≤ k)`, clique size `⌊Real.sqrt ℓ + 7 / 2⌋₊` | `erdos_811_variants_axenovich_clemen` (`OddSum.lean:495`) | ✔ |
| `variants.cliques` | `(q) (10 ≤ q) (q % 4 = 2 ∨ q % 4 = 3)` | `erdos_811_variants_cliques` (`OddSum.lean:556`) | ✔ |
| `variants.cliques_conjecture` | `(q : ℕ) (hq : 4 ≤ q) : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q))` | `∀ q : ℕ, 4 ≤ q → …` (`CliquesConjecture.lean:44`) | ✔ (same Π-type; binder names only) |

### 1.3 Mechanical fidelity test (stronger than eyeballing)
In `work/r4/SanityAudit.lean` §(c) I restated FC's `IsRainbow`, `IsBalanced`, `HasRainbowProperty` and all five `erdos_811.variants.*` statements, copied verbatim into a fresh namespace `FCRef`. Each one is closed by a bare term `Erdos811.<thm> …`, with no unfolding tactics. All five typecheck.

**Mutation control** (`work/r4/Mutation.lean`): I made two perturbed copies of the definitions. One changed `(n - 1) / m` to `n / m` in `IsBalanced`. The other changed the colour count to `H.edgeSet.ncard + 1`. Both make the same `exact` **fail** with `Type mismatch` (exit 1, 2 errors). So the fidelity test genuinely discriminates.

### 1.4 `SanityAudit.lean` (non-vacuity) — compiled `exit=0`, 2.07 s, `-DwarningAsError=true`
- **(a)** `C4 := TopEdgeLabeling.pullback ((oddSumLab 3).compRight eZ3.symm) eV4.toEmbedding` on `Fin 4` with labels `Fin 3`. This is exactly the `oddSum_base_exists` transport.
  - `C4_balanced : IsBalanced C4` ✔
  - `C4_has_rainbow_K3 : ∃ f : (⊤ : SimpleGraph (Fin 3)).Copy ⊤, IsRainbow f.toHom C4`, via the triangle `Fin.castSucc` (colours 1, 2, 0) ✔
  - A spot-check `example` confirms `C4.get 0 1 = 1`, `C4.get 0 2 = 2`, `C4.get 1 2 = 0`, `C4.get 1 3 = 2` (apex `2x`) ✔
  - `part_a` packages these. Axioms: `[propext, Classical.choice, Quot.sound]`.
- **(a′, extra)** `K2_hasRainbowProperty : HasRainbowProperty (⊤ : SimpleGraph (Fin 2))` is **proved true**. So `HasRainbowProperty` is not vacuously false either.
- **(b)** `erdos_811_variants_cliques_conjecture q (by norm_num)` instantiates cleanly at q = 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 and 100 (15 `example`s).
- `#print axioms FCRef.erdos_811.variants.cliques_conjecture` gives `[propext, Classical.choice, Quot.sound]`.

### 1.5 Bridge sanity
`not_hasRainbowProperty_of_base` (`Blowup.lean:314`) negates the `∀ᶠ` correctly. Given `M`, it picks `k = M + 1` and uses `N^k ≥ 2^k > k > M`, `N^k ≡ 1 [MOD (⊤).edgeSet.ncard]` (through `top_fin_edgeSet_ncard`), and transports colours `Fin (q.choose 2) ≃ Fin (edgeSet.ncard)` with `compRight`. There are no off-by-one issues: `(N^k − 1)/m` is exact because `m ∣ N^k − 1`.

---

## 2. `Erdos811FiniteCases.lean` & `Erdos811CertCore.lean` — **PASS**

**Trust boundary.** Every `checkCert` / `checkEdgesComplete` / `orbMask` / `hU_*` / `hreps` fact is discharged by `decide` or `decide +kernel`. Every soundness lemma is a kernel-checked proof. A soundness loophole would therefore have to live in a *statement*, so I audited the statements:

- **`ValidSet` (`FiniteCases.lean:140-148`)** is the abstraction of "a rainbow K_q exists". Its fields are `card = q`, vertices `< N`, `orbOk` on all distinct pairs, `minA ≤ |S ∩ [0,m)|`, rainbow-injectivity `rb`, and surjectivity onto all `m` colours. `validSet_of_rainbow_natCol` (`:644`) and the two-layer bridge build it from an actual `IsRainbow` copy: `surj` comes from `Fintype.bijective_iff_injective_and_card` with `|E(K_q)| = m`. Leaf `ds` refutes `|ch| + |avail| < q`, and leaf `da` refutes `|A-part| + |avail ∩ A| < minA`. Both are justified by `ValidSet.card_eq` / `minA_le`, as proved inside `checkCert_sound` (`:442-570`).
- **`Matches` invariant (`:151-157`).** `matches_root` starts from `([], 0, 0, (1<<<N)−1)`. `testBit_fullMask` / `testBit_clearBit` / `testBit_one_shiftLeft` are exact bit lemmas. `compatW_sound` and `addOne_sound` prove that bitmask colour tracking agrees with `rb`. `tryAdd_sound` enforces `ch.length ≤ q`. In `checkEdges_sound`, the edges of colour `c` are enumerated exhaustively from `edgesOfCol c`, which is sound through `checkEdgesComplete_sound`: every pair `u < v` appears in `edgesOfCol (col u v)`. The `nextAm` pruning (dropping the non-chosen endpoint once an edge with exactly one chosen endpoint is exhausted) is covered by the induction.
- **Fuel.** `checkCert … 0 … = false`, so running out of fuel can only make the checker *reject*, never accept.
- **No unused or misleading hypotheses.** `hq : 8 ≤ q` is used for the pigeonhole step `q − 1 ≥ 7`, which puts at least 4 vertices in one layer. `hU_valid` (`u` a unit with `u·s1 ≡ s1`), `hU_hit`, `hU_inv` and `hreps` are each consumed in the reduction.

**Round 3 `hreps` fix (`FiniteCases.lean:976`)** — independently re-derived in Python (`python3 -I -B`):
- m = 28: the stabiliser of s1 = 7 in (ℤ/28)ˣ is exactly U = {1, 5, 9, 13, 17, 25}. `hU_hit` and `hU_inv` hold. The symmetrised set {orbMin d : orbMin d ≤ orbMin(−d)} is {1, 2, 4, 7, 14}, which equals `reps`. The *raw* orbMin image is {1, 2, 3, 4, 7, 14, 21}, so without symmetrisation the reps 3 and 21 would have been missing. This confirms the Round 3 catch.
- m = 36: the stabiliser of s1 = 9 is U = {1, 5, 13, 17, 25, 29}. The symmetrised set is {1, 2, 3, 4, 6, 9, 12, 18}, which equals `reps`. The raw image adds {7, 21, 27}.
- The symmetrised condition is sound because both orientations of every A-pair are checked by `validOrbMask` (`CertCore.lean:44-47` tests `(v−u) mod m` and `(u−v) mod m`). After translating and scaling the pair with the global minimum to `(0, r)`, every other A-pair has orbMin ≥ r in both orientations. The masks are tied to `orbMin` by the `k*_orbMask_*_spec` kernel facts.

**Symmetry coverage for q = 8, 9.**
- `twoLayerSwap` sends `(x,0) ↦ (x,1)`, `(x,1) ↦ (x+s1,0)`, `∞ ↦ ∞`. Under it every colour shifts by `+s1`, which I checked by hand for all five edge types; `twoLayerFun_swap` proves it.
- `twoLayerTrans` shifts colours by `2t`. `twoLayerScale` multiplies colours by `u`, which needs `u·s1 ≡ s1`.
- `encV` is a bijection onto `[0, 2m]`: `encV_inj`, `encV_lt`.
- `col2Layer_encV` covers all 9 `(u, v)` shape combinations; the diagonal cases are discharged by `u ≠ v`.
- At most one vertex of a K_q is the apex, so q − 1 ≥ 7 vertices lie in A ∪ B, and swap makes |A| ≥ 4. That justifies `minA = 4`.
- No case is left uncovered.

---

## 3. `Erdos811EvenTwoLayer.lean` & `Erdos811OddSum.lean` — **PASS**

- **DFT sign conventions.** `dft φ r = Σ φ(x)·e(−r x)` (`:449`). Then `dft_shift_sub` gives `φ(·−t) ↦ conj(e(rt))·φ̂`, and `dft_shift_add` gives `φ(·+t) ↦ e(rt)·φ̂`; the second is derived from the first with `t ↦ −t`, so the two are consistent. `dft_conv` is the convolution theorem. `weighted_parseval_re` reads `Σ_r Re e(rt)·|φ̂(r)|² = m·Σ_y φ(y+t)φ(y)`, which is the correct real part of `Σ_r e(rt)|φ̂(r)|² = m·(φ ⋆ φ)(t)`.
  - These are proved lemmas, so a sign error would have stopped compilation. I checked them for *meaning*, and they mean what the docstrings say.
- **`twoLayer_conv_and_antipodal` (`:612`).** The convolution identity `1_A*1_A + 2·1_A*1_B + 1_B*1_B(·−s1) = 2 + (1−2ε)D` matches the colour rules of `twoLayerFun`. Each colour has exactly one rainbow edge; ordered pairs count twice; the diagonal terms `D` come from `2x` / `2y+s1`; the apex edge subtracts when ε = 1. The bound `ΣD² ≤ (q−ε) + 4(1−ε)` is the one stated in the README.
- **`TrigFree`.** `dagger_sq` is a single `linear_combination (…) * hCS` identity. `weight_factor` is `ring`. `final_3a/3b_eps0/1` reduce to polynomial inequalities via `q = 10 + k` / `16 + k` and `nlinarith` with explicit power hints. These are trig-free in the sense of the statement; `Real.sqrt` is used only in `dagger` / `exists_unit_sqrt_nonneg_im`, which is harmless.
- **3a / 3b coverage.**
  - 3a requires `q ≥ 10` and `q.choose 2 % 4 = 2`. It is used for q = 12 and 13 (m = 66, 78), with s1 = 33 and 39, both odd.
  - 3b requires `q ≥ 16` and even m, with s1 = 1.
  - With the odd-m branch (q ≥ 6) and certificates for q ∈ {4, 5, 8, 9}, the case split in `erdos_811_variants_cliques_conjecture` (`CliquesConjecture.lean:44-63`) is exhaustive. I checked residues 0, 1, 2, 3 mod 4 against the thresholds 12 and 16 by hand.
- **OddSum.** `oddSumLab_noRainbowClique` (`:138`), with hypothesis `ℓ ≤ p² − 3p`, matches the README's 3-AP argument; I re-derived both branches:
  - With ∞ in the clique: `(p−1)(p−2) ≤ ℓ−1`.
  - Without ∞: each centre has at most one 3-AP pair, giving at most 2p ordered 3-APs, so `p(p−1) − (ℓ−1) ≤ 2p`.
  - Both branches contradict `ℓ ≤ p² − 3p`. For `m = q(q−1)/2`, the bound `m ≤ q² − 3q` holds exactly when q ≥ 5, so q = 6, 7 are covered.
  - `erdos_811_variants_axenovich_clemen` derives the FC floor-sqrt statement from the strengthened one, using `⌊√ℓ + 7/2⌋ > √ℓ + 5/2`.

---

## 4. Independent Recompilation, Axioms, `leanchecker` — **PASS**

Environment: `leanprover/lean4:v4.36.0` (commit `611c117b`), Mathlib from the prebuilt cache at `portal_lsernau_abc_lean/repo`, `LEAN_PATH = work/r4/build : $BASE_LP`. Sources were copied to `work/r4/src/`, with SHA-256 identical to the staged files.

**Source-level scan** of all `.lean` files for `sorry`, `native_decide`, `axiom`, `partial`, `implemented_by`, `extern`, `unsafe`, `opaque`, `set_option`, `macro`, `elab` and `ofReduceBool`: **0 hits**. There are not even any `set_option`s.

| Module | `lean -DwarningAsError=true` | output | `leanchecker -v` | R4 `.olean` SHA-256 |
|---|---|---|---|---|
| `Erdos811CertCore` (pure `Init`) | exit 0, **6 m 31 s** (20:02:15 → 20:08:46), recompiled from scratch | 0 bytes | exit 0, **4 m 34 s** (274.5 s) | `8f586f364533306d2cc6c4190ae53230fd6f3ec66ef07a28ba4f0d4469463952` |
| `Erdos811TrigFree` | exit 0, 7.36 s | 0 bytes | exit 0, 4.66 s | `69b1e341c7c804cbb17d3e64e442a7dc8bde541c48b1df525519452886fe5344` |
| `Erdos811Blowup` | exit 0, 1.69 s | 0 bytes | exit 0, 3.47 s | `17a9cf1710a72fe6bd62041a99cc10fdb2f6af522ebde87dac0fe0900765abdf` |
| `Erdos811OddSum` | exit 0, 4.77 s | 0 bytes | exit 0, 3.72 s | `55d4a38e1be8c69739c4c63ca3a4849184956c1f8c725d21a7ba28c85900859` |
| `Erdos811EvenTwoLayer` | exit 0, 18.92 s | 0 bytes | exit 0, 5.19 s | `6998a01cda1624197d014c3642fa2ee092a3aa4b80781b21ed551f9b91a8f42f` |
| `Erdos811FiniteCases` | exit 0, 5.03 s | 0 bytes | exit 0, 4.45 s | `0a668bc01fe2ff9b6bee8c24631e206e7c097d4f338381893bab431050aa1be0` |
| `Erdos811CliquesConjecture` | exit 0, 3.20 s | 0 bytes | exit 0, 4.94 s | `3e06cfeac2dfd06591fdd22aea1d29366a8d7552d30a45cc073b0f51dd7afa25` |


Note: the R4 CertCore `.olean` hash differs from R3's (`c90f2974…`). That is expected for an independent rebuild, and it is irrelevant, because nothing from R3 was reused.

**`lean CheckAxioms.lean`** (exit 0, 2.12 s), verbatim:
```
'Erdos811.erdos_811_variants_cliques_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.exists_balanced_power_family_avoiding_rainbow_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.erdos_811_variants_clemen_wagner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.erdos_811_variants_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.erdos_811_variants_cliques' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.erdos_811_variants_axenovich_clemen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.axenovich_clemen_strengthened' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.not_hasRainbowProperty_k5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.not_hasRainbowProperty_k8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.not_hasRainbowProperty_k9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.not_hasRainbowProperty_odd_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811.not_hasRainbowProperty_even_m_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos811CertCore.k4_cert_ok' depends on axioms: [propext]
'Erdos811CertCore.k5_cert_ok' depends on axioms: [propext]
'Erdos811CertCore.k8_cert_1_ok' depends on axioms: [propext]
'Erdos811CertCore.k9_cert_1_ok' depends on axioms: [propext]
```
There is no `sorryAx` and no `Lean.ofReduceBool`. `leanchecker` was run with `</dev/null`. I did not repeat `--fresh`; R3 reported it passing in 6m14s.

---

## 5. Python Verification & AST Audit — **PASS**

I ran it in place: the script reads `Erdos811CertCore.lean` from `Path(__file__).parent`, so it fails if copied elsewhere. Working directory was `/tmp`, and `-B` was set. No `__pycache__` was created (checked with `find`).

| Run | Flags | exit | stderr | wall | stdout SHA-256 |
|---|---|---|---|---|---|
| 1 | `-I -B` | 0 | 0 B | 0.99 s | `9c340e983bfa13246f6c05f1cee0b8fdb3223edba7e5e13e2f23248bb1e36fe0` |
| 2 | `-I -O -B` | 0 | 0 B | 1.31 s | `9c340e983bfa13246f6c05f1cee0b8fdb3223edba7e5e13e2f23248bb1e36fe0` |
| 3 | `-I -B -W error` | 0 | 0 B | 1.05 s | `9c340e983bfa13246f6c05f1cee0b8fdb3223edba7e5e13e2f23248bb1e36fe0` |

All three are byte-identical (`cmp`). They match `manifest.json → stdout_sha256_3x` and R3's `py_run{1,2,3}.txt`. Python is 3.14.8. All 7 checks print `[PASS]`, followed by `ALL_CHECKS_PASSED`.

**AST audit** (my own script, `work/r4/ast_audit.py`): `Assert` = [] · float/complex constants = [] · `float`/`complex` names = [] · true division `/` or `/=` = [] · imports are only `__future__, fractions, itertools, math, pathlib, re, typing` · no `eval`/`exec`/`compile`/`__import__`/`open` · no `math.sqrt/pi/cos/sin/exp/log`.

**`manifest.json`**: all 13 listed files match on disk in SHA-256, bytes **and** line count; the mismatch count is 0. `manifest.json` itself is (necessarily) unlisted. The declaration counts recomputed from source are 84 theorems, 59 lemmas and 83 defs, exactly the manifest totals.

---

## 6. Prior-Art & Prose Honesty (`README.md`) — **FIX REQUIRED (R4-1)**

Source checked: Axenovich & Clemen, arXiv:2209.13867 v2 (HTML), the abstract and §§1, 3, 4. (erdosproblems.com is not fetchable from here.)

**R4-1 (REQUIRED, factual error).**
- `README.md:5` says the conjecture "previously had no known resolution for any $q \ge 5$ with $q \equiv 0, 1 \pmod 4$".
- `README.md:12` says AC left "every $q \ge 5$ with $q \equiv 0, 1 \pmod 4$ ($q = 5, 8, 9, 12, 13, 16, 17, \dots$) open".
- **Both are wrong.** AC's **Lemma 4.1** says: if $\mathbb{Z}_{q^2-q+1}$ has no perfect difference set of size $q$, then the difference colouring on $K_{q^2-q+1}$ (lifted by Lemma 2.2) shows that $K_q$ fails the property. Combined with **Peluse** (Math. Ann. 2021), this gives **Theorem 1.2**: $|S(N)| = N - (1+o(1))N/\log N$, unconditionally.
- So AC already settled a density-one set of $q$, including many $q \equiv 0,1 \bmod 4$. For example, $q = 13$ ($q-1 = 12$) and $q = 16$ ($q-1 = 15$) are covered through the computational verification of the Prime Power Conjecture that they cite (up to $2\cdot10^9$). AC do not name 13 or 16 explicitly.
- What was actually open before this work: q = 6, 7 (AC: "can be extended to hold for q=6,7 … which we omit", with no proof given), and every $q \equiv 0,1 \pmod 4$ for which a perfect difference set of size q exists. That includes every q with $q-1$ a prime power: q = 5, 8, 9, 12, 17, 20, 24, 28, … (Singer). Beyond the computationally verified range, it also includes any q where the Prime Power Conjecture is unverified.
- *Suggested replacement for line 5:* "…which was previously open for infinitely many $q$, including every $q \equiv 0, 1 \pmod 4$ with $q - 1$ a prime power ($q = 5, 8, 9, 12, 17, \dots$), where the perfect-difference-set construction of Axenovich–Clemen (Lemma 4.1) is unavailable."
- *Suggested addition to Prior art (line 12):* "Axenovich and Clemen also proved (Theorem 1.2, via Lemma 4.1 and Peluse's theorem) that the property fails for all but $(1+o(1))N/\log N$ values $q \le N$: whenever $\mathbb{Z}_{q^2-q+1}$ has no perfect difference set of size $q$. This route necessarily fails when $q-1$ is a prime power (Singer)."
- *Line 14 ("closes the remaining even-m half"):* rephrase as "closes every remaining case, in particular all $q \equiv 0, 1 \pmod 4$, uniformly". It is also worth noting that the two-layer base order $N = 2m+1 = q^2 - q + 1$ coincides with the order used in AC's Lemma 4.1, but with a different colouring that works even when perfect difference sets exist.

**R4-2 (minor).** `README.md:12`, "noting $q = 6, 7$ under additional analysis", should say explicitly that AC *state without proof* that Theorem 1.4 extends to q = 6, 7. The study's uniform odd-m proof is therefore the first written proof for q = 6, 7. That is a legitimate contribution, so claim it precisely.

**R4-3 (minor).** `README.md:14`: "verbatim proofs of all four clique theorems". FC has **five** solved/open variants (`clemen_wagner`, `k4`, `axenovich_clemen`, `cliques`, `cliques_conjecture`), and the study proves all five. Say "all five `erdos_811.variants.*` statements".

**R4-4 (minor).** `README.md:40`: the q = 9 description mentions only the unit subgroup. Layer-swap and translation are used there too (as in q = 8); see `twoLayer_noRainbow_of_rep_certs`.

**R4-5 (cosmetic).** `Erdos811FiniteCases.lean:727` says "first known construction". I found no earlier balanced 10-colouring of $K_{21}$ without a rainbow $K_5$, and AC's Lemma 4.1 provably cannot give one, because $\{0,1,4,14,16\}$ is a perfect difference set in $\mathbb{Z}_{21}$ (checked: its 20 nonzero differences are exactly $1,\dots,20$). Suggest "to our knowledge, the first". `:743` ("resolves the smallest open case") is accurate.

**Verified accurate:**
- Clemen–Wagner (EJC 30 (2023) P3.17): a balanced 6-colouring of $K_{13^k}$ with no rainbow $K_4$. ✔
- AC Theorem 1.4 ($q \ge 10$, $q \equiv 2,3 \bmod 4$) ✔
- AC Theorem 3.3 ($\lfloor\sqrt\ell + 7/2\rfloor$) ✔
- The strengthened threshold $\ell \le p^2 - 3p$ is formally proved, and the FC Theorem 3.3 statement is derived from it ✔
- The q = 8, 9 orbit-reduction and node-count claims match the source and the Python replay ✔
- The trig-free Fourier description matches `TrigFree.lean` ✔

---

## 7. Git Hygiene & Leak Audit — **PASS**

- `git status`: on branch `feat/erdos-811-rainbow-cliques-conjecture`, nothing to commit, working tree clean.
- `git log -1 --format=fuller`: commit `522c37ee829e5e568e513f28d4a85ef90573f63f`. Author **and** committer are both `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, 2026-12-19 19:59:47 −0600. Message: "Resolve Erdős Problem #811 (Axenovich–Clemen rainbow cliques conjecture)". There is no trailer, no `Co-Authored-By`, and no "Generated with".
- Parent `52fb2fc` equals `origin/main`, which equals the live remote `main` (`git ls-remote`; no fetch was performed). The base is current.
- **Nothing is pushed.** The branch has no upstream, and `git ls-remote origin 'refs/heads/feat/erdos-811*'` returns nothing.
- The commit touches exactly 14 files, all inside `studies/erdos-811-rainbow-cliques-conjecture/` (5,623 insertions). There are no `.olean`, `.ilean`, `.lake` or `__pycache__` files on disk or in the commit.
- **Leak scan** (case-insensitive) over every file in the study dir, for personal paths, the user/host name, `expedition`/`scratch`/`pingpong`/`pp2`/`lpi*`, all vendor, model and CLI names, `Co-Authored`, `Generated with`, the private e-mail domain, `AUDIT-n`, `Round n`, `prompt`, and word-boundary `R1`–`R9`/`agent`/`model`: **0 real hits**. The only match was `testBit_fullMask`, whose "fu**llM**ask" triggered an `llm` substring.
- **Overlap check**: `gh pr list -R Foundation-0/math0 --search 811/rainbow` finds only the merged PR #17, which is unrelated. `origin/main` has no `erdos-811` study and no Axenovich references. There is nothing to disclose.

---

## Findings Summary (for Round 4 fixes)

| ID | Severity | File:line | Issue | Fix |
|---|---|---|---|---|
| R4-1 | **Required (prose)** | `README.md:5`, `:12`, `:14` | Overstates what was open: omits AC Thm 1.2 / Lemma 4.1 (density-one coverage, including q = 13, 16) | Replace with the corrected wording in §6 and cite Peluse 2021 |
| R4-2 | Minor | `README.md:12` | q = 6, 7: AC claim it without proof | Say so; claim the first written proof |
| R4-3 | Minor | `README.md:14` | "four" should be "five" variant statements | Edit |
| R4-4 | Minor | `README.md:40` | q = 9 symmetry description incomplete | Mention swap and translation |
| R4-5 | Cosmetic | `Erdos811FiniteCases.lean:727` | "first known construction" | "to our knowledge, the first" |
| N-1 | Info | `verify_erdos811.py:326` | Resolves its inputs relative to its own location; fails if copied out of the study dir | Optional: document it |
| N-2 | Info | — | R4 `.olean` hashes differ from R3's (independent rebuild) | None |

None of the findings touches a `.lean` proof term. R4-5 is a docstring. After the README edits, `manifest.json` must be regenerated: the README hash and byte/line counts will change, and also the FiniteCases hash if R4-5 is applied. The commit should then be amended, with the same author identity and no trailers.

## Reproduction
```bash
source scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/r4/env.sh   # sets ELAN_TOOLCHAIN, LEAN_PATH=$R4/build:$BASE_LP
cd $R4/src && for M in Erdos811CertCore Erdos811TrigFree Erdos811Blowup Erdos811OddSum \
  Erdos811EvenTwoLayer Erdos811FiniteCases Erdos811CliquesConjecture; do
  lean -DwarningAsError=true -o $R4/build/$M.olean $M.lean; done
lean CheckAxioms.lean
cd $R4/build && leanchecker -v Erdos811CertCore </dev/null && leanchecker -v Erdos811CliquesConjecture </dev/null
cd $R4 && lean -DwarningAsError=true SanityAudit.lean   # exit 0
lean Mutation.lean                                     # expected exit 1 (2 type mismatches)
```
