# Deep Adversarial Audit & SOP-27 Recursive Why-Peel — Manvir Jaswal's Claimed MLC Proof (`zenodo:25559521`, `25559520`, `25559519` & Companion Preprints)

**Input files ALREADY downloaded & text-extracted on disk:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/PORTAL_MLC_ZENODO.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/SUMMARY_MLC_ZENODO.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/mlc_zenodo/` (all 11 PDFs + 11 extracted `.txt` files + metadata JSONs!)

**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/`

## Mission (Dual Goal: Adversarial Proof Verification + SOP-27 Recursive Why-Peeling)
A domain specialist heard that Manvir Jaswal's 5-paper Zenodo series (`25559521` satellite v3, `25559520` primitive v4, `25559519` nearly-neutral v3, plus the MLC synthesis & explicit-constants supplement) may be a **correct proof of Mandelbrot Local Connectivity (MLC) + zero area of $\partial M$ + quadratic Fatou conjecture**.

Your job is TWO-FOLD (read the actual `.txt` proofs directly — ZERO skimming, ZERO handwaving!):

### Part 1 — Deep Adversarial Audit of the 5 Load-Bearing Lemmas
Inspect the EXACT proof steps in `mlc_zenodo/*.txt` for all 5 sharpest stress-test points (and check the version diffs `v2 -> v3` / `v3 -> v4` to see what the author patched!):
1. **Primitive Mechanism (`25559520` v4, Thm 1.4 & Linear Amplification):**
   - Check the exact proof of the period-independent degree bound $2^8 = 256$ (instead of $2^{8p}$) on pullback components yielding $W(F) \ge c_0 \cdot p \cdot W(\mathcal{R}F) - p$.
   - Is every pullback branching event truly bounded by $2^8$ uniformly over all primitive periods $p$ and all combinatorics? Check for hidden circularity, unstated a priori bounds, or missing boundary/gluing cases!
2. **Satellite Mechanism (`25559521` v3, Ineq (1.1) Loop-Length PLY):**
   - Check how global period $n$ in Pommerenke–Levin–Yoccoz is replaced by local loop length $1 + L$: $|\mu - e(t)| \le \exp(C(1+L)/q) - 1$.
   - Verify whether every step of the harmonic-measure / Poincaré-metric / Yoccoz inequality really drops the $n$-dependence cleanly without smuggling $n$ back into $C$ or $L$!
3. **Sibling-Ray Barrier via Parabolic Implosion (`25559521` v3, Thm 1.3):**
   - Check the large-$L$ confinement $\operatorname{diam} \le C \cdot s_H / \lfloor q^{\theta/2} \rfloor$. Does the parabolic implosion / Lavaurs-map estimate genuinely hold uniformly across unbounded denominators and all satellite sequences (including Cremer/high-type limit cases)?
4. **Nearly Neutral Cycles (`25559519` v3 — nearly doubled from v2!):**
   - Check the claimed period-independent multiplier chart radius extending past the unit circle (answering Belova–Gorbovickis). Why did v2 → v3 nearly double (+1,250 lines)? Did v3 actually close a fatal gap or leave a subtle uniformity/compactness flaw?
5. **Global MLC Assembly (Prop 5.4 — disks at every scale / compactness of $\Sigma$ + Four-Case Exhaustiveness):**
   - Verify whether the 4 cases (finitely renormalizable / infinitely many primitive levels / bounded type DL26 / satellite unbounded denominators) truly partition ALL $c \in M$ without missing hybrid/mixed primitive-satellite towers or Cremer boundary sequences, and audit compactness of $\Sigma$ in Prop 5.4!

For EVERY ONE of the 5 points, give an explicit verdict (`SOUND_AS_WRITTEN` / `MINOR_REPAIRABLE_GAP` / `SERIOUS_GAP_OR_CIRCULARITY` / `UNVERIFIED_EXTERNAL_DEPENDENCY`) with exact file + line/theorem citations from `mlc_zenodo/*.txt`!

### Part 2 — SOP-27 Recursive "Why?" Peeling + T1–T4 False-Bedrock Sieve
Peel **WHY** each of the 3 novel mechanisms works (or hits an obstruction!) down to certified mathematical bedrock:
- **Peel 1:** *Why* does period-independent pullback degree ($2^8$ vs $2^{8p}$) convert exponential decay into linear amplification $W(F) \ge c_0 p W(\mathcal{R}F) - p$? Peel layer-by-layer (Why does the error scale linearly in $p$? Why does $2^8$ hold at all? What is the true topological/conformal invariant forcing $O(1)$ branching?).
- **Peel 2:** *Why* does replacing global period $n$ by local loop length $1 + L$ (paired with parabolic implosion at large $L$) unlock the satellite unbounded-denominator wall that resisted 40 years of PLY inequalities? Peel the exact trade-off duality (small $L$ $\Rightarrow$ sharp PLY; large $L$ $\Rightarrow$ long excursion triggers sibling-ray implosion barrier!).
- **Peel 3:** *Why* did the explicit constants explode to $c_0 = 2^{-2^{262144}}$ and a 32-exponential tower? Apply the **4-Test False-Bedrock Sieve**:
  - **T1** (prototype/sloppy-bound/iterated-covering slack vs genuine barrier),
  - **T2** (basis/metric/modulus-representation swap — e.g. extremal length vs hyperbolic distance vs Teichmüller metric),
  - **T3** (dual/quotient/inversion flip — e.g. dual extremal-length flow / quadratic differential norm vs primal covering degree),
  - **T4** (explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT` open boundary).
- **Future-Back Inversion (`SOP-27` Step 3):** Standing in a world where MLC is cleanly proved with sharp constants (or Lean-formalizable core lemmas), what looks obviously bloated or indirect in Jaswal's 5-paper architecture today, and what is the **cleanest standalone finite-dimensional / exact-$\mathbb{Q}$ / Lean-checkable sub-theorem** we could extract or test first?

## Deliverables (Dual-Layer Style — `LPI-306`!)
Write under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/`:
1. `SOP27_WHY_PEEL_MLC_ASTRA.md`:
   - **Human-first section at top:** Jargon-free, first-principles plain-English explanation of what Jaswal's proof actually does, whether it looks genuinely right or where the real risks sit, and what the Why-Peel reveals!
   - **Detailed Agent / Research Section:** Full 5-lemma adversarial audit with exact quotes/citations from `mlc_zenodo/*.txt`, full layer-by-layer SOP-27 Why-Peel + T1–T4 table, Future-Back Inversion, and exact next verification/formalization targets.
2. `SUMMARY_MLC_WHY_PEEL_ASTRA.md` (`<= 28` lines): Crisp overall verdict on Jaswal's MLC proof (`LIKELY_SOUND` / `NEEDS_SPECIFIC_FIXES` / `CRITICAL_GAP`), 5-lemma table, and bedrock Why-Peel takeaways.
