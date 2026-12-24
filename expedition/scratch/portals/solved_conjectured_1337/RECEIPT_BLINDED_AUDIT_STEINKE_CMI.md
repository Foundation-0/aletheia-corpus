# Blinded Independent Audit — Steinke–Zakynthinou Threshold CMI
VERDICT=FAIL
Staged PR: `scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo` branch `feat/threshold-cmi-private-tag-sharpening-and-kl-walls` @ `f6d4ec136e9607df4e4f851e8702b29c8fa06989`.

## Mathematical audit (vs original `results/steinke-zakynthinou-thresholds/PROOF.md`)
1. **Tight CS — SOUND.** For $r=2^{1/4}$, $\frac{(\sum_{j=0}^k r^j)^2}{\sum_{j=0}^k r^{2j}}=\frac{r+1}{r-1}\frac{r^{k+1}-1}{r^{k+1}+1}<\frac{r+1}{r-1}$; no dropped factor or bad reindexing.
2. **Leaf-cost 3 — SOUND.** Aligned union-cycle positions differ by $\le2$ in loss, plus absent-observation $0/1$ loss difference $\le1$; minima preserve bound, so $|\lambda_0-\lambda_1|\le2\cdot3/\sigma_j=6/\sigma_j$ (was $8/\sigma_j$).
3. **Node charge 4 — SOUND.** With $M=2(n+1)$, $s=2^j<M$, $n\ge1$: $\lceil M/s\rceil s/n\le4$ (checked cases; equality at $n=1$ and $n=8,s=16$); enters (14) as $2\cdot4(1+t)=8(1+t)$ vs $16(1+e)$.
4. **Transport $\exp(D_0)$ — SOUND.** $D_0=6\sqrt2/(128\eta)\,n^{-1/4}\le6\sqrt2/(128\eta)<15/32$; $e^{D_0}\le1/(1-D_0)\le32/17<e$. No missing factor.
5. **Method floor $\ge3.00$ — FLAWED.** Directions reversed: (P5)/(P6) prove upper bounds $I(Q,K;S\mid T)\le2I+2\ln(1+\sqrt2)$, not lower bounds; $H(K\mid Q,T)=0$ when $Q$ is always closed ($K=1$), and the trivial constant proper learner has CMI $=0<3$ (no accuracy hypothesis in claim). Lean/Python only check rational identity $2(2/3)+2(5/6)=3$, with no witness/distribution proof. Fix: state only arithmetic $2\ln2+2\ln(1+\sqrt2)\ge3$ for the expression, not a proper_CMI floor; delete "tightness barrier" claim unless explicit D/witness lower bound is proved.

## Constants
Confirmed sharpest valid certified upper bounds: improper $C_I<144579/139264\approx1.038165$ nats; proper $<1952085/487424\approx4.004901$ nats (steps 1–4). Exact-constant evaluation of same formula: $C_I\approx0.911614$, proper $\approx3.585975$ nats (not certified by staged rational enclosures).

## Lean / verification audit
- `lake build --wfail`: RC=0, 0 warnings, toolchain lean4 v4.36.0.
- `leanchecker --fresh`: RC=0 for all 4 modules (`ExactKLBudget`, `PrivateTagSharpening`, `TightnessBarrier`, `ThresholdCMI`).
- `#print axioms`: all 37 theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/custom axioms/`native_decide`.
- **Depth/scope honesty:** all 37 theorems are `rw [Rat.lt_iff]; decide` rational evaluations; zero structural CMI/learner/KL/entropy/tightness lemmas; some vacuous (`9≤9`, `21≤21`); no proof that `mkRat` literals bound transcendental $\ln2,e,\sqrt2,\ln(1+\sqrt2)$; Python only checks rational identities, not integrals/series. README/docstrings overstate ("formalization of exact constant budget", "tightness barriers", "certified by companion Python verifier").
- 3× R4 (`python3 -I -B` / `-I -O -B` / `-I -B -W error`, with `PYTHONDONTWRITEBYTECODE=1`): all RC=0, 53/53 PASS, stdout SHA-256 `411be55d06b4c2d6ccc647cd642862058d942b7bf52c480e6bd02ac1c9f0db59`. 0 bare asserts; arithmetic is `Fraction`-only, though 3 `float(ratio)` calls exist in failure-message paths (lines 320/325/335).

## Hygiene / provenance / upstream
- **Leak scan:** `RG_EXIT=0` (FAIL vs required `1`): `SOP-27` at `README.md:19` and `ThresholdCMI/PrivateTagSharpening.lean:61`; no `/home/`, `Co-Authored-By`, `sorry`, `admit`, `axiom `, `native_decide`, `LPI-`, `EXP-`.
- Author and committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (matches).
- `SteinkeZakynthinou.lean:81`: cannot be directly tightened to the sharpened constant from this PR—the study is standalone pure-`Init` rational arithmetic with no import/connection to `shiftedTreeLearner`; upstream proof has fixed 73/146/300 charges. Only trivial local numeric tightening (e.g. 300→299 using existing `Real.log_le_self`) is immediate; reaching $<4.01$ proper would require porting the analysis into Mathlib-level Lean proof modules.
- Conclusion: core sharpening steps (1)–(4) are mathematically sound, but item (5) is a false/unproved CMI floor, Lean scope is overstated, and leak scan fails → **FAIL**.
