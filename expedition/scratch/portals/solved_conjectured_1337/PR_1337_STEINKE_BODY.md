Closes #2664

Tightens the constant in the existing Lean 4 proof of the Steinke–Zakynthinou proper threshold CMI theorem (`lean/Conjectures/SteinkeZakynthinou.lean`) from `300` nats (`600` bits) to `383/100` nats (`6` bits), without modifying the learner, pool measure, empirical loss, or CMI definitions.

Because the slack in the previous proof came from the per-draw charge accounting rather than from the construction itself, keeping `shiftedTreeLearner`, `poolMeasure`, `empiricalLoss`, `cmi`, and `sourceEmpiricalLoss` byte-identical lets the sharper bound sit directly on the existing formalisation while retaining the earlier `146`/`300`/`600` endpoints as corollaries.

### What changed

- **Pool-charge collapse (`146` → `log 2 + 1323/4096 < 144579/139264`):** Tightened the internal `drawCharge` coefficient from `1/n` to `147/(32768 n)` by pairing geometric Cauchy–Schwarz (factor `7`), leaf-difference cancellation (`3`), level node count (`4n / 2^j`), transport (`4/3`), and the rank-moment bound (`2`), while keeping `auxInfo_le_poolCharge` tied directly to the unchanged `channelInfo (auxMass ...)`.
  - `integral_poolCharge_le_sharp`: `∫ T, poolCharge T ∂poolMeasure n D ≤ log 2 + 1323/4096`
  - `integral_poolCharge_le_certified`: `∫ T, poolCharge T ∂poolMeasure n D < 144579/139264`
- **End-to-end CMI tightening (`300` → `383/100` nats, `600` → `6` bits):**
  - `shiftedTreeLearner_cmi_le_template`: `(shiftedTreeLearner hn).cmi D ≤ 3 log 2 + log 3 + 1323/2048`
  - `shiftedTreeLearner_cmi_le_sharp`: `(shiftedTreeLearner hn).cmi D ≤ 383/100`
  - `shiftedTreeLearner_cmi_bits_le_sharp`: `(shiftedTreeLearner hn).cmi D / log 2 ≤ 6`
  - `properThresholdTheorem_source_sharp`: same learner `a`, `∫⁻ T, a.poolKL T ∂poolMeasure n D ≤ 383/100` with the same `512/√n` excess-risk guarantee.
- **Backwards compatibility & docs:** `integral_poolCharge_le` (`≤ 146`), `shiftedTreeLearner_cmi_le` (`≤ 300`), `shiftedTreeLearner_cmi_bits_le` (`≤ 600`), and `properThresholdTheorem_source` (`≤ 300`) remain in place as corollaries; updated the Steinke–Zakynthinou notes in `results/steinke-zakynthinou-thresholds/` to document the sharper constant while keeping the efficiency and determinism arguments clearly marked as written proofs.

### Local verification

- `lake build Conjectures.SteinkeZakynthinou` (Lean `v4.35.0`): exit 0, 0 warnings, 0 `sorry`/custom axioms/`native_decide`/`set_option`.
- `#print axioms` across all sharpened endpoints and changed public lemmas (33 declarations): `[propext, Classical.choice, Quot.sound]` only.
- `lake env python3 ../scripts/replay_lean.py --root Conjectures.SteinkeZakynthinou`: exit 0 across the full 42-module local import closure.
- Repo checks: `check_readme_verification.py`, `check_lean_docs.py`, `check_github_math.py --changed-since origin/main`, `test_build_site.py`, `build_site.py` + `check_site.py _site` (3,997 pages), `scripts/test_*.py` (213 tests), and threshold `verify.py` / `verify_efficiency.py` / `verify_deterministic.py` all exit 0. (Full multi-conjecture `verify_lean.sh` is left to CI.)
