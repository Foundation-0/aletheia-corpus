T3_VERDICT=SOUND_GENUINE
2026-12-20 · Foundation-0/math0#291 @ cd2afeb94a6dcb611016da22cff71effddb48080 · bsd-further @ 1446e4a · LPI-200
**EXACT_MATCH** against formal-conjectures c77fdd4 after unfolding HasAnalyticContinuation. Both pins pass, with 23 Mathlib, 11 Init and 0 custom constants.
**Exact local replay type** (`replay_hw_endpoint.py:42-46`, `strike2_endpoint_type.log:1-6`)
```lean
Endpoint.exists_hasAnalyticContinuation_rat :
  ∀ (hm : XL.Modularity) (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```
**PR export** `Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat` has the same type with the hm binder removed (`HasseWeilRat.lean:71-76`).
The replay assumes modularity explicitly. The PR supplies all nine classes internally. Only ellipticity remains on E.
```text
'Endpoint.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Endpoint.exists_hasAnalyticContinuation_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.coeff_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Endpoint.atlas_tune' depends on axioms: [propext, Classical.choice, Quot.sound]
'Endpoint.continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The last line is CI (`strike2_ci_hw.log:1800`). The preceding six are the independent replay.
**Proof** LT/Might.lean:21-36 → XL/CommonFinal.lean:15-20 → XL/Assembly.lean:41-89 → XL/EC/Endgame.lean:158-178 → LT/Coda.lean:9-11 (closed modularity).
XL/Classic/Cadence.lean:67-89,160-165 → Energy/Analytic.lean:196-220 and BSD/AtlasEuler.lean:78-89 → HasseWeilRat.lean:46-76.
Mathlib LFunction.lean:43-58,79-85 supplies genuine point counts and all bad factors. No vacuity found. Continuation only, no exact conductor or weak BSD conclusion.
[HW CI](https://github.com/Foundation-0/math0/actions/runs/50593236401/job/156111536924) PASS 29m46s at 07:20:41Z, all 1,405 modules matched. All five checks passed. Full local rebuild unverified.
**3× R4 stdout SHA-256** (IB, IOB, IBW identical, rerun matched) `87264344f452b2d27baf6f0dce390bf97de12268c2c3d3e481c3edffb16a0dad`
**audit_hw_t3_fidelity.py SHA-256** `e99585741e3e0d2229af71734bf4cf498058b19706365cfcfd08fb4b5d5fb0cb`
[Full report and source map](STRIKE2_HW_T3_FIDELITY_AUDIT.md) · [SOP-27](SOP27_WHY_PEEL_PR291_HW.md)
