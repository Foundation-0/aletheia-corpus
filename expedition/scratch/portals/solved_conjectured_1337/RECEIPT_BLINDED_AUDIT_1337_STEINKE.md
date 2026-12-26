# Blinded Cross-Family Adversarial Audit — Steinke–Zakynthinou CMI Tightening (bc3477c8)

VERDICT=PASS

Target: `pr_1337_steinke_cmi/repo` @ `bc3477c85fe4dc856686d4db711022be8757de86` vs base `3794f408cb58f35ddc2767a5c7a2f2fc6562272e` (branch `feat/sharpen-steinke-zakynthinou-cmi-constant`). Read-only; no edits/push/GitHub touched.

1. Diff read in full (18 files, +266/−137). Every modified Lean file inspected.
2. Protected objects BYTE-IDENTICAL to base: `shiftedTreeLearner` (Learner.lean), `poolMeasure` (Pool.lean), `empiricalLoss`+`cmi` (Statement.lean), `sourceEmpiricalLoss` (SourceClass.lean); also `auxMass` (Auxiliary.lean), `channelInfo` (Channel.lean) unchanged.
3. ZERO weakened hypotheses — all new/old theorem signatures identical in binders to upstream.
4. Backwards compat intact: `integral_poolCharge_le` (≤146), `shiftedTreeLearner_cmi_le` (≤300), `shiftedTreeLearner_cmi_bits_le` (≤600), `properThresholdTheorem_source` (≤300) all present and re-proved as corollaries.
5. Arithmetic verified (numeric + Mathlib d9 lemma bounds): log2+1323/4096 < 144579/139264 (1.0161<1.0382); 3log2+log3+1323/2048 ≤ 383/100 (3.8240≤3.83); (383/100)/log2 ≤ 6 (5.526≤6).
6. `git status --short` clean. `lake build Conjectures.SteinkeZakynthinou` RC=0, 0 warnings, 0 sorry/axiom/native_decide/set_option in diff.
7. `replay_lean.py --root Conjectures.SteinkeZakynthinou` RC=0 (PASS, 42-module import closure kernel-replayed).
8. `#print axioms` on all 8 named theorems: ONLY `[propext, Classical.choice, Quot.sound]`.
9. `check_readme_verification.py` RC=0 (343 ranks); `check_github_math.py --changed-since origin/main` RC=0 (7 files; pandoc 3.15 + markdown-it-py 4.2.0 installed to run).
10. Hygiene: zero internal IDs (SOP-/LPI-/EXP-/KG-/CS-/AUDIT-), zero /home/<user> paths, zero Co-Authored-By; author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
11. Prose (results/steinke-zakynthinou-thresholds/): honest scope — credits `properThresholdTheorem_source_sharp`, notes original 300-nat kernel-replayed, keeps efficiency/determinism as written proofs.

Note (disclosed, non-blocking): internal proof charge `drawCharge` coefficient tightened `1/n`→`147/(32768n)`, propagating to `ownCharge`/`poolCharge` VALUES (poolCharge def text unchanged). `poolCharge` is not a protected object; `auxInfo_le_poolCharge` ties it to the unchanged `channelInfo(auxMass)`, so this is a genuine coordinated sharpening, not a definitional trick. Final CMI/loss theorems are about unchanged objects.
