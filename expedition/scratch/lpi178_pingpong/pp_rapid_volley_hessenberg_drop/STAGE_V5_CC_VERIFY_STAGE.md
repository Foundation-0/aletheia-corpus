# Stage V5 — Independent Verification & Clean Staging

- **Date (UTC):** 2026-12-20 | **Role:** independent verifier and stager
- **Lean replay:** Pure-`Init` Lean 4.36.0, `-DwarningAsError=true`; `HessenbergBasic`, `HessenbergDet`, `WindowBounds`, `CheckAxioms` all build.
- **Kernel replay:** `leanchecker -v` and `leanchecker -v --fresh` exit 0 for all three modules; axioms `[propext, Classical.choice, Quot.sound]` only; 0 `sorry`/custom `axiom`/`native_decide`.
- **Independent verifier:** `scripts/verify_independent.py` (zero shared code; Bareiss determinants, adjugate coefficient bound, exact `Fraction` Sturm/Bernstein, exhaustive torus search): **11,371 checks PASS**.
- **R4 parity:** `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical stdout SHA-256 `a11974cc62f6547345bb72fb6644c35c642c833189a8397d548a7c482a2e73b8`; 0 floats, 0 bare asserts.
- **Staging repo:** shallow clone of `Foundation-0/math0` on branch `feat/hessenberg-exponent-split-and-torus-drop`.
- **Staged study:** `studies/hessenberg-exponent-split-and-torus-drop/` — 4 Lean modules (47 theorems), independent verifier, audit script, README, receipt, 4 logs; 15 files, 0 `.olean`, 0 leaks.
- **Local commit:** `cfa7b684d88e8022cd13ba30724819fdcc49811a`, Author/Committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`; **not pushed**.
- **Deliverables:** `PR_BODY.md`, `COMBO_SCORECARD.json`, `STAGE_V5_CC_VERIFY_STAGE.md` in workdir.
- **Scope note:** Lean proves 47 component lemmas and defines `latticeGoals`/`torusGoals`; full conjunction proofs, the general Sturm rule, and the all-parameter torus drop remain paper proofs checked computationally, not yet end-to-end in Lean.
