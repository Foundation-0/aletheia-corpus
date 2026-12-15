# Palomar Registry Submission #8 — bala-supercongruence-classification

**Status:** `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/math0` on branch `palomar/bala-supercongruence` (no new repository)
**Commit:** `f55fbf8d4c2cd93f4724a813d6d72b15fc226551`
**Project directory:** `results/bala-supercongruence-classification`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/math0` |
| Commit | `f55fbf8d4c2cd93f4724a813d6d72b15fc226551` |
| Comparator configuration | `results/bala-supercongruence-classification/comparator.json` |
| Project directory | `results/bala-supercongruence-classification` |
| Formalization metadata | `results/bala-supercongruence-classification/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies) formalisation of the universal rational and integer classification of the Bala supercongruence tower and the exact finite-depth locus at the prime 5. For positive step s, reduced rational base c, every signed integer m, every prime p >= 5, and all n,r >= 1, the cross-multiplied tower holds exactly at c = 0 or, when s is 1 or 2, at c = -4, and the integer classification is the denominator-one counterpart. At p = 5 the formalisation additionally classifies finite-depth rational inputs and coherent 5-adic residues: integrality of the rational input is forced, and the locus is the zero ball of radius 5^(R+2) together with the ball around -4 exactly for s <= 2. The 5-adic input is a direct coherent-residue presentation A/5^e normalised to a unit numerator, not a library field isomorphism for Q_5; no local classification at other primes and no all-depth CM/ASD recurrence is formalised, and these boundaries are stated explicitly. Solution-side proofs contain zero sorry and zero native_decide; the audited implementation uses no project-specific axioms and at most propext.
```

---
Reference outside the Notes box (do not paste): Universal Rational & Integer Bala Supercongruence Classification + Exact p=5 Q_5-Locus. 274 audited theorems; Apache-2.0; permitted_axioms `["propext"]`; comparator PASS (RC=0, `lc-Bala.out` 0 errors); aletheia audit-check PASS (0 leaks, 0 host paths).
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49537695145 (fix commit `f55fbf8d4c2cd93f4724a813d6d72b15fc226551`; prior run 49534385079 failed on 376 legacy non-module .lean headers, removed).
