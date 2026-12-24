# Palomar Registry Submission #2 — barba-dyadic

**Status:** `SUBMITTED`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/ground0` on branch `palomar/barba-dyadic` (no new repository)
**Commit:** `43484bf55bd1fd1a97160deeca0ad169d29e5027`
**Project directory:** `theorems/barba-completion-dyadic-extremal`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/ground0` |
| Commit | `43484bf55bd1fd1a97160deeca0ad169d29e5027` |
| Comparator configuration | `theorems/barba-completion-dyadic-extremal/comparator.json` |
| Project directory | `theorems/barba-completion-dyadic-extremal` |
| Formalization metadata | `theorems/barba-completion-dyadic-extremal/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms) formalisation of Barba completion, parity, column-Gram and score rigidity, exact two-sign uniqueness, the odd-square obstruction 2n + 1 = r^2, the dyadic extremal law M(2^t) = 2^t for all t >= 3, boundary sharpness at n = 4, and a general conference-matrix and affine-plane realisation family instantiated at n in {12, 24, 112, 264, 760}. All proofs live in exact Nat/Int matrix arithmetic. Barba's 1933 real determinant maximality over R, the bijection to self-complementary binary codes, rational Krawtchouk LP comparisons, and extended Paley witnesses beyond the five Lean-proved cases sit outside Lean and are stated explicitly. At n = 4 the formalisation proves M(4) = 8 and exhibits a non-completable 5 x 4 packed frame despite HasBarba 4.
```

---
Reference outside the Notes box (do not paste): Barba Completion, Rigidity, and the Dyadic Extremal Law M(2^t) = 2^t. 17 audited theorems; Apache-2.0; literal [] axioms used (comparator permitted_axioms ["propext"] for Lean Init primitives).
- Palomar preflight: https://github.com/Foundation-0/ground0/actions/runs/49489735074
- Self-contained CI: https://github.com/Foundation-0/ground0/actions/runs/49489734418
