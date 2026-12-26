# MGPAI22 Math Portal — Domain-Stripped Excavation & Cross-Pollination Audit

Scope: read-only scan of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal` (branch `main`, HEAD 92e9a43). 22 results across 3 projects. All findings below are stated in bare-operator form.

## 1. Inventory

| Project | Results | Lean files | Stack |
| --- | --- | --- | --- |
| odd-polygon-hulls | 1 | 15 | Lean 4 v4.36.0 + Mathlib `fc4f59e...`, LaTeX, Python |
| groemer-disks | 1 (8-part series) | 88 | Lean 4 v4.36.0 + same Mathlib, LaTeX, Python |
| math-sprint | 14 + 5 disk supplements | 82 | Lean 4 v4.36.0 + same Mathlib, LaTeX, Python + one C++ (`gori-seven/checks/boundaries.cpp`, `gale.cpp`) |

Total: **185 .lean files**, one pinned toolchain (`leanprover/lean4:v4.36.0`) and one Mathlib revision repo-wide.

**Hygiene scan:** zero hits for `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, or user-declared `axiom` in any .lean file (the only grep hits were the word "admits" inside doc comments). Axiom audits in each `Audit.lean` list only `propext`, `Classical.choice`, `Quot.sound`. Float usage is confined to explicitly-labeled stress/test scripts (`gori-*/checks/paths.py`, `groemer-disks/checks/{layers,notches,packing}.py`, `critical/checks/discovery.py` uses numpy); the exact proofs use unbounded integers / rationals (`missing-119/checks/examples.py`, `gori-six/checks/{geometry,certificate}.py`, `groemer-disks/recover.py` with `parse_float=Q`).

**Open problems / conjectures addressed (all unrefereed drafts):** Kurz arXiv:2612.18485v1 Part II §II.6 Conjectures 1–3 (polycube volume spectrum, incl. prime gap 119 = 7·17·… reduced to primality of 61, 31, 41); Böröczky–Ruzsa Conjecture 1.4 (Groemer disk hulls, proposed all-size proof, attainment via Dickson 1927 up to 10^6 centres); Gori 2007 Conjecture 1.9 cases n = d+2, d=3 n=6, d∈{3,4} n=7; Schürmann Problem 2 / Conjecture 10 for disk perimeters n = 6..10; Kurz §II.11 problem 5 (hexagon ↔ binary quadratic forms). Explicitly open leftovers noted in PROGRESS.md: general extremizers at arbitrary disk radii above R = (1+√3)/2, the first competing branch above R at exceptional sizes, m = 11/13 clauses of Kurz Conj. 1–2, simultaneous-prime infinitude for the 119 obstruction.

## 2. Deep-focus targets

### Target A — hexagon-forms (math-sprint/results/hexagon-forms)
- Bare operator: bijection between lattice-hexagon classes X_e(D)/G and proper classes of positive integral binary quadratic forms of discriminant −D; fiber size 12/|Aut|, gcd(A,B,C) preserved. Seed exists iff D > 0, D ≡ 0 or 3 (mod 4), 9 ∤ D, and D is represented by the diagonal ternary form x² + 3y² + 3z² (Dickson).
- Formal core: `lean/HexagonForms.lean:47 bijection`, `:58 identity` (weight D · |All D| = 6 · hurwitz F, over ℚ). Exact ℤ/ℚ arithmetic throughout; `checks/roundtrip.py` + `hexagon.py` are exact-integer.
- Gaps/extension surface: Lean does NOT prove Dickson's representation theorem, does not construct the finite class list, and the geometric interpretation (area/discriminant formula of the hexagon) is paper-only. Missing: a Pure-Init proof of the representation hypothesis for a concrete D, or a higher-genus / higher-dimension analog. Bridge to our quadratic-form & lattice operators is direct: the discriminant −D ↔ Gram-determinant operator is the same object.

### Target B — groemer-disks (groemer-disks/ + math-sprint 8-part series + disk-perimeters)
- Bare operator: discrete angular-defect / isoperimetric barrier — hull perimeter lower bound for centres at mutual distance ≥ 2, equality iff Groemer packing (Wegner 1986 at ordinary sizes; new content at exceptional sizes K = L+1). Proposed minimum for 121 unit disks: 74 + 203√3 + π. Sharp universal radius endpoint R = (1+√3)/2 in `results/groemer-disks/critical/` (Supplement IV); above R the first competing branch is open.
- Lean proves the all-size lower bound + rigidity over ℝ and attainment through 10^6 centres; Steiner formula (objective = hull area) is outside Lean.
- Gaps: exact ℚ(√3) algebraic certificates for the exceptional-size transition; Lean certification of the critical/ Supplement III one-step exclusion at ρ = R; disk-perimeters (n = 6..10) has only angular-inequality Lean, long-edge estimates on paper.

### Target C — missing-119 + polycube spectrum (polycube-volumes, upper-spectrum, from-twenty, small-spectrum, perfect-polycubes)
- Bare operator: polycube volume-spectrum obstruction — 119 unattainable as convex-hull volume for face-connected polycubes (excess m = 16 = 6(vol − 119)); exceptional n ≥ 12 are ≥ 119 and ≡ 23 (mod 24). 49 exceptional sizes for 12 ≤ n ≤ 100,000 (exact Python, unbounded ints).
- Formal core: `lean/MissingVolume.lean` — `missing_sides`, `side_variation`, `exceptional_bounds`, `first_exception`, `parameter_iff`, `five_missing`. Continuous/geometric estimates and end-to-end classification remain paper-only.
- Gaps: no Lean proof of the geometric reduction (saturation, mixed-area integration between integer heights); sibling gaps (small-spectrum m = 19 at 69 cubes, upper-spectrum top band) share the same uncertified continuous steps; open m = 11, 13 clauses. All prime tests are exact-ℤ — prime for Pure-Init certification.

### Target D — gori-two / gori-six / gori-seven
- Bare operator: max convex-hull volume of connected unit segments = Gram/Pfaffian/Cayley–Menger determinant extremization. gori-six: comass bound in 5 scalar normal coordinates via Pfaffian of a skew 6×6 form (Q twice unweighted), exact integer certificate (`checks/certificate.py`, base-8 exponent encoding), 1,657 checked classes. gori-seven: 3D/4D, squared-norm corrections, principal-sine estimate with √3 factor (`lean/GoriSeven.lean GoriSeven.plane`), C++ boundary enumeration (`boundaries.cpp`, `gale.cpp`) not in Lean.
- Convergence with our spherical Gram / Cayley–Menger operators is exact: volume² = det Gram / (d!)². Gaps: Lean covers only scalar sign/Pfaffian implications, not the geometric model, enumeration, or code-to-geometry link; `checks/paths.py` is float-only and explicitly non-load-bearing.

## 3. Top 5 ranked contribution menu (EV × concreteness)

1. **Pure-Init Lean 4 certificate for the missing-119 arithmetic core extension** — extend `math-sprint/results/missing-119/lean/MissingVolume.lean` (or a sibling file) to close the m = 11 and m = 13 clauses of Kurz Conj. 1–2 noted open in `math-sprint/PROGRESS.md`. Operator: exact-ℤ layer/variation bounds. Kill gate: `lake build` green + axiom audit limited to propext/Classical.choice/Quot.sound, with the new clause stated as a top-level theorem.
2. **Exact ℚ(√3) Lean certificate for the Groemer exceptional-size equality case** — formalize the K = L+1 equality/rigidity branch in `groemer-disks/results/groemer-disks/lean/GroemerDisks/` over ℚ(√3) instead of ℝ-with-external-facts. Kill gate: verifier `python3 -B verify.py all --result groemer-disks` exit 0 with the new declaration in `Audit.lean`'s checked list.
3. **Lean proof of Dickson's diagonal representation lemma for the hexagon seed** — close the stated gap "Lean does not prove Dickson's theorem" in `hexagon-forms/REVIEW.md` (`lean/HexagonForms.lean:24 seed` currently takes `∃ x y z, x²+3y²+3z²=D` as hypothesis). Operator: ternary quadratic form representation, exact-ℤ. Kill gate: `HexagonForms.seed` restated without the `diag` hypothesis builds under v4.36.0.
4. **Formalize the gori-six Pfaffian volume identity** — promote the paper-only Pfaffian expansion / normal-coordinate maximum (`math-sprint/results/gori-six/`) into Lean as vol² = Pf(Q)²/(6!)² over exact ℚ, bridging to Cayley–Menger. Kill gate: new theorem in `GoriSix.lean` audited with the standard three axioms only.
5. **Certify the disk-perimeters n = 6..10 long-edge estimates** — `math-sprint/results/disk-perimeters/` currently leaves long-edge estimates on paper; port them as exact-ℚ(√3) inequalities mirroring the groemer-disks angular-defect operator. Kill gate: declarations added to that result's `Audit.lean`, root `verification.json` regenerated, exit 0.

## 4. Notes
- No bugs or boundary edge cases found in the read-only pass; the repo's own December 2026 six-pass review already fixed a wrong constant in the sprint disk paper.
- Repo AGENTS.md mandates: no sorry/axiom/native_decide, per-project independent builds, regenerated SHA256SUMS + verification records after any change — any contribution must comply.
