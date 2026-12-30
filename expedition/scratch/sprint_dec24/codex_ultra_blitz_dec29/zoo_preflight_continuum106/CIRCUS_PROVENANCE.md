# CIRCUS Provenance — Foundation-0/continuum#106

**Gate:** CIRCUS (circularity / non-tautology / claim-vs-evidence) · **Target:** `Foundation-0/continuum#106` @ `277882825fcd1e134c853247ef7ad8d30717d4ad`

## Verdict: AMBER

No circularity detected in the Lean formalization. Claim-vs-evidence separation is honest and explicit. However, no externally independent validation of this pre-flight audit has occurred — this package is self-assembled by the same pipeline that produced the target. Independent Zoo review by `enuminous` is the intended next gate.

## Claim-vs-evidence matrix

| # | Claim | Evidence | Status |
|---|-------|----------|--------|
| C1 | Sharp charged area bound: `(8πJ/A)² ≤ (1+λ−s)(1+λ/3+s)` | Lean theorem `area_bound` + `area_remainder` (EquilibriumResolutionObstructions.lean); smooth equality data | PASS (formalized) |
| C2 | Strengthened entropy budget: `e_T²/2 + e_T⁴/36 ≤ D_0 + Σ(m_t − b_t)` | Lean theorems `quartic_entropy`, `entropy_telescope`, `coarse_entropy`; 3-atom sharpness | PASS (formalized) |
| C3 | Cutoff-dependent contraction: `max(δ,C_N) + L/λ_1(N)` | Lean theorem `contraction_unique`; 16 exact-rational scalar certificates | PASS (formalized + numerical) |
| C4 | Nine counterexamples to universal commutator identification | Lean theorems `twist_violation`, `cubic_obstruction`, `gap_inverse`, etc. | PASS (formalized) |
| C5 | Bounce-4: registered benchmark (0.9,0.1,30) reproduces T1–T7 | `verify_bounce4.py` + `BOUNCE4_RESULTS.json`; worst inter-grid diff 0.0341% | PASS (numerical) |
| C6 | Bounce-4: axial peak shear direction exactly (1,1,−2)/√6 | REPORT.md Theorem 1 (prose proof, not Lean-formalized) | AMBER (prose only) |
| C7 | Bounce-4: vacuum clock reflection is Kasner involution p_i ↦ 2/3−p_i | REPORT.md §1 (prose proof) | AMBER (prose only) |
| C8 | Bounce-4: charged spherical sector has infinitely many clock peaks, r_{k+1} ~ (128/27)^{1/3} E_c r_k³ | REPORT.md (prose proof) | AMBER (prose only) |
| C9 | E_c=100 fourth-bounce crossing for (Q,a)=(0.5,0.5) and (0.2,0.9) | **UNRESOLVED** — angular-momentum drift at endpoints unacceptable; no data interpolated across gap | UNRESOLVED |
| C10 | All-spin emptying theorem | **UNRESOLVED** — explicitly disclaimed in REPORT.md | UNRESOLVED |
| C11 | Proof of fourth peak for the three registered data sets | **UNRESOLVED** — explicitly disclaimed in REPORT.md | UNRESOLVED |

## Lean formalization integrity (anti-circularity)

- **33 theorems**, Lean `v4.37.1`, single `import Init` (Mathlib-free).
- **Zero** `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`.
- `ProofDependencies.tsv`: 31 theorems depend only on `[propext, Classical.choice, Quot.sound]`; 2 theorems (`refinement`, `nonexpansive_budget`) have empty dependency lists.
- No project-local axioms. No imported theorems outside `Init`.
- Axiom allowlist matches Zoo standard: `propext`, `Classical.choice`, `Quot.sound` only.

## Independent verification (exact-rational Python)

| Verifier | Trials | Mutations | Result |
|----------|--------|-----------|--------|
| `verify_equilibrium_obstructions_exact.py` | 162 four-step + 16 scalar rows + 17 rational latitudes | 519 (349 pinned + 170 controls) | 519/519 rejected |
| `verify_bounce4.py` | Replays all `BOUNCE4_RESULTS.json` checks | 228 negative controls | 228/228 killed |
| `run_r4.py` (main) | 3 interpreter profiles (`-I -B`, `-I -O -B`, `-I -B -W error`) | — | 3/3 byte-identical stdout |
| `amin_attack/run_r4.py` | Independent attack on A_min formula | — | separate R4.txt pinned |

## Non-tautology checks

- The Lean theorems are **conditional**: they take curvature bounds, order structures, and field axioms as hypotheses. They do not assert physical truth unconditionally.
- The Python verifiers use **exact rational arithmetic** (`Fraction`), not floating point, for the 519-mutation suite. The bounce4 solver uses floating point and explicitly disclaims global convergence.
- Mutation suites are **negative controls**: they confirm the verifier detects perturbations. They are not evidence for the physical claims themselves.
- `SHA256SUMS` covers all tracked files; fresh-clone verification possible via `sha256sum -c SHA256SUMS`.

## Unresolved obligations preserved (SALMON / TURTLE gates)

1. **E_c=100 fourth-bounce numerical barrier** — angular-momentum drift at endpoints exceeds acceptable tolerance for (Q,a)=(0.5,0.5) and (0.2,0.9). Reached only 2−10⁻³⁰ and 2−10⁻²⁶ respectively (pre-crossing diagnostics). No data pasted across the missing interval.
2. **No all-spin emptying theorem** — the rotating equations contain additional spatial fluxes; only the charged spherical sector admits the infinite-peaks proof.
3. **No fourth-peak proof for registered data sets** — the three registered (Q,a,E_c) configurations lack a proof of crossing phase 3.
4. **Prose-only theorems** (C6–C8) — axial peak direction, Kasner involution, and spherical infinite-peaks are proven in REPORT.md prose but not formalized in Lean.
5. **No external independent replication** — this pre-flight package is self-assembled; `enuminous` Zoo review is the intended independent gate.
