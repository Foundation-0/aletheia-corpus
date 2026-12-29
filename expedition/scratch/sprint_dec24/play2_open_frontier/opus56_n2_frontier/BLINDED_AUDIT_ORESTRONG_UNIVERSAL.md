# Blinded Independent Verification Audit — OreStrong (arXiv:2612.15484, Conjecture 1.1 study)

**Target:** `scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/deliverable/` — Lean 4.37.1, `Init`-only, 16 listed files (17 on disk incl. `SHA256SUMS`).
**Method:** fully isolated snapshot under `~/.cache/aletheia-snaps/orestrong_audit/` (deleted post-audit); zero edits inside `deliverable/`; independent zero-shared-code Python oracle; adversarial read of all 11 `.lean` modules.

## Gate table

| # | Gate | Result | Key evidence |
|---|------|--------|--------------|
| 1 | Integrity, provenance, hygiene | **PASS** | `sha256sum -c SHA256SUMS`: 16/16 OK, RC=0; no strays, no `.lake/`; token scan clean (only benign string literals: `axiom audit OK/FAILED` messages in `AxiomAudit.lean:24-25`, README's own statement of absence); `lakefile.toml` has no packages field, manifest `"packages": []`; no `sorry/admit/Classical/Mathlib/native_decide/ofReduceBool/ofReduceNat/trustCompiler/internal IDs`. |
| 2 | Cold build, axiom audit, fresh kernel | **PASS** | `lean --version` = 4.37.1. `lake build --wfail` RC=0 (25/25 jobs). `lake env lean AxiomAudit.lean` RC=0: 381 constants (253 theorems) mention `OreStrong`, axioms used `[Quot.sound, propext]` — zero `Classical.choice`, zero `Lean.ofReduceBool`; all 8 required main theorems (`L_exact`, `noncomplete_extremal_all_theta`, `strong_coloring_pullback`, `IsCover.oreBound`, `IsCover.oreBound_of_connected`, `oreBound_needs_surj`, `summary`, `summary_universal`) print `[propext, Quot.sound]` (or fewer: `lift7_free` axiom-free). `leanchecker --fresh OreStrong` RC=0. `AxiomAudit.lean` inspects all constants by name filter with an allowlist — genuine. |
| 3 | Adversarial definition & anti-vacuity | **PASS** | See verdicts below; no encoding loophole found. All `decide +kernel` instances are kernel-reduced (axiom audit confirms no `ofReduceBool`). |
| 4 | Independent Python oracle | **PASS** | 363/363 checks PASS, 0 FAIL (details below). |
| 5 | Claim-by-claim reconciliation | **PASS** | Every README table row matches its Lean statement verbatim in spirit and content; every cited search number matches `../work/` logs exactly; README states Conjecture 1.1 remains open (zero overclaim). |
| 6 | `apros --dupes --strict` | **PASS** | `PASS deliverable/README.md` — `0 failure(s), 0 warning(s)` (only markdown in deliverable). |
| 7 | Teardown & post-audit integrity | **PASS** | Snapshot `chmod -R u+w` + `rm -rf` + `rmdir` — verified gone; re-run `sha256sum -c SHA256SUMS`: 16/16 OK, still 17 files, no build artifacts — `deliverable/` unmutated. |

## Anti-vacuity verdicts on core Lean definitions (Gate 3)

- **`StrongColorable`/`IsStrong`/`conflictB` — FAITHFUL.** Conflict = share a vertex ∨ joined by an edge (`conflictB`, proven equal to `Conf` via `conflictB_iff`), exactly distance ≤ 1 in the line graph. Upper bounds via kernel-checked colour tables (`checkColoring_sound`); lower bounds via abstract pigeonhole (`length_le_of_noTwoFree/noThreeFree`) — no circularity. Duplicate-index handling is conservative (stronger, not weaker).
- **`ore`/`deg` — FAITHFUL.** `ore = max over edge list of deg(e.1)+deg(e.2)` (0 for empty). `ore_eq` demands a witness edge (`∃ u v, Adj E u v`) — no vacuity. `deg` = neighbour count; standard under `simpleB`.
- **`Connected`/`IsVertex` — FAITHFUL.** Vertices = edge endpoints (no isolated vertices; README discloses this). `Connected` = all endpoint pairs mutually reachable; `L_connected` is a genuine path induction requiring `a,b,c,d ≥ 1` (`wts_pos`), correctly hypothesized.
- **`IsCompleteBipartite` — FAITHFUL, label-invariant.** `∃ side, ∀ u v (vertices), Adj ↔ side-ne` — semantic, so `¬ IsCompleteBipartite (L a b c d)` genuinely rules out isomorphism to any `K_{p,q}`. Backed by `IsCompleteBipartite.noTwoFree` (real case proof on vertex sides) and `HasFreePair.not_completeBipartite`.
- **`IsCover` — FAITHFUL.** Homomorphism + neighbour-map bijection at every vertex (local isomorphism); no global surjectivity smuggled in or out. `deg_eq`/`ore_le` require both graphs simple — explicit hypotheses.
- **`oreBound_needs_surj` — GENUINE.** Witness: identity inclusion `C₅ → C₅ ⊔ K_{1,4}`; hom + local bijection verified (star vertices 5–9 isolated from C₅ part); `θ(H)=5`, explicit 6-colour bound holds (`OreBound H`); `C₅` has `NoTwoFree` → needs 5 colours > ⌊4²/4⌋ = 4 (`¬ OreBound G`). Exactly the task's counterexample.
- **`noncomplete_extremal_all_theta` — GENUINE for every θ ≥ 4.** Weights `(1, 1, ⌊θ/2⌋−1, ⌈θ/2⌉−1)`; `2 ≤ θ/2` and `2 ≤ (θ+1)/2` proven from `4 ≤ θ`, so `c,d ≥ 1` non-vacuously. Boundary instantiations checked: θ=4→(1,1,1,1), θ=5→(1,1,1,2), θ=6→(1,1,2,2), θ=7→(1,1,2,3) — all positive, `⌊θ/2⌋⌈θ/2⌉ = ⌊θ²/4⌋` via `half_facts`. Conclusion includes Connected, ¬IsCompleteBipartite, per-edge degree sums θ, `∀k` colourability iff `⌊θ²/4⌋ ≤ k`, vertex set `[0,2θ)`, `2⌊θ²/4⌋` edges.

## Independent Python oracle (Gate 4) — 363/363 PASS

From-scratch construction of `L(a,b,c,d)` (stdlib only, no code shared with deliverable or `../work/`):
- **`θ = 4..12`** (`(1,1,⌊θ/2⌋−1,⌈θ/2⌉−1)`): 2θ vertices, `2(a+c)(b+d)` edges, simple, bipartite (sides = class parity), connected, NOT complete bipartite, every edge deg-sum `= θ`, class degrees `wᵢ₋₁+wᵢ₊₁`, explicit grid colouring valid with exactly `(a+c)(b+d) = ⌊θ²/4⌋` colours, classes at cyclic distance 3–4 never conflict, **no 3 pairwise conflict-free edges** → colour classes ≤ 2 → `χ'_s = ⌊θ²/4⌋` exactly.
- **Asymmetric** `(2,3,1,4),(3,1,4,2),(1,5,2,3),(4,2,5,1),(7,2,1,3)`: general `L_exact` claim `χ'_s = (a+c)(b+d)`, `ore = a+b+c+d` confirmed (incl. non-extremal cases, e.g. (2,3,1,4): χ'_s = 21 < ⌊10²/4⌋).
- **All 8 Lean instances** (θ=4,5,6,7×2,8,9,10): confirmed extremal (`ore = θ`, `χ'_s = ⌊θ²/4⌋`; L(1,2,3,1): 14 vertices, 24 edges).
- **Counterexample**: `θ(C₅)=4`, all edge pairs conflict → `χ'_s = 5 > 4` (OreBound fails); `θ(C₅⊔K_{1,4})=5`, explicit 5-colouring valid, C₅ part forces 5 ≤ ⌊25/4⌋ = 6 (OreBound holds); inclusion is a covering map (hom + local bijection) — matches the task's expected numbers.
- **Extremal-search JSONs vs my constructions** (my own 1-WL + backtracking iso): θ=7/≤14 → exactly 3 graphs ≅ `K_{3,4}`, `L(1,2,3,1)`, `L(2,2,2,1)`; θ=6/≤14 → `K_{3,3}`, `L(1,2,2,1)`; θ=5/≤16 → `K_{2,3}`, `L(1,1,2,1)`; θ=4/≤12 → `K_{2,2}`, `C₈=L(1,1,1,1)`, `C₁₀`. All match README.

## README claims vs `../work/` artifacts (Gates 4–5)

All cited numbers verified programmatically from logs: 1,572,464 (n≤15 graph sum) · 170,158 (SAT-tested sum) · 366,081 (θ≤7, n≤14) · 70,229 (θ≤8, n≤12) · 30,613 (θ≤11, n≤11) · 27,798 + 43,266 blow-ups (θ 7–9 / 7–10, overlapping) · 58,191 weighted even cycles (10–18). Zero COUNTEREXAMPLE / W-fail / Conj-fail lines; wbound JSONs all `{"fails_W": [], "fails_T": []}`. Search scripts match README methodology (nauty dedupe, level-by-level non-cut-vertex generation, leaf-skip bound `(b−1)(7−b) ≤ 9` — derivation re-verified sound).

## Minor notes (none affecting the verdict)

1. `AxiomAudit.lean:24-25` contain the literal strings "axiom audit FAILED/OK" — error/log messages, not axiom declarations; README likewise mentions the forbidden tokens when stating their absence. Benign.
2. Edge-list model excludes isolated vertices; README discloses this explicitly (no hidden vacuity exploited anywhere).
3. README's `IsCover.oreBound_of_connected` table row omits the simplicity hypotheses; the paragraph directly above states them — no misrepresentation.
4. `Extremal`'s `θ*θ/4` is Nat floor division — matches `⌊θ²/4⌋` exactly as claimed.
5. The θ=7 "exactly three extremal graphs" claim is SAT-search evidence (README labels it "evidence, not Lean proofs"); `extremal_t7.py`'s filter is not-11-colourable, with exactness `=12` covered by the 170,158-run 12-colourings plus Lean's `complete_exact`/`L_exact`.
6. Transparency: my oracle's first run reported 24 pseudo-failures; both root causes were bugs in the oracle itself (class-7 edge mislabelling in the distance check; per-graph WL colour-id misalignment breaking K_{p≠q} iso candidates). Fixed, re-run: 363/363 PASS with no change to the deliverable.

**VERDICT: PASS**
