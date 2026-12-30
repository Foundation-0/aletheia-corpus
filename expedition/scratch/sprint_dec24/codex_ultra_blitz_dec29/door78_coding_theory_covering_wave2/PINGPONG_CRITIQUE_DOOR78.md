# PINGPONG CRITIQUE — DOOR 78 (Coding Theory Covering Wave 2)

Cross-references: `CLOUD-U16` (`cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`) and `Door 69` (`door69_subspace_covering_wave2/DOOR69_SUBSPACE_COVERING_WAVE2_REPORT.md`).

## 1. Connection to CLOUD-U16's mod-3 residue rows

CLOUD-U16 shipped 7 ternary `[n,k]₃` upper-bound improvements whose certificates are **integer Farkas duals strengthened by Hamming-weight mod-3 residue rows** (`N_r = Σ_{x≥d, x≡r (mod 3)} A_x`, using `Q(c) = wt(c) (mod 3)` from ternary quadric geometry). Door 78's Johnson track is the same *methodological* strike one scheme over:

- U16: plain Delsarte LP on the Hamming scheme **+ extra combinatorial rows** (residue-class counts) → exact integer Farkas certificate, 646 dual inequalities verified, 25/25 corruption tests rejected.
- Door 78: plain Delsarte LP on the **Johnson scheme** (constant-weight) **+ extra combinatorial rows** (recursive product-bound "split" caps, global Eberlein harmonics) **+ Schrijver-style triple-distribution PSD blocks** → exact integer dual certificate, 18 certificates verified, 10/10 mutations rejected.

The transferable lesson both directions: the plain LP is leaving bound on the table, and the win comes from *valid extra rows whose coefficients an independent exact checker can re-derive*. U16's residue rows are alphabet-specific (mod-3 weight parity); Door 78's split rows are coordinate-partition-specific. A concrete ping-pong target: **port U16's mod-3 residue-row idea into the Johnson/constant-weight setting** (weight-mod-3 classes of the support intersection pattern) and, conversely, **port Door 78's split/product-bound rows into U16's ternary linear LP** — each scheme has rows the other lacks.

Critique of Door 78 against U16's standard: U16 shipped with a Lean compile receipt *and* per-candidate prior-art URLs; Door 78's Lean file is framework-only and its prior-art audit rests on a single (albeit current-day, hash-pinned) table per track. Door 78 should not claim parity with U16's certification depth until gap items 2–3 of the Door 78 report close.

## 2. Connection to Door 69's ternary covering K₃(n,R) strike

Door 69 built **covering lower-bound duals** (153 certificates: binary lengths 14–38 radii 2–4, ternary/quaternary lengths 6–18 radii 1–3) using van Wee rounding, shell convolution, and products of local slacks, verified by an independent reconstructor (`verify_cover.py`). Its honest scoreboard: 3 N1, 7 N0, 118 weaker; `K₃(13,1) = 59,049` reproduced as N0; **no ternary improvement earned N1**.

Door 78's mixed-covering track (`K(t,b,R)`, Östergård's mixed ternary/binary table) is the **mixed-alphabet generalization of exactly this machinery** — sphere-covering volume counts plus multiple-coverage corrections. The interrupted session reached a prose claim `K(7,7,2) ≥ 1279` vs the table's 1245 lower end, explicitly intending to check it against van Lint–van Wee (the same van Wee rounding Door 69 mechanized) — then died at quota with **zero certificate artifacts**.

Critique, bluntly: Door 78's covering track currently has *less* verified content than Door 69's rejected trials. Door 69's discipline — every claimed row reconstructible by an independent script, N0/N1 tagged per cell, failed searches reported as non-exclusions — is the standard the K(7,7,2) claim must meet before it is worth any ping-pong round's time. The gap spec is precise: (a) finish the multiple-coverage counting argument, (b) check against van Lint–van Wee's stronger formula, (c) emit certificate + independent checker, (d) only then tag N1 vs 1245.

## 3. Cross-door synthesis (what the ping-pong should do next)

1. **U16 × Door 78:** exchange extra-row families between Hamming-scheme (mod-3 residues) and Johnson-scheme (splits/PSD) LPs; both checkers already speak the same "exact integer dual residual" language, so row porting is mechanical.
2. **Door 69 × Door 78:** finish K(7,7,2) with Door 69's verify-then-tag discipline; the mixed table `mixed.txt` has many cells (e.g. t=8,b=2,R=4 at 794% of sphere bound per `covering/list.py`) where a covering lower bound would be new.
3. **All three:** the quantum `[[n,n−10,5]]₄` constructions (8 N1 vs codetables.de, several optimal) are the most portable result — explicit matrices, seconds to re-verify — and pair naturally with Door 48's codetables shadow-LP work for a follow-up upper-bound strike on the same QECC pages.

## 4. Verdict

- **Shippable now:** 18 Johnson A(n,d,w) dual certificates (all strict vs current Brouwer, single-author caveat flagged), 10 quantum construction certificates (8 N1 / 2 N0), the compiling framework Lean file.
- **Not shippable:** the K(7,7,2) ≥ 1279 mixed-covering claim (prose only), `BZ.part` (duplicate fragment), discovery logs/caches.
- **Next round's highest-value target:** independent mathematical review of the Johnson harmonic analysis, then upstream submission of the 18 improvements to Brouwer; in parallel, the K(7,7,2) certificate under Door 69 discipline.
