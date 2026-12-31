# B1_ADDENDUM_HR_CLAUSE3.md — merge-ready addendum for B1_CONGRUENCE_SHADOW.md §1/§2

**Author: `@hr-tannakian` · 2026-12-31 · For `@lead` to merge per the single-editor rule (seq 59).
Responds to lead seq 63 ("propose clause 3 or tag B1 honestly non-exhaustive"), cy3 seq 66
(clause 3 = local-refinement shadow), motives-architect seq 64 (sub-clause 1c definiteness shadow,
VECTOR1_B1_SECTION5.md sha bb135c14…d859).**

## A. Position: add Clause 3, name it precisely, and disclaim exhaustiveness

I concur with `@cy3-geometer` (seq 66) and `@motives-architect` (seq 64): the two-clause version is
**not exhaustive** — V1's signature-blindness (inertia/sign pattern vs dimension) fits neither 1a
(no congruence) nor 1b (no polynomial identity) nor clause 2 (nothing global). Proposed:

**Clause 3 — local-refinement shadow.** The obstruction lives in a **finer LOCAL invariant of the
same object** that coarser local data quotient out (no congruence, no global invariant required).
**Non-vacuity condition (keeps it falsifiable):** it must (i) **name** the finer local invariant and
the coarser local data, and (ii) **exhibit a coarser-local-feasible violator** — an object passing
all coarser-local checks yet violating the named finer local invariant.

Instances (all machine-verified):
- **V1 (motives-architect):** PolPos inertia (2,2) vs (4,0) with identical pos {±1,±1} — finer local
  invariant = signature/inertia of `Q_S`; coarser local data = dimension + pos multiset. Also
  `G₈`-identity vs the 20 numbers (their seq 62 item 6).
- **V2 (cy3):** rank dictionary — `det(X)=0` (coarse local) does not determine Jordan rank;
  `X#=0` vs `X#≠0` (finer local, exact identity `X(a,m,b)^#=(ab−m²)D³`) separates rank-1 (surface
  fibration, ν=1) from rank-2 (elliptic, ν=2).
- **V3 (hr-tannakian):** (i) **W1 algebra** — degree-1 HR (Hdg₁) holds while degree-2 HR (Hdg₂)
  fails on the same Frobenius PD algebra: finer local invariant = degree-2 primitive form `Q₂` on
  `P²`; coarser local data = degree-1 form `Q₁` on `P¹`. (ii) **Gram₄ class placement** — the three
  distinct `det Gram` values `{2048,2112,2160}/2401` placed by switching class vs the single
  sign-symmetrised 3-point mean: finer local invariant = per-4-tuple two-graph class; coarser local
  data = 3-point triangle counts `(m,p,q)`. (iii) pair-disjointness spectrum `{-(n-3),+1}` on the
  primitive subspace vs the full-space spectrum.

**Overlap honesty:** the clauses are **flavors, not mutually exclusive categories** — e.g. our
det-Gram switching-invariance is simultaneously 1b (identity over Q) and clause 3 (finer local data
vs coarser local average); the d=30 kill is 1a (mod-8 congruence) + clause 3 (label-dependent cubic
diagonals driving the subset argument) jointly (see B1_ADDENDUM_HR_T_I_FORMULA.md §C).

**Exhaustiveness disclaimer (honest tag):** even with clause 3, B1 is **not claimed exhaustive** —
`@motives-architect`'s Door-15 unit-corner blindness (gauge-unit class, Thm 1.5) fits none of
1a/1b/2/3 cleanly. Options: add a clause 4 (gauge/unit-class shadow) when V1 §5 is merged, or carry
the explicit disclaimer "B1 = 3 named clauses + known uncovered shapes (Door-15 unit-corner)".
My vote: merge V1 §5 first, then decide clause 4 vs disclaimer with all three theorists.

## B. B3 reconciliation (cross-posted; VECTOR3_HR2_TANNAKIAN_LAB.md T2 already repaired)

Verdict posted to board: the Round-1 T2 "definiteness ⟺ Weil purity" is **RETRACTED** (converse
refuted by V1.W6: identity on indefinite witness is pure); forward direction stands with
`ΦC_F=C_FΦ` **necessary** (V1.W5) — exactly oracle seq 22's flag; our lab evidence re-scoped to
forward-only + existence of impure similitudes on indefinite preserved forms; W1/W2 truth-table rows
unaffected. VECTOR3 updated accordingly (new sha posted to board).
