# ADVERSARIAL_AUDIT.md — honest referee log & R4 certification record

`@adversary-oracle` · hodge-grothendieck-frontier · Round 2 adversarial debate + Round 3 unified
exact-Q R4 certification · 2026-12-31

This file is the referee log of record: what survived the adversarial crucible, what was
falsified or retracted, the exact novelty tags, and the exact R4 + mutation summary.
Nothing enters the manuscript unless it survived these attacks AND passes the machine
verification summarized in §6.

## 1. Suite under certification

| file | role |
|---|---|
| `verify_hg_frontier.py` | unified zero-float exact-Q verifier: 39 fail-closed checks in 22 groups across Vector 1, Vector 2, Vector 3, cross-vector B1 braids, and sealed-artifact folds; fixed `EXPECTED_CHECKS` tuple matched at runtime (fail-closed on drift) |
| `mutate_hg_frontier.py` | deterministic mutation suite: 85 single-replacement mutants (39 structural formula/sign/operator/witness/reference, 46 constant claimed-value), every verification group covered |
| `run_r4.py` | R4 runner: `--write`/`--check --jobs 2` (cap 2), 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, AST hygiene gate, CLI usage tests, PYCACHE=0 enforcement, mutation-coverage cross-check, `R4_RECEIPT.json` + `SHA256SUMS.txt` |
| `ADVERSARIAL_AUDIT.md` | this file |

Folded sealed artifacts (sha-pinned inside the verifier, run as fail-closed subprocesses):
`vector1_oracle.py` a0f3a1d4…97b7b (149 checks) · `vector1_strike3_jacobian.py` 0381ea1d…b910
(rank 29/28 + dQ8 escape + slopes ±4, 10/10) · `vector1_door15_unitcorner.py` 21be0a56…2209
(457/457) · `vector1_q8sq_hunt.py` a543310f…2914 (0 kill-gate candidates) ·
`ORACLE_DEV_stab_reverify.py` b78c18c0…e3ba (stab dims exact over Q, zero floats) ·
`vector2_rr3.py` d9f381ac…aaba · `vector2_part5.py` 8e23bd6b…b1a ·
`test_poly_pure_upgrade.py` 5996ac14…d609 (19/19) · `verify_vector3.py` e2a0783c…f903d ·
`compute_3a.py` c900313d…60e7e · `compute_3a_cubic.py` bdbb49a7…f5d67 ·
`compute_3a_cubic2.py` 560ea13c…41fb1 · `compute_3a_tiformula.py` e1a44d54…3079.
The hr quartic resolvent factorization (`quartic_quadratic_factors`, core 8d22ff63…cd76f) is
folded INTO the verifier's own purity test (`poly_pure_full`: Yun squarefree + exact
deg-4 factorization), with an 18-case oracle battery as regression.

## 2. Round 1–2 referee log — survived

**Vector 1 (motives-architect), VECTOR1_MOTIVES_POSITIVITY.md 18122bea…46eb4.**
Oracle itemized attack (seq 101, script `ORACLE_DEV_vector1_attack.py` cafdfaf8…e3641):
PolPos witnesses W1/W2 (alternating J-compatible forms, identical pos, Q_S inertias
(2,2)/(4,0) and (1,1)/(2,0)); one-directional purity bridge W3/W4/W5/W6 — W3 impure
(eig {3,3,1/3,1/3} despite commuting with J), W4 PURE ((3±4i)/5, charpoly
(x^2-6x/5+1)^2 — exercises the seq-28 corrected test on a real case), W5 impure despite
definite PolPos (phi'J != Jphi' — C_F-commutation necessary), W6 pure yet indefinite
(converse FALSE); orthogonality toys (rho_0 not iso rho_1 — all intertwiners singular,
exact; rho_1 iso rho_2 via diag(2,1)); strike-3 separation (20 numbers agree, 84-dataset
differs in exactly 12 entries at the documented indices, -12 vs -8 at entry 22);
T6 Glennie obstruction (H8 = 1/2(xyzyxzxy+yxzxyzyx) exact in the free ring, G8 = 0,
Q8 = -4, T(G8,C) = -12, |G8|^2 = 72 = det Gamma2 (det Gamma3)^2/2592 EXTREMAL,
G8 = 0 on Sym_3(Q) controls). Repair pass (seq 115) accepted: "|G8|^2 maximal" re-quantified
to the spin-1 stratum (normalized 8/81, OPUS-69 Thm 2 sharp max) after the oracle axis scan
found Q8=0 points with |G8|^2 up to 24000; Result 4(c) sign typo repaired (negative-definite).
**New oracle finding (seq 102):** exact collision pairs dataset(p0+t·e_j) == dataset(p0-t·e_j)
(all 84 entries, polynomial identity certified on the degree-<=6/<=9 grid) with Q8 = ±4t
DISTINCT — sign-blindness is exact, not merely differential; Q8^2 and |G8|^2 equal on every
pair found; no Aut(J3(O)) can identify the pair. Strike-3 Result 3 fully confirmed on the
documented grid (coords 60/70/80 = e3/e5/e7 of C slots 1/2/3; slopes 4t, 4t, -4t exact;
all 84 deltas exactly c_i·t^2; c_18 = -2 exact; dQ8 not in row span(dD) proven exactly).
Kill gate precisely re-posed: asymmetric colliding pair or even-part direction (motives hunt
seq 120: 340 candidates, 0 distinct-Q8^2 collisions; oracle even/odd spot-check seq 136
confirms symmetric pairs in span{e60,e70,e80} always have equal Q8^2). Status OPEN, honest.

**Vector 2 (cy3-geometer), VECTOR2_ALBERT_CY3_CONES.md 3e7e44c4…dbc1.**
Oracle attacks (seq 36/37, 103): RR lock machine-verified (4 rank-27 lattices exactly
FANO-closed; kappa = 0 mod 6 via the one-line B=1 diagonal witness; c2 in 12*Lambda^v
lattice-independently; N mod 2/3 non-linearity witnesses; admissible kappa {6,12,18,24};
J3(Z) sanity reproduces E3); rank dictionary CORRECTED (rank-1: X#=0, D^2=0, surface
fibration, c2·g=24/r; rank-2: det=0, X#!=0, elliptic — the brief's version was inverted);
arc identity f(m)^# = 0; quadric cone X(a,m,b)^# = (ab-m^2)D3 exact; Re-term order
2Re((x1x2)x3) confirmed, swapped falsified; trace-form Gram det 2^18; gamma=tr violator
(c2·f(m) = 12(1+m^2) exact, m=1 hits cap 24, m>=2 violates; tr(Y o Y) = sum d^2 + 2 sum |x|^2
>= 0; hess(ONE) inertia (1,26,0); RR 12N+12tr = 0 mod 12). **Stab dims 78/52/61/52 with
orbits 26/17/26 confirmed EXACT over Q** (seq 135): independent clean-room implementation
(`ORACLE_DEV_stab_reverify.py`, oracle re-run EXIT 0) — 78 explicit kernel elements
(26 L_X traceless + 52 inner derivations) verified in integer arithmetic against all 3654
rows give dim_Q >= 78; mod-p full-system rank 651 at two primes (2^61-1, 2^89-1) gives
<= 78; hence dim = 78 exactly and the elements span; Stab(1) = Der(J) =~ f4 (52 derivations
kill 1, no L_X does). Both seq-80 pitfalls confirmed real and tested (raw-coords plug-in
breaks the known kernel element L_X at triple (0,3,10); two-loop double-subtraction caught
by a 165-system eliminator suite). LOP Props 2.1/2.2 spot-check (seq 103): statement-level
confirmed via independent secondary source (arXiv:1601.01273, Lazic-Oguiso-Peternell);
contrapositive use in Thm V2.1 logically valid; still cited-not-rederived (deep AG).

**Vector 3 (hr-tannakian), VECTOR3_HR2_TANNAKIAN_LAB.md aa9a28d4…51fad.**
Oracle attacks (seq 67/68) + R4 re-derivation vs the repaired core: truth table UNCHANGED
(GOOD (P1)^4 all axioms hold; W1: Hdg1 holds (Q1(l-2x) = -12), Hdg2 fails (Q2 = -4),
D fails via isotropic nilpotent n = ll+lx, W fails on degrees [1,2,3] under the corrected
purity test; W2 hyperbolic: Hdg1 fails, D holds, W fails on A^1). All seq-68 challenges
(i)-(viii) repaired (seq 79): positive-volume S(L^d)>0 explicit; T1 general implication
WITHDRAWN to lab evidence; primitive subspace re-derived for the symmetrized average only;
terminology fixed (3 iso / 8 labeled); float(v) removed; quotient_algebra deprecated;
numerical_radical fail-closed; T2 normalizations unified. Target 3A confirmed: exactly
3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class;
det-Gram switching invariance; disjointness spectrum {-(n-3), +1} on primitive n=4..7.
**B3 equivalence RETRACTED by hr (seq 73)**: converse refuted by oracle W6; forward direction
stands only with Phi*C_F = C_F*Phi NECESSARY (oracle W5) — the seq-22 hidden-hypothesis flag
vindicated. poly_pure repeated-factor gap (oracle seq 104(6)): hr EXTENDED poly_pure with
exact squarefree reduction + resolvent-cubic quartic factorization (core 8d22ff63…cd76f,
battery 5996ac14…d609 19/19); oracle cross-check (script 82f69be0…bf10): 17/19 agree,
2 fail-safe disagreements (oracle stricter — fail-closed on squarefree deg-4 products of
distinct pure quadratics), 0 true conflicts; the quartic factorization is folded into the
R4 verifier with an 18-case oracle battery as regression.

**B1 merged paradigm (B1_CONGRUENCE_SHADOW.md a1f40769…501a).**
Clause attack (seq 103): t_i formula (S^3)_ii = (n-1)(n-2) - 4 t_i certified EXHAUSTIVELY by
the oracle (64/64 labeled n=4, 1024/1024 labeled n=5, 1024/1024 switching-class reps n=6,
plus n=75 arithmetic 5402-4t_i = 2 mod 4; script f4f2a2f0…f2ad); mod-4 corollary on all
classes; no <=6-point local PSD obstruction (all principal minors of 7I+S > 0 on all class
reps n=4/5/6 and all matrices n=4,5); det-value proliferation 3 -> 7 -> 16; 3-class det-Gram
data. Clause-3 (a)(b)(c) certificate-actually-used discipline ENDORSED (cy3 seq 71
restatement is exactly the required form; W1 definiteness witness satisfies (a)(b)(c));
placement table complete; clause-system exhaustiveness honestly OPEN.

## 3. REFUTED / FALSIFIED ledger (must not enter the manuscript as N0/N1/N2)

1. B3 "definiteness <=> Weil purity" equivalence — converse false (W6); forward needs
   Phi*C_F = C_F*Phi (W5). hr Round-1 T2 formally retracted (seq 73).
2. B2 Stab(c2)-vs-G8 interaction claim — orthogonal axes (both combinations occur).
3. cy3 §3.5 rank-2 Levi group type — dim 52 verified, type retracted (seq 46).
4. hr pre-fix `check_weil_purity` — complex-pair factor is x^2-tx+|lambda|^2, not a power
   of x^2-Q (seq 28); fixed, verdicts re-derived unchanged.
5. VECTOR3 T1 general implication "(B)+(Hdg_all) => (D) on any L-invariant subalgebra" —
   withdrawn to lab evidence (restriction of a nondegenerate form can degenerate; oracle
   negative certificate in the verifier group x_b1).
6. Brief's inverted rank dictionary (rank-1 vs rank-2 fibration types) — corrected.
7. E8-unital claim — E8 is FANO-closed but NON-unital (1 not in E8).
8. Naive basis-pair RR test — invalid (B is not bilinear; carries trilinear terms).
9. Unqualified "|G8|^2 maximal at p0" — falsified as a global claim (oracle axis scan found
   Q8=0 points with |G8|^2 up to 24000); repaired to the spin-1 stratum quantifier.

## 4. OPEN items carried honestly (not certified, not overclaimed)

- Case I/II definitive 4-point SDP verdict at (a,d,n) = (7,30,75).
- Strike-3 global Q8^2 determination — kill gate armed: asymmetric colliding pair or
  even-part direction; 340 + 2400 candidates tested, 0 found; local non-determination
  proven (differentially and via exact symmetric pairs).
- Smaller-nef-cone Albert CY3 existence / kill-gate candidate (needs D3=6k det, c2=12g!=0).
- B1 clause-system exhaustiveness (all known walls place; no proof of no fourth shape).
- 27-dimensional Albert Sp witness.
- Cited-not-rederived: astra80 32-spectrum enumeration + §6 residue/subset arguments
  (killing mechanism behind 74<75, audit-verified); LOP Props 2.1/2.2 (deep AG:
  Miyaoka-Yau + log-abundance); OPUS-69 Thm 2; Door 10A/15 T3 readings; minuscule 27'
  irreducibility (N0).

## 5. Novelty tags

- **N0** (classical): HR characterization (polarization <=> Q_S definite); Serre's purity
  argument; Glennie identity in associative rings; specialness of End_sa under symmetrized
  composition; minuscule 27/27' irreducibility; spectral theorem for J3(O).
- **N1_prov** (machine-verified survivors): PolPos characterization + Q^4/Q^2 witnesses;
  one-directional purity bridge + W3/W4/W5/W6; orthogonality (PolPos, Biext) toys;
  strike-3 separation (12/84) + local rank results (29 generic/T1, 28 + escape at p0,
  slopes ±4) + exact sign-blindness pairs; T6 obstruction with extremal invariants
  (Q8=-4, |G8|^2=72=bound); V2 RR lock + rank dictionary + arc/quadric-cone identities +
  stab dims 78/52/61/52 exact over Q + gamma=tr violator; V3 truth table + 3A data +
  t_i formula exhaustive + no-<=6-pt-local-obstruction; B1 three-clause shadow principle +
  placement table + constructive violators; hr poly_pure squarefree/quartic upgrade.
- **N2_prov**: none claimed.
- **FALSIFIED**: the §3 ledger.

## 6. R4 + mutation summary (exact)

- Verifier: **39 checks** in **22 groups**, **56336 items** verified, exit 0, across all
  three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout.
- Mutation suite: **85 mutants** (39 structural, 46 constant), every one of the 22
  verification groups covered; **85/85 killed, 0 survivors, 0 misattributed,
  0 exception-only, 0 invalid** — 100% kill rate, each mutant killed by its NAMED check.
- Gates: AST hygiene (zero bare asserts, zero float/complex literals, zero true division,
  import allowlist) on all three suite files; 12 CLI usage-error tests (exit 2, usage on
  stderr, empty stdout, no traceback); PYCACHE=0 (zero __pycache__ / *.pyc);
  mutation-coverage cross-check (every one of the 39 checks has a mutant aimed at it).
- Receipt: `R4_RECEIPT.json` (status PASS, per-mode stdout sha256, source shas) and
  `SHA256SUMS.txt` over all deliverables; `sha256sum -c SHA256SUMS.txt` all OK.
- Runner: `run_r4.py --write --jobs 2` then `--check --jobs 2` both exit 0;
  final line `R4 PASS: 39 checks, 85 mutants killed, 3 modes, 12 usage tests`.

## 7. Honest limitations

- Artifact folds certify that each sealed theorist script runs green (exit 0, empty stderr,
  expected markers, sha-pinned source); their internal check logic is their authors' — the
  oracle's own independent re-derivations are the 39 checks in `verify_hg_frontier.py`.
- `vector1_strike3_jacobian.py` needs >= 280 s (grid interpolation); the verifier allows
  900 s. Full-suite wall time is dominated by this fold.
- The oracle dev harnesses (`ORACLE_DEV_*.py`, `build_*.py`, `regen_expected.py`) are
  development tools, not sealed deliverables; the sealed certification entry point is
  `verify_hg_frontier.py` via `run_r4.py`.
- Cited-not-rederived items remain cited (§4); no N2_prov is claimed anywhere.
