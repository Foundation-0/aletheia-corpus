#!/usr/bin/env python3
"""Publish Batch 3A (8 public org repositories + Breakthrough Tracker #1 issues)."""
import json
import subprocess
import sys
from pathlib import Path

REPOS = [
    {
        "slug": "Foundation-0/galois-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5a-galois-certs",
        "sha": "1f3b9516f8f26cc7ce2213aa186a57d63e2a2aee",
        "desc": "Exact integer and modular certificates for Galois groups through degree five, cyclotomics through order 30, and the 17-gon quadratic tower in Python and C11.",
        "issue_title": "Verified Baseline: Degree 2–5 Galois Groups, Cyclotomic Towers, and Radical Obstructions (N0/N1)",
        "issue_body": """Two modular reductions of $x^5-x-1$ settle insolvability by radicals without touching floating point: irreducibility mod 3 yields a 5-cycle and the mod-2 split $(x^2+x+1)(x^3+x^2+1)$ yields an element whose cube is a transposition, forcing $S_5$. Verified on `main` at commit `1f3b9516f8f26cc7ce2213aa186a57d63e2a2aee` (MIT).

## Novelty Scope (Law 4)
- **N0:** Finite-prime cycle-shape witnesses, quartic and Cayley sextic resolvents, cyclotomic factorizations through order 30, the quadratic construction tower for the regular 17-gon, and degree-3 straightedge-and-compass obstructions.
- **N1:** Dual independent verifiers — arbitrary-precision Python and standalone signed-`__int128` C11 using distinct constructions (fraction-free Sylvester elimination vs signed minors; orbit-moment Newton sums vs finite-prime CRT reconstruction) — paired with a 204-line canonical proof file and row-level deletion mutants.

## Key Verified Invariants
- **19 rational polynomials and cyclotomic towers:** Covers all five transitive quintic groups ($S_5, A_5, C_5, D_5, F_{20}$), 11 degree 2–4 polynomials, 55 witness primes (with repetitions), $\\Phi_1\\dots\\Phi_{30}$, the 17-gon tower of degrees $1,2,4,8,16$ (with $2\\cos(2\\pi/17)$ generating the degree-8 real subfield), and obstructions against doubling the cube and trisecting $60^\\circ$.
- **Exhaustive small-domain and fault checks:** Enumerates 6, 30, and 156 subgroups across degrees 3, 4, and 5 (31 transitive actions); tests all 420 monic polynomials over $\\mathbb{F}_2,\\mathbb{F}_3$; rejects 6,983 distinct malformed proofs and catches 204/204 single-row verifier deletions across `-I -B`, `-I -O -B`, `-I -B -W error`, C11 `-O3`, and ASan/UBSan, with three byte-identical isolated rebuilds.
- **Integrity:** `SHA256SUMS` (28 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- The C11 verifier certifies the fixed 19-polynomial, 55-prime catalogue within bounded `__int128` intermediate limits; Python `classify_small` and `classify_quintic` handle general small inputs while the cyclicity witness remains specific to $\\mathbb{Q}(\\zeta_{11})^+$.
- Open next steps: certifying arbitrary-degree solvable radical towers and unpinned Cayley sextic witnesses inside standalone C11 without fixed-catalogue prime tables.
""",
    },
    {
        "slug": "Foundation-0/elliptic-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w4w-elliptic-certs",
        "sha": "e961f6acea424836860ae10367ec208f2a0cadee",
        "desc": "Exact integer and rational certificates for elliptic curve group orders, singular moduli, Kodaira reductions, Mordell-Weil bases, and congruent numbers in Python and C11.",
        "issue_title": "Verified Baseline: Elliptic Finite Groups, CM Singular Moduli, Mordell-Weil Bases, and Congruent Numbers (N0/N1)",
        "issue_body": """Over $\\mathbb{F}_{157}$, finding two points of order 12 on $y^2=x^3+1$ whose cyclic subgroups meet only at infinity establishes $(\\mathbb{Z}/12)^2$ directly, avoiding exhaustive point enumeration. Verified on `main` at commit `e961f6acea424836860ae10367ec208f2a0cadee` (MIT).

## Novelty Scope (Law 4)
- **N0:** Finite-field group structure and CM norm traces, all 13 rational singular moduli, Kodaira reduction families, cubic-field Mordell-Weil bases through rank 3 with height-pairing bounds, and two-isogeny congruent-number descents.
- **N1:** Dual Python (`Fraction`) and standalone C11 (`__int128`) verifiers that reconstruct the entire 514-row (`22,357`-byte) certificate independently through disjoint paths (Euler criterion vs reciprocity, affine vs projective addition, local projective charts vs primitive pairs) with strict byte-for-byte transcript parity.

## Key Verified Invariants
- **514-row catalogue across eight Cremona models:** 350 finite-field pairs for $5\\le p\\le 199$ (209 cyclic, 141 noncyclic, 101 supersingular, 42 signed CM norm identities, anomalous $a_p=1$ on `11a1`@5 and `37a1`@53,127, $a_p^2\\le 4p$ throughout), all 13 rational $j$-invariants with enclosing rational intervals, 50 Kodaira reduction records, Mordell-Weil ranks 1–3 (`37a1`, `389a1`, `5077a1`) reduced to $-3\\le x\\le 3$, and congruent-number descent deciding all 46 candidate squareclasses for areas 1–3 (rank 0) and 5–7 (rank 1).
- **Controls and source mutations:** 526/526 certificate corruptions rejected, 128/128 paired source mutations detected across `-I -B`, `-I -O -B`, `-I -B -W error`, C11 `-O3`, and ASan/UBSan, plus 1,658 additional finite reductions and 10,560 local variable changes verified across three isolated replays.
- **Integrity:** `SHA256SUMS` (39 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- Both CLI verifiers certify the fixed 514-row catalogue under `__int128` bounds (especially on quartics, products, and translations) rather than arbitrary curve inputs.
- Open next steps: parameterized height-pairing interval certificates for rank $\\ge 4$ curves and 3-isogeny descent witnesses.
""",
    },
    {
        "slug": "Foundation-0/modular-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5c-modular-certs",
        "sha": "25d48a1e96477884035f44332317e6a7acbd7637",
        "desc": "Exact rational and multi-limb integer certificates for SL2(Z) words, positive binary quadratic forms, Eisenstein series, Ramanujan tau, and partition congruences.",
        "issue_title": "Verified Baseline: SL2(Z) Words, Binary Quadratic Classes, Modular Fourier Identities, and Partition Congruences (N0/N1)",
        "issue_body": """Checking the $q^{40}$ coefficient of $T_7\\Delta$ requires $\\tau(280)$ directly because 7 divides the index, so every intermediate recurrence and multiplicative relation leaves an exact integer trace (`-6,832,194,969,600`). Verified on `main` at commit `25d48a1e96477884035f44332317e6a7acbd7637` (MIT).

## Novelty Scope (Law 4)
- **N0:** Matrix decompositions in $SL_2(\\mathbb{Z})$, primitive positive binary quadratic class numbers across 12 discriminants, weight 4–12 Eisenstein relations, Hecke action and Ramanujan bounds on $\\Delta$, the $j$-invariant Laurent expansion, $\\tau(n)\\equiv\\sigma_{11}(n)\\pmod{691}$, and Ramanujan partition congruences mod 5, 7, 11 plus mod-13 non-congruence witnesses.
- **N1:** Dual exact verifiers — rational/unbounded-int Python and standalone C11 using `__int128` plus checked base-$10^9$ limbs — sharing a 16,430-byte, 832-record certificate paired with arithmetic and guard-deletion mutants.

## Key Verified Invariants
- **832 verified arithmetic records:** 8 $SL_2(\\mathbb{Z})$ words with $S^2=(ST)^3=-I$; 20 primitive forms and 40 reductions across 9 class-number-1 discriminants plus $h(-23)=3$, $h(-31)=3$, $h(-47)=5$; Eisenstein series through degree 60; $\\tau(1)\\dots\\tau(280)$ cross-checked by binomial product, Jacobi's 8th power, and log-derivative; 160 Hecke equations ($p=2,3,5,7$), 1,183 coprime multiplicative pairs, and $\\tau(p)^2\\le 4p^{11}$ through $p=37$; $j$-expansion $-1\\dots 40$ with $j\\Delta=E_4^3$; and partitions $p(0)\\dots p(150)=40{,}853{,}235{,}313$ with 13 least mod-13 counterexamples.
- **Replay, negative controls, and mutations:** 3 byte-identical isolated replays (`-I -B`, `-I -O -B`, `-I -B -W error`) and both C11 builds (`-O3`, ASan/UBSan); 24 unit tests; 7 valid controls accepted and 1,064 damaged documents rejected (including all 832 single-record deletions); 152/152 arithmetic mutants and 6/6 guard mutants with matched forgeries killed.
- **Integrity:** `SHA256SUMS` (24 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- Python APIs support arbitrary-size matrix decomposition, form reduction, and series generation, whereas the C11 verifier checks the fixed 832-record certificate profile.
- Open next steps: higher-power partition congruence certificates ($5^2, 7^2, 11^2$) and half-integral weight modular form witnesses.
""",
    },
    {
        "slug": "Foundation-0/polytope-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5d-polytope-certs",
        "sha": "569ac6dc317186d576ead99362eee535f8fb64a6",
        "desc": "Exact rational and integer certificates for convex polytope duality, lattice polygons, Ehrhart polynomials, and Klee-Minty simplex walks in Python and C11.",
        "issue_title": "Verified Baseline: Convex Polytope Duality, Ehrhart Polynomials, and Klee-Minty Simplex Walks (N0/N1)",
        "issue_body": """Facet incidence sets the $f$-vector, unit-scale lattice counts hide unbounded Reeve volumes, and pricing units alone turn a 1-pivot optimum into a 63-step walk along a 64-vertex cube — keeping those three structures separate in exact rational arithmetic avoids conflating combinatorial and metric geometry. Verified on `main` at commit `569ac6dc317186d576ead99362eee535f8fb64a6` (MIT).

## Novelty Scope (Law 4)
- **N0:** Euler-Poincaré and Dehn-Sommerville face/h-vector identities, Gale evenness on cyclic 4-polytopes, golden-ratio metric regular solids, Pick's formula and Ehrhart reciprocity (including Reeve tetrahedra), and reflected-Gray Dantzig simplex paths with explicit dual certificates.
- **N1:** Independent Python (`Fraction`) and standalone C11 (`__int128`) engines regenerating all 869 records (`37,456` bytes) byte-for-byte without executable fields or floating-point tolerances, paired with computational and input fault suites.

## Key Verified Invariants
- **869 geometric, lattice, and LP records:** 15 polytopes in dimensions 2–4 (Platonic solids with $\\varphi$-metric checks, square pyramid violating simplicial symmetry, 5/8/16/24-cells, and cyclic $C_4(6),C_4(7),C_4(8)$ matching Gale evenness across all 64 edges), 4 Pick lattice polygons, 14 Ehrhart polynomials (unit simplices/cubes/cross-polytopes for $d=2..4$ and 5 Reeve tetrahedra $r=1,2,3,5,7$ with $L(1)=4, I(1)=0$ at volumes $r/6$), and 4 simplex walks ($d=3..6$: Dantzig visits $7,15,31,63$ steps vs 1 alternate pivot, dual gap 0).
- **Replay and mutation gates:** Three fresh-directory replays across four isolated Python flag sets (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) and both C11 builds (`-O3`, ASan/UBSan) match byte-for-byte; 319/319 computational source faults and 216/216 input changes caught across all three engines.
- **Integrity:** `SHA256SUMS` (23 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- C11 certifies the fixed 869-record corpus; Python `polytope.geometry` exposes exhaustive facet/vertex conversion for bounded full-dimensional small inputs in dimensions 2–4 (requiring an interior point for halfspaces).
- Open next steps: rational $h^*$-nonnegativity certificates for higher-dimensional reflexive polytopes and alternative-pivot LP walk witnesses beyond Dantzig pricing.
""",
    },
    {
        "slug": "Foundation-0/control-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5e-control-certs",
        "sha": "e65567a269658da488dcdd7f300154e20cfecc39",
        "desc": "Exact rational and checked-128-bit certificates for Routh-Hurwitz, Jury-Marden, Kharitonov interval stability, Kalman/PBH, Riccati equations, and bounded-real bounds.",
        "issue_title": "Verified Baseline: Polynomial Stability, Interval Boxes, Kalman/PBH, and Rational Riccati Witnesses (N0/N1)",
        "issue_body": """Rounding the companion entry $x=(4+2^{-55})/3$ of $s^3+3s^2+xs+4$ to binary64 flips the second Hurwitz determinant from $+2^{-55}$ to $-2^{-52}$, turning an exact stable plant unstable under finite precision; exact integer and `Fraction` certificates eliminate that ambiguity without root finding or frequency sweeps. Verified on `main` at commit `e65567a269658da488dcdd7f300154e20cfecc39` (MIT).

## Novelty Scope (Law 4)
- **N0:** Continuous- and discrete-time polynomial stability, Kharitonov interval boxes and affine segment dips, binary64 companion rounding reversals, Kalman/PBH controllability and observability obstructions, Ackermann pole placement, continuous/discrete rational Riccati witnesses, and strict bounded-real lemma bounds.
- **N1:** Dual Python (`Fraction`) and single-TU checked signed-`__int128` C11 verifiers over a 3,265-record rational wire corpus paired with 4,140 negative controls and 230 coordinate-specific source mutations.

## Key Verified Invariants
- **3,265 verified records across 13 schemas:** 1,587 CT (Routh vs Bareiss odd Hurwitz minors, 32 strictly stable) and 1,588 DT (Jury-Marden vs Cayley, 113 strictly stable) records covering 145 worked examples and a 3,120-point degree-1..4 coefficient grid; 6 Kharitonov boxes and an affine segment dipping to $-13/64$ between stable endpoints; $2^{-55}$ and $2^{-40}$ binary64 sign-reversal witnesses; 18 Kalman/PBH systems, 17 obstructions, and 21 Ackermann placements; 7 CARE + 7 DARE exact rational witnesses; and 8 bounded-real witnesses including slack $2^{-60}$.
- **Negative controls, replays, and mutants:** 4,140/4,140 negative controls rejected (3,264 false claims, 184 field omissions, 692 malformed); 230/230 source mutations detected across `-I -B`, `-I -O -B`, `-I -B -W error`, C11 `-O3`, and ASan/UBSan; 13 unit tests; and 3 fresh-directory replays.
- **Integrity:** `SHA256SUMS` (31 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- Wire records bound polynomial degree 1–10, box degree 1–8, and matrix dimensions 1–5 (with C rejecting signed `__int128` intermediate overflows); PBH requires rational-splitting spectra and continuous bounded-real assumes zero feedthrough.
- Open next steps: rational SOS/Lyapunov witnesses for irrational-spectrum systems and multi-channel H-infinity synthesis certificates.
""",
    },
    {
        "slug": "Foundation-0/p-adic-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs",
        "sha": "c54e73392309f50b135b916a339cdd27b25df80e",
        "desc": "Exact integer and rational witnesses for p-adic valuations, Newton polygons, Hensel lifting, Hilbert reciprocity, quadratic forms, and Dixon linear solving.",
        "issue_title": "Verified Baseline: p-Adic Valuations, Newton Polygons, Hensel/Teichmuller Lifts, and Dixon Solving (N0/N1)",
        "issue_body": """Floating-point partial pivoting on an integer multiple of the $13\\times 13$ Hilbert matrix suffered roughly 29% relative forward error in the included binary64 demonstration, whereas nine base-107 $p$-adic Dixon digits reconstruct the rational solution (common denominator 396) with zero residual. Verified on `main` at commit `c54e73392309f50b135b916a339cdd27b25df80e` (MIT).

## Novelty Scope (Law 4)
- **N0:** Non-Archimedean valuations and ultrametric triangles, the product formula, Newton polygons (Eisenstein and Dumas irreducibility), Strassmann root bounds, Hensel and Teichmüller lifting, Hilbert reciprocity over dyadic square classes, local obstructions in rational quadratic forms, and exact $p$-adic Dixon linear solving.
- **N1:** Disjoint Python (`int`/`Fraction`) and C11 (checked `__int128`, $<2^{62}$ wire bound) verifiers sharing zero verification code (hull construction vs supporting-line checks; Dixon correction vs prefix substitution) over a 3,010-record JSONL stream hashed with a single post-pass SHA-256 digest.

## Key Verified Invariants
- **3,010 verified JSONL records (`130,060` bytes, digest `528c105cdf24651923d5f613b3cd6821c3c2c6b99f606bb43e0fcca047b47b5b`):** 2,325 rational valuation/triangle records, 183 product-formula/primality records, 119 Newton polygons (155 edges, 53 Eisenstein and 71 Dumas successes), 90 Strassmann bounds, 107 Hensel lifts/obstructions, 52 Teichmüller sets (58,596 ordered products), 96 Hilbert reciprocity records (301 symbols across all dyadic pairs), 22 quadratic forms (11 primitive solutions, 11 obstructed), and 16 Dixon linear-system witnesses.
- **Extended cross-checks and mutation suite:** 2,066 further mathematical checks (including 720 split cubics, 257-digit Teichmüller lifts, 513-digit Newton precision, and 400-digit linear systems); 142/142 mutation checks (72 mathematical + 22 encoding corruptions + 24 Python + 24 C source predicates) across four isolated Python flag modes and C11 `-O3` / ASan+UBSan, plus signed-overflow boundary tests.
- **Integrity:** `SHA256SUMS` (34 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- Wire records restrict integers below $2^{62}$ so C arithmetic remains bounded; Python exposes arbitrary-precision lifts separately.
- Open next steps: full Hasse-Minkowski invariant certificates for higher-rank quadratic forms and multivariate Hensel lifting witnesses.
""",
    },
    {
        "slug": "Moissanite-Labs/sub2bit-mix",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w4h-sub2bit-mix",
        "sha": "9a2b2503cf960105ce25d1d1f233f18889e001f8",
        "desc": "Preregistered mixed-tier shifted-E8 allocation study at 2.05-2.75 bpw with matched scalar controls, Fisher/oracle diagnostics, and C11 AVX-512 VNNI decode.",
        "issue_title": "Preregistered Baseline: Mixed-Tier E8 Allocation at 2.35 bpw, Down-Sensitivity Bottleneck, and C11 Decode (N0/N1)",
        "issue_body": """Can calibration-only mixed-tier E8 allocation hold test perplexity below 55 at 2.35 bits per projection weight across a 30-layer decoder? It reached **69.63** at **2.349900 bpw** (against **80.48** for matched equal-byte scalar), beating every tested comparator per window except FP32 yet missing the registered `<55` PPL threshold even at 2.50 bpw. Verified on `main` at commit `9a2b2503cf960105ce25d1d1f233f18889e001f8` (MIT; adapted portions Apache-2.0).

## Novelty Scope (Law 4)
- **N0:** Negative preregistered test of mixed-tier shifted-E8 knapsack allocation across 210 projections (106,168,320 linear weights; 4,064 tokens across 32 disjoint windows per split) and quantitative isolation of why single-layer diagonal surrogates misallocate relative to token-coupled Fisher.
- **N1:** Frozen pre-test registration covering 22 arms, matched exact-byte scalar controls, validation-oracle diagnostic baselines, and a standalone C11 AVX-512 VNNI batch-1 A8 runtime verified for zero-ULP parity against NumPy with weight-free 3-mode replay.

## Key Verified Invariants
- **Preregistered perplexity outcomes (FP32 baseline 37.89682 test / 36.90742 val PPL):** Primary F235 scored **69.62695** test PPL at 2.349900 bpw (31,185,618 linear / 144,572,370 total bytes), winning 30/32 windows vs uniform-64 (87.66564), 31/32 vs uniform-32 (82.11654), 26/32 vs matched scalar S235 (80.47804), and 32/32 vs Q2_K (9050.77761), yet failing the registered `<55` PPL + 32/32 gate alongside F250 (65.06037 at 2.499871 bpw); validation-oracle O275 reached 58.21003 at 2.749900 bpw.
- **Bottleneck diagnosis:** `down` projections alone added 0.24729 val $\\Delta$NLL / 0.24874 KL (62.0% of the 55-PPL budget); token-coupled Fisher correlated 0.84115 with single-matrix validation gains vs 0.21085 for diagonal (which exaggerated `down` ~156x); exploratory R225 half-step scale learning rate eliminated F225's 3.91592-nat KL spike and cut test PPL from 87.02187 to 72.46936.
- **Native decode & weight-free audit:** C11 AVX-512 VNNI batch-1 A8 decode reached 30.24 / 73.68 / 81.04 full tok/s (1/4/8T, 7 shuffled rounds) with 0 bit / 0 ULP diff vs NumPy on 3-token traces, ASan/UBSan clean, 36 compiled C faults + 40 evidence mutations verified, peak RSS 581,076 KiB, and 3-mode weight-free audit digest `7047cc08c9b46c13bfa933bbe182504af0075c82dce114d137a3bb13643ae8d6` passed; `WEIGHTS=0`.

## Scope and Open Directions
- Re-running live inference or C source mutants requires private local inputs pinned only by SHA-256 digests in `results/inputs.json`; current calibration-scale fitting and single-layer additive knapsack cannot offset `down`-projection sensitivity and cross-layer interactions under 2.35 bpw.
- Open next steps: multi-layer blockwise scale/residual joint fitting under the same 2.35 bpw cap and step-size stabilization across budget tiers.
""",
    },
    {
        "slug": "Foundation-0/clifford-stabilizer-certs",
        "path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs",
        "sha": "0bb6460c70b148f036259d8f9c94b19afdd015a9",
        "desc": "Exact cyclotomic-ring and packed-tableau certificates for Clifford+T circuits, Bell/Tsirelson bounds, distance-3 stabilizer codes, and 256-qubit benchmarks.",
        "issue_title": "Verified Baseline: Cyclotomic Clifford+T Circuits, Tsirelson SOS Bounds, and Packed-Tableau Benchmarks (N0/N1)",
        "issue_body": """One hundred applications of $HT$ leave binary64 with a $3.14\\times 10^{-14}$ Gram residual and $1.54\\times 10^{-15}$ rad phase drift, while exact arithmetic over $\\mathbb{Z}[\\frac{1}{\\sqrt2}, i]$ holds unitarity residual at zero and pairs with packed 64-bit tableaux across 256 qubits. Verified on `main` at commit `0bb6460c70b148f036259d8f9c94b19afdd015a9` (MIT).

## Novelty Scope (Law 4)
- **N0:** Exact Clifford+T Born distributions and 7-gate CCZ/Toffoli phase-polynomial bounds, contextuality and Tsirelson $2\\sqrt2$ certification via an integral three-square sum of squares over $\\mathbb{Z}[\\sqrt2]$, projective Clifford orders (24 and 11,520), distance-3 stabilizer codes, and 64/256-qubit tableau simulation.
- **N1:** Disjoint Python (`int`/`Fraction`) and C11 (checked `__int128` + runtime AVX-512F / forced-scalar packed tableaux) verifiers producing a single post-pass SHA-256 digest (`34596d7bf75e65d842cab92fe361e06d1851aa8f3f98822f1a979a5a507d2557`) across a 38-record corpus with 118/118 mutation kill rate.

## Key Verified Invariants
- **36 theorem certificates and 2 tableau benchmarks:** 14 Clifford+T witnesses (magic-state rank, CCZ/Toffoli 7-gate optimum, Ross-Selinger-style $<1/16$ operator-norm rotation bounds, 100-step $HT$ product), 6 contextuality/Bell witnesses (magic square $5/6$ vs $6/6$, GHZ 2 vs 4, CHSH $2\\sqrt2$ SOS identity, PR-box 4), 8 Pauli/Clifford group witnesses, 8 state/code witnesses (5-qubit, Steane, Shor, and rotated surface encoders checked over 1,017 weight-1/2 errors), and 640/2,560-gate benchmarks on 64 and 256 qubits.
- **Mutation and performance gates (CPU-only, `OMP_NUM_THREADS=1`):** 4 isolated Python flag modes + both C11 builds (`-O3`, ASan/UBSan) plus forced scalar match every digest; 118/118 mutants killed (90 record/framing + 14 Python + 14 C); C11 AVX-512F executes the full corpus in 8.06 ms vs 879.91 ms Python (`109.23x`, up to `223.51x` at 256 qubits; peak RSS 21,044–30,360 KiB).
- **Integrity:** `SHA256SUMS` (29 entries) verified; `WEIGHTS=0`, CPU-only.

## Scope and Open Directions
- Verifies the fixed 38-record inventory under 1 MiB/line and signed `__int128` overflow bounds (with separate boundary checks up to a 1,024-gate circuit).
- Open next steps: fault-tolerant lattice-surgery syndrome extraction witnesses and stabilizer-rank decomposition certificates for larger $T$-count circuits.
""",
    },
]

def run(cmd, cwd=None, check=False):
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if check and res.returncode != 0:
        raise RuntimeError(f"Command {cmd} failed ({res.returncode}): {res.stdout}\n{res.stderr}")
    return res

# Hygiene guard before publishing anything external
import re
BAD_RE = re.compile(r"(/home/|Track S\d+|Wave \d+|EXP-Q\d+|SOP-\d+|CS-\d+|LPI-\d+|AUDIT-\d+|#75\d\d|\b(?:qwen|smollm|llama|mistral|deepseek|openai|anthropic|claude|gemini|grok)\b)", re.I)

for r in REPOS:
    for field in ("desc", "issue_title", "issue_body"):
        m = BAD_RE.search(r[field])
        if m:
            raise ValueError(f"Hygiene leak in {r['slug']} {field}: {m.group(0)}")

results = []
for r in REPOS:
    slug = r["slug"]
    path = Path(r["path"])
    print(f"=== Processing {slug} ===", flush=True)

    # 1. Verify SHA256SUMS & local HEAD
    run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=path, check=True)
    head = run(["git", "rev-parse", "HEAD"], cwd=path, check=True).stdout.strip()
    if head != r["sha"]:
        raise RuntimeError(f"{slug}: HEAD {head} != expected {r['sha']}")

    # 2. Check or create GitHub repo
    view = run(["gh", "repo", "view", slug, "--json", "url,isPrivate"])
    if view.returncode != 0:
        run([
            "gh", "repo", "create", slug,
            "--public",
            "--description", r["desc"],
        ], check=True)
        view = run(["gh", "repo", "view", slug, "--json", "url,isPrivate"], check=True)
    repo_info = json.loads(view.stdout)
    if repo_info["isPrivate"]:
        raise RuntimeError(f"{slug} is private!")
    repo_url = repo_info["url"]

    # 3. Configure origin remote safely & push main
    expected_remote = f"https://github.com/{slug}.git"
    rem = run(["git", "remote", "get-url", "origin"], cwd=path)
    if rem.returncode != 0:
        run(["git", "remote", "add", "origin", expected_remote], cwd=path, check=True)
    elif rem.stdout.strip() != expected_remote:
        raise RuntimeError(f"{slug}: unexpected origin {rem.stdout.strip()}")

    run(["git", "push", "-u", "origin", "main"], cwd=path, check=True)

    # 4. Check code-scanning default setup state
    cs = run(["gh", "api", f"repos/{slug}/code-scanning/default-setup", "--jq", ".state"])
    cs_state = cs.stdout.strip() if cs.returncode == 0 else "not-configured"

    # 5. Open Breakthrough Tracker #1 issue if none exists
    existing_issues = json.loads(run(["gh", "issue", "list", "-R", slug, "--state", "all", "--json", "number,url,state"], check=True).stdout)
    if existing_issues:
        issue_url = existing_issues[0]["url"]
        issue_num = existing_issues[0]["number"]
    else:
        cr = run([
            "gh", "issue", "create",
            "-R", slug,
            "--title", r["issue_title"],
            "--body", r["issue_body"],
        ], check=True)
        issue_url = cr.stdout.strip().splitlines()[-1]
        issue_num = int(issue_url.rstrip("/").split("/")[-1])

    results.append({
        "slug": slug,
        "url": repo_url,
        "sha": head,
        "isPrivate": repo_info["isPrivate"],
        "code_scanning": cs_state,
        "issue_num": issue_num,
        "issue_url": issue_url,
    })
    print(f"  OK: {repo_url} @ {head[:12]} | issue #{issue_num}: {issue_url} | code_scanning={cs_state}", flush=True)

print("SUMMARY_JSON_START")
print(json.dumps(results, indent=2))
