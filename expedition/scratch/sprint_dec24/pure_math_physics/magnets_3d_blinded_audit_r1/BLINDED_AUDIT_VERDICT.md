VERDICT: PASS_WITH_FIXES

# Blinded audit r1 — exact-rational cluster lower bounds for 3D spin-1/2 magnets

Audited snapshot: `~/.cache/aletheia-snaps/magnets_3d_blinded_r1` (read-only, never modified)
Audit directory: `~/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1`
Date: 2026-12-30. Python 3.14.8, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`.

## 0. Bottom line

* I found **no mathematical or verification-soundness defect.** All 24 certificate files and all 40 lower-bound proofs were re-proved by my own pure-stdlib verifier, which shares no code with the candidate and uses `int`/`Fraction` only. The same holds for all 24 upper endpoints. Every L ≤ U holds exactly.
* My independent counts match the candidate's claims exactly: **24 certificates, 40 proofs, 455 blocks, 15737 pivots, 32 zero pivots, largest block 142, payload 144,023 bytes, 7 N0 + 17 N1.**
* The candidate verifier rejected all 68 of my adversarial tests where rejection was expected, and accepted the cases that should be accepted. Its own suite kills 688/688 mutations. All replays are byte-identical under the three interpreter flag sets, with zero stderr.
* The fixes listed are robustness, documentation and packaging items (B1–B2 recommended before shipping, N1–N8 notes). None changes a number or a proof. A unified diff is in `candidate_hardening.patch`. With the patch applied and the manifest resealed, verify stdout stays byte-identical (`1697adf5…3350`).

## 1. Snapshot integrity and replay

| Item | Result |
|---|---|
| `sha256sum -c SHA256SUMS` (in snapshot) | 33/33 OK, no unlisted files |
| sha256 of `SHA256SUMS` | `b92cef89b296d38cd849bf2405b42bbfc72512ea413d00303d2500a4bb486883` |
| sha256 of `R4.json` | `48b216ad84983e0cbd5e3eb0b4bf94fd7b1d7416fb7f6e81faa871602e511d5e` |

| Program | Flags | rc | stderr bytes | stdout sha256 (bytes) |
|---|---|---|---|---|
| verify_3d_magnets.py | `-I -B` | 0 | 0 | `1697adf5a9ae819eaa1702e5f1568625b489b46f3c11c762740226a1f2563350` (5205) |
| verify_3d_magnets.py | `-I -O -B` | 0 | 0 | identical |
| verify_3d_magnets.py | `-I -B -W error` | 0 | 0 | identical |
| mutate_3d_magnets.py | `-I -B` | 0 | 0 | `8c1e82d92a42c997b35725d864a723f8bb5a82cf7a5c1e822185c08457e1013b` (711) |
| mutate_3d_magnets.py | `-I -O -B` | 0 | 0 | identical |
| mutate_3d_magnets.py | `-I -B -W error` | 0 | 0 | identical |
| replay_3d_magnets.py | each of the 3 flag sets | 0 | 0 | `{"byte_identical":true,"manifest":"ok","receipt_sha256":"48b216ad…1d5e","runs":6,"status":"ok"}` |

* Both stdout hashes match the `R4.json` receipt. `mutate`: **688 attacks, 688 killed, 0 survivors**, `log_sha256 d6197aec…850b`.
* **Zero floats in the verification path:**
  * Static: the AST scan of `verify/mutate/replay/report` finds no float literal, no `float()` call and no `assert`. Floats appear only in the optional search code of `generate_3d_magnets.py`, which is outside the proof path.
  * Dynamic: `float_trace_candidate.py` used `sys.monitoring` to inspect every Python function return in `verify_3d_magnets.py`, checking each return value and all frame locals. It covered **7,998,025 returns with 0 float hits** in a full verification run. Every true division there acts on a `Fraction`.
* **Zero bare asserts:** confirmed by AST (0 in all 5 candidate programs). All gates go through `check()` and raise `Invalid`.

## 2. Independent verification (`independent_audit_3d_magnets.py`)

Run: `python3 -I -B independent_audit_3d_magnets.py` takes 23 min 19 s and prints `STATUS: INDEPENDENT VERIFICATION PASSED`. The log is in `logs/independent_run.log` and the machine summary in `logs/independent_summary.json`.

The verifier never imports, executes or `runpy`-loads candidate code; it only reads the JSON certificates. Its own AST float/assert scan (`--self-float-scan`) is empty.

### 2.1 Crystallography from first principles

* **Pyrochlore.** Generated as the **midpoints of diamond-lattice bonds** (diamond cube 8, map x = ((1,1,1) − m)/2). It has 16 sites per cube of side 4, with shells (d², z) = (2,6), (6,12), (8,12). So J₂ is the d² = 6 shell (√3 · NN) with coordination 12.
* **Breathing A/B** is defined independently of the candidate's "even box" rule. An NN bond is A if the tetrahedron containing it is centred on the F₈ diamond sublattice, and B otherwise. Every site has exactly 3 A + 3 B bonds.
* **Hyperkagome.** I enumerated all 3/4 depletions of the pyrochlore cube that remove one site per tetrahedron: there are 24, with symmetry orders {16, 24, 48}. Exactly 8 of them have the chiral cubic point group O (order 24, all det R = +1, i.e. P4₁32/P4₃32).
  * The published coordinate set (Parymuda et al. Eq. (1) × 4) used by the candidate is **congruent to one of them**.
  * Its own symmetry group has order 24 and is all-proper.
  * The shortest non-triangle chordless loop is the **decagon** (10 through each site), which is the hyperkagome fingerprint.
* **SC** shells: (1,6), (2,12). **FCC** (x+y+z even) shells: (2,12).
* **Space groups** were found by brute force over all 48 signed permutations and **all** translations in Z_m³, not just basis translations. Orders mod cube translations: pyro **192**, breathing **96**, hyper **24**, SC **48**, FCC **192**. These equal the candidate's `motions`.
* **Bond metadata** recounted on the candidate tori: pyro 1536 A / 1536 B / 6144 J₂; hyper 1536; SC 648 / 1296; FCC 5184. All match each certificate.

### 2.2 Infinite-lattice covering: three independent formulations, all 40 proofs pass

* **A.** Sum over G of (b/|G|)·K_g, tallied per translation class of unordered pairs (site residue, full displacement), compared with the target H for every class. This includes inactive shells (J₂ = 0 must vanish) and every non-bond pair (signed internal weights must cancel).
* **B.** Space-group orbit sums: for every pair orbit O, b·Σ_{(i,j)∈O} q_ij / |O per cell| = J_O. All Hamiltonian orbits are hit and all other orbits vanish.
* **C.** Explicit operator identity on a finite torus chosen **independently** of the candidate's sizes: L = 12 or 16 for pyro/hyper, 7, 9 or 11 for SC (including odd tori), 8, 10 or 12 for FCC.
  * The torus Hamiltonian comes from an independent minimum-image scan, and every image is checked to be injective with no alias.
  * #images · (b/|G|) = N on every torus, so H/N ≥ L follows.
* Breathing certificates (B02/B05/B08) are checked with the A/B-preserving group. Covers for J10/J25/Jm25 include the J₂ classes (144 translation classes). Signed in-cluster couplings are present, e.g. a −1/250000 NN weight in P12, and are handled correctly by all three methods.

### 2.3 SU(2) sector reduction

* K contains only isotropic S_i·S_j terms, as the format allows nothing else. I checked **[K, S⁻_tot] = 0 exactly on all 2ⁿ basis states for all 40 clusters**, including Jm25 (J₂ < 0) and all clusters with signed couplings. So every multiplet meets minimal |S_z|, and the reduction is sound regardless of sign.
* **Full-Hilbert-space cross-check: zero missed sectors.**
  * The 28 proofs with n ≤ 10 were checked densely in **every S_z sector**, which covers all 2ⁿ states (12,152 states in total), with my own Bareiss.
  * The 12 proofs with n = 12, 13 were checked in **every S_z ≥ 0 sector** using my own symmetry blocks. S_z < 0 follows by the exact global spin-flip symmetry.
  * K − L ⪰ 0 holds everywhere. So the bounds do not rely on the SU(2) argument at all.

### 2.4 Symmetry blocks and exact PSD

* I rebuilt the candidate's P with my own code from the certificate generators: character columns of the commuting-involution group plus spin flip for even n, then `split` refinement by ±1 eigenspaces with a Gram–Schmidt fallback. For every proof:
  * PᵀP has a strictly positive diagonal and is orthogonal across **all** columns, globally.
  * The dimension sum is exactly C(n, ⌊n/2⌋).
  * The exact rational residual K·v − Σ_j (⟨v_j,Kv⟩/⟨v_j,v_j⟩)·v_j is **identically zero** for every column, so there is zero off-block leakage.
* PSD of Pᵀ(K − L)P was proved per block with my own **full-matrix fraction-free Bareiss**. At a zero pivot, both the remaining row **and** the remaining column must vanish. For n ≤ 10 blocks, an independent **Fraction LDLᵀ** was run as well and agreed on PSD status, nullity and rank in every block.
* The block structure (char label, dim, nullity) **matches every certificate block exactly**. Totals: **455 blocks, 15,737 pivots, 32 zero pivots, max block 142.**

### 2.5 Upper endpoints (independent reconstruction)

* **Pyrochlore (P, B, J; 10 certificates).**
  * My own exhaustive search finds 192 regular planar hexagons in the periodic (8,8,12) box. My own exact-cover backtracking finds a tiling by **32 disjoint hexagons**, each with strictly alternating A/B bonds.
  * Each ring state is checked to be spin-reversal odd, so ⟨S^z_i⟩ = 0 at every site, and ⟨S^±⟩ = 0 by fixed S_z. Inter-ring correlations therefore vanish.
  * U = E_ring/6 is computed with my own matrix elements, including the J₂ chords (i,i+2). It equals every certificate's `upper`.
  * Sanity check: U(P) = −370581/793316 lies above the exact single-hexagon optimum (−2 − √13)/12 (Kránitz–Penc Eq. (63)), by about 1.6·10⁻⁷. Exactly: 13 − (−12U − 2)² = 541908/39334392241 > 0.
* **Hyperkagome.** My own backtracking finds a periodic NN perfect matching, so U = −3/8.
* **SC and FCC.** Product dimer states with amplitudes 1 and −t, oriented Néel, stripe or type-I. Energies were computed by direct infinite-lattice bond enumeration on a periodic window. They equal every certificate `upper`; for example S00 = −31623/40804 and FCC/S50 = −1483/2738.
* **L ≤ U** holds exactly for all 40 proofs.

### 2.6 Per-proof results

| ID | motif | n | L | blocks | pivots | null | full-space check | cover | U |
|---|---|---|---|---|---|---|---|---|---|
| B02 | tree | 10 | -38795787/100000000 | 16 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -12933999/34299220 |
| B02 | hour | 7 | -3880627/10000000 | 4 | 35 | 0 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -12933999/34299220 |
| B05 | tree | 10 | -5476177/12500000 | 16 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -8465277/21646544 |
| B05 | hour | 7 | -43861881/100000000 | 4 | 35 | 0 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -8465277/21646544 |
| B08 | tree | 10 | -25415199/50000000 | 16 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -19312803/45244280 |
| B08 | hour | 7 | -50860193/100000000 | 4 | 35 | 0 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -19312803/45244280 |
| F04 | tet | 4 | -3/2 | 4 | 6 | 2 | dense, all 2^4 states | A,B,C ✓ (torus L=8) | -1483/2738 |
| F06 | oct | 6 | -3/2 | 12 | 20 | 1 | dense, all 2^6 states | A,B,C ✓ (torus L=10) | -1483/2738 |
| F10 | pyr | 10 | -104162147/100000000 | 8 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=10) | -1483/2738 |
| F13 | shell | 13 | -437501/500000 | 16 | 1716 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=10) | -1483/2738 |
| F13 | prism | 12 | -200149/200000 | 8 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=12) | -1483/2738 |
| H03 | tri | 3 | -1/2 | 2 | 3 | 2 | dense, all 2^3 states | A,B,C ✓ (torus L=12) | -3/8 |
| H09 | wind | 9 | -47300401/100000000 | 8 | 126 | 0 | dense, all 2^9 states | A,B,C ✓ (torus L=12) | -3/8 |
| H09 | loop | 10 | -1411077/1562500 | 8 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=16) | -3/8 |
| H13 | branch | 13 | -464379/1000000 | 41 | 1716 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=16) | -3/8 |
| H13 | loop05 | 12 | -561099/1000000 | 8 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=16) | -3/8 |
| J10 | tree | 10 | -28851753/50000000 | 8 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -39589409/88632040 |
| J10 | hour | 7 | -3/5 | 4 | 35 | 5 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -39589409/88632040 |
| J25 | tree | 10 | -67249947/100000000 | 8 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -19113/45776 |
| J25 | hour | 7 | -3/4 | 4 | 35 | 4 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -19113/45776 |
| Jm25 | tree | 10 | -70973579/100000000 | 8 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -17725005/34032016 |
| Jm25 | hour | 7 | -72955451/100000000 | 4 | 35 | 0 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -17725005/34032016 |
| P04 | tet | 4 | -3/4 | 4 | 6 | 2 | dense, all 2^4 states | A,B,C ✓ (torus L=12) | -370581/793316 |
| P07 | hour | 7 | -9/16 | 4 | 35 | 9 | dense, all 2^7 states | A,B,C ✓ (torus L=12) | -370581/793316 |
| P10 | tree | 10 | -56241679/100000000 | 16 | 252 | 0 | dense, all 2^10 states | A,B,C ✓ (torus L=12) | -370581/793316 |
| P12 | hex012 | 12 | -14059891/25000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=12) | -370581/793316 |
| S00 | star | 7 | -1 | 8 | 35 | 1 | dense, all 2^7 states | A,B,C ✓ (torus L=9) | -31623/40804 |
| S00 | cube | 8 | -24100447/20000000 | 16 | 70 | 0 | dense, all 2^8 states | A,B,C ✓ (torus L=7) | -31623/40804 |
| S00 | box | 12 | -54193497/50000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=9) | -31623/40804 |
| S04 | square | 4 | -9/8 | 4 | 6 | 2 | dense, all 2^4 states | A,B,C ✓ (torus L=7) | -1011/2312 |
| S08 | cube | 8 | -46233641/50000000 | 16 | 70 | 0 | dense, all 2^8 states | A,B,C ✓ (torus L=7) | -1011/2312 |
| S20 | twins | 12 | -71697449/100000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=11) | -259/520 |
| S20 | cube | 8 | -19322941/20000000 | 16 | 70 | 0 | dense, all 2^8 states | A,B,C ✓ (torus L=7) | -259/520 |
| S25 | twins | 12 | -35223659/50000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=11) | -1011/2312 |
| S25 | box | 12 | -638793/800000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=9) | -1011/2312 |
| S30 | twins | 12 | -222481/312500 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=11) | -3079/6760 |
| S30 | cube | 8 | -9/10 | 16 | 70 | 1 | dense, all 2^8 states | A,B,C ✓ (torus L=7) | -3079/6760 |
| S50 | twins | 12 | -84464921/100000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=11) | -1483/2738 |
| S50 | cube | 8 | -1 | 16 | 70 | 3 | dense, all 2^8 states | A,B,C ✓ (torus L=7) | -1483/2738 |
| S50 | box | 12 | -4232443/5000000 | 16 | 924 | 0 | all Sz≥0 sectors, own blocks | A,B,C ✓ (torus L=9) | -1483/2738 |

Totals: 40 proofs; 455 blocks; 15,737 pivots; 32 zero pivots; 28 dense full-2ⁿ proofs covering 12,152 states; 12 all-sector symmetry-block proofs.

## 3. Line-by-line soundness review of `verify_3d_magnets.py`

* **Sound core.**
  * The verifier ignores the certificate's proof digests for soundness. It **regenerates** P, Pᵀ(K − L)P and the full fraction-free LDLᵀ from `terms` and `lower`, then compares digests afterwards. So PSD does not depend on hash security, as the report states.
  * `ldl` is correct. It maintains the upper triangle, the Schur invariant is a/(den·prev), it rejects negative pivots, and it rejects zero pivots with a nonzero remaining row (the column is equal by the explicit symmetry check). An inexact division fails closed.
  * `spectrum` checks that HP stays in each block's span on all configurations; leakage and residual checks run against disjoint-support ±1 columns. The `split` refinement is re-validated a posteriori by the same residual check.
  * `cover` keeps the full displacement, so the identity is genuinely infinite-lattice. Its `bond alias` and `injective cluster` gates make the periodic expansion faithful.
  * The breathing filter (image of the origin A-tetrahedron must be A) is sufficient, because the tetrahedron-adjacency (diamond) graph is connected and bipartite.
* **No vacuous pass found.** A missing basis state is caught by the `dimension` gate, and a rank-deficient split by `split dimension` / `basis Gram`. An unordered or degenerate cluster, a zero weight or an unused spin each hit an explicit gate.
* **Parser.** Canonical-JSON byte equality, ASCII only, no floats/NaN/Infinity, no duplicate keys, and a strict canonical rational regex (`+`, spaces, `_`, `0x`, Unicode digits, `1/0`, `-0` and `2/4` are all rejected).
  * One leak (**B1**): a >4300-digit integer raises `ValueError` from CPython's int-string limit inside `parse()`, outside the `Invalid` gate. `main()` maps it to `status: invalid` (exit 1), so this fails closed. But library callers, including `mutate_3d_magnets.py`, which catches only `Invalid`, would crash instead of recording a gated rejection.
* **Trust model (N1).** `SHA256SUMS` is self-sealed. `verify` binds `R4.json` only through that manifest, so `R4.json` tampering plus a resealed manifest still passes `verify`. `replay` catches it (`R4 mismatch`), as I demonstrated. Prose in the report is not machine-bound to the certificates. The report already says the manifest "does not authenticate its publisher"; the SHA256SUMS digest above serves as an out-of-band anchor.

## 4. Adversarial attacks (68 tests, all with the expected outcome)

Run: `python3 -I -B independent_audit_3d_magnets.py --attacks`. It works on a temporary copy under the audit directory, which is deleted afterwards. Full records are in `logs/attacks.json`; the run log is `logs/attacks_run.log`.

| # | Attack class | Count | Result |
|---|---|---|---|
| 1 | Tiny violation L + 10⁻¹² on saturated controls (P04, P07, H03, F04, S00). Fed straight to `spectrum`; independent dense truth says false. | 5 | all rejected (`negative pivot`) |
| 2 | L + 10⁻¹² on non-saturated P10. Still a true bound. | 1 | rejected by digest gate (`proof D`); correct, since proofs are pinned |
| 3 | Non-symmetry generator; 3-cycle as split | 2 | rejected (`symmetry`) |
| 4 | **False bound** (true min + 10⁻⁹) combined with each of the 21 nontrivial involutive automorphisms of the hourglass as an extra split, plus non-commuting split generators (tests rank-deficient or missing-sector splitting) | 22 | all rejected (`negative pivot`) |
| 5 | LDL: zero pivot with nonzero trailing entry; Schur zero pivot with coupling; negative pivot; PD control | 4 | 3 rejected (`nonzero null row` ×2, `negative pivot`); PD control accepted |
| 6 | Breathing A↔B swap (inverted B05 tree); B coupling altered | 2 | rejected (`infinite cover`, `couplings`) |
| 7 | Inactive J₂-shell leak +10⁻⁶ (P10) | 1 | rejected (`infinite cover`) |
| 8 | Lattice multiplicity: image_weight metadata, all weights ×2, off-lattice site | 3 | rejected (`cover metadata`, `infinite cover`, `lattice site`) |
| 9 | Variational state: all-zero amplitudes; broken spin reversal; amplitudes ×2 (same state); U − 10⁻¹²; t = 2; wrong FCC pattern | 6 | 5 rejected; ×2 rescale accepted (correct, since the Rayleigh quotient is scale-invariant) |
| 10 | L > U (sandwich) | 1 | rejected (`sandwich`) |
| 11 | Rational parser (9 strings) and JSON parser (−0.0, 1e400, Infinity, BOM, trailing space) | 14 | all non-canonical inputs rejected; `-3/4` accepted |
| 12 | 5000-digit JSON integer | 2 | `parse()` raises raw `ValueError` (B1); program level fails closed (`status: invalid`) |
| 13 | `R4.json` tamper without reseal, with reseal → verify, with reseal → replay; report decimal falsified + reseal | 4 | hash reject; verify accepts (N1, by design); **replay rejects (`R4 mismatch`)**; prose not bound (N1) |
| — | Positive control (unmodified P07) | 1 | accepted |

**No attack obtained acceptance of a false inequality, a wrong cover, a wrong upper endpoint or a non-canonical certificate.**

## 5. Prior art, normalization and novelty

* **Units.**
  * H = Σ_{unordered bonds} J S_i·S_j with S = σ/2, energies per spin. This matches Kránitz–Penc (KP) Eq. (4)/(11) and all comparison sources. Every Anderson baseline in the ledger was recomputed exactly and all 24 "L − Anderson" entries match:
    * tetrahedron −3/4, or −3(1+B)/8 for breathing;
    * tetrahedron plus independent J₂ bonds, −3/4 − 9j/2 for j ≥ 0 and −3/4 + 3j/2 for j < 0;
    * triangle −1/2;
    * star −1 / plaquette envelope;
    * FCC tetrahedron −3/2.
  * All 43 "C − L" differences in the report and the KP cactus/crown differences (58691/25000000 and 314091/25000000) were recomputed exactly; there were 0 discrepancies. **L ≤ C holds for every comparison.**
* **Literature values checked against primary sources.**
  * KP (arXiv:2601.07800): hourglass exactly −9/16 at J′ = 3/8 (Eq. 16); crown −0.549832(8) (Eq. 64), constrained crown −0.550158(2) (Eq. 67), cactus −0.560048(7) (Eq. 68), supertetrahedron −0.681155 (Eq. 69), bare hexagons ≈ −0.467 (Eq. 63).
  * Schäfer −0.489472(8) and NLCE −0.4917(5); Hagymási −0.490(6); Astrakhantsev −0.477(3); Cheng–Li −0.4827/−0.4846; Schick CCM −0.7267(3) (Eq. 36); Farnell CCM −0.9024 with p = z₂J₂/(z₁J₁); Lawler ≈ −0.424; Bergholtz −0.430115; Hutak −0.441 to −0.435.
  * Pohle −0.4921(4) is consistent, but its "Eq. (S32)" location could not be confirmed (N4).
* **KP 16/18-site comparison.** It is correctly disclosed that P12 (−0.562396) is **weaker** than KP's numerical cactus (−0.560048) and crown (−0.549832). KP gives no breathing, J₂-only, hyperkagome, SC or FCC bounds. Its further-neighbour optimized values (Table V) are for the different J₂ = J₃b line, which the prior-art ledger states correctly.
* **Novelty classification is honest and conservative.**
  * N0 is used for all elementary or known values (P04, P07 hourglass, H03, S00 star, S04, F04, F06).
  * N1 is "provisional, relative to the named control", and no N2 or priority claim is made.
  * A separate literature search found no published rigorous lower bound stronger than the N1 values for SC, FCC, hyperkagome, breathing pyrochlore or J₂-only pyrochlore. The only 3D rigorous work found is KP, on the uniform and J₂ = J₃b pyrochlore. Absence of evidence is not proof, as the candidate itself says.
  * Presentation caveat: **B2** below.

## 6. Required fixes (B) and notes (N)

None affects soundness. Patches are in `candidate_hardening.patch` (unified diff against snapshot files). Applying it changes manifest-sealed files, so `SHA256SUMS` must be resealed. I verified that verify stdout stays byte-identical after applying the patch and resealing.

* **B1 (verifier robustness).** `parse()` lets non-`Invalid` exceptions escape: `ValueError` from the int-digit limit, and `RecursionError` from deep nesting. Fix: re-raise `Invalid`, and map `UnicodeError`/`ValueError`/`RecursionError` to `Invalid("malformed JSON")`. This is patched and tested: a 5000-digit integer and 10⁵-deep nesting now both give `malformed JSON`.
* **B2 (report honesty and wording).** The headline "L − Anderson" column uses a deliberately weak elementary reference for the J rows (tetrahedron plus independent J₂ bonds). That gives 0.62 and 1.20 for J10 and J25 and overstates progress. The informative control for B and J rows is the same-suite hourglass replay (gains 0.000105 to 0.077501). Also, "largest relative change" is an absolute gain. Patch adds the explanation and corrects the wording.
* **N1 (trust model).** `SHA256SUMS` is unauthenticated and self-sealed. `verify` does not bind `R4.json` semantics; only `replay` does. Publish the SHA256SUMS digest out of band (given above) or sign it.
* **N2.** `ring_upper` divides by a hard-coded 192. Patch derives it from the ring count and checks it.
* **N3.** The `basis_sha256`/`ldl_sha256`/`D`/`L` fields are commitments only. This is correct as documented, but they pin the exact arithmetic path, so a strictly weaker but true L is rejected (attack #2). This is intended behaviour, not a defect.
* **N4 (citation).** The Pohle–Yamaji–Imada "Eq. (S32)" location is unconfirmed; the value −0.4921(4) appears with the Appendix B / Fig. 12 extrapolation. Patch adds a location note.
* **N5.** The pyrochlore upper bound is within 1.6·10⁻⁷ of the exact bare-hexagon optimum (−2 − √13)/12 and correctly above it. It is not a new variational result, as stated.
* **N6.** The N1 gains for P10 and P12 over the exact hourglass are tiny (8.3·10⁻⁵ and 1.04·10⁻⁴) and are numerically dominated by KP's cactus and crown. The report already says so; keep the wording.
* **N7.** `generate_3d_magnets.py` uses floats (optional SciPy search and rounding). It is outside the proof path, as documented.
* **N8.** Disconnected clusters are rejected (`disconnected`) even though they would be mathematically valid. This is a conservative restriction.

## 7. Reproduction

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
SNAP=~/.cache/aletheia-snaps/magnets_3d_blinded_r1
(cd "$SNAP" && sha256sum -c SHA256SUMS)
./run_candidate_replays.sh                                   # 9 candidate runs -> logs/
python3 -I -B float_trace_candidate.py "$SNAP"               # runtime float trace of candidate verifier
python3 -I -B independent_audit_3d_magnets.py "$SNAP"        # ~23 min, independent proof of all 40 bounds
python3 -I -B independent_audit_3d_magnets.py --attacks "$SNAP"   # ~5 min, 68 adversarial tests on a temp copy
python3 -I -B independent_audit_3d_magnets.py --self-float-scan
```

Audit artefacts (sha256):
* `independent_audit_3d_magnets.py` — `dae37df5e6a7b1546b1c949fc6859c72945ae7a0f51c935366109c1d59005a1a`. Its verification functions were unchanged during the logged run; only the `--attacks` reporting code was edited afterwards.
* `candidate_hardening.patch` — `7c24e728846954714333a3d1738c054e2450703990728a1192ec805f3ec2f20e`
* `float_trace_candidate.py` — `b1dab64bdd9fcdc944bace85b6e2c762a87653ce02410267fb074ca9cf92959b`
* `run_candidate_replays.sh` — `166c74d63b38a6464da63d05543ca1320e9fb57d3e6d4f669f0912cea301f0a9`
* Logs: `logs/independent_run.log`, `logs/independent_summary.json`, `logs/attacks.json`, `logs/attacks_run.log`, `logs/candidate_replays.txt`, `logs/candidate_float_trace.log`, plus the per-run stdout/stderr files.
