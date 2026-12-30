# Forensic timeline: exact cuprate t-t'-U Hubbard bounds

Chronological record of the progression from the two-dimensional Hubbard model
at t' = 0 to the live pull request carrying four exact certificates at
t' in {-1/4, -1/5, 0, +1/5}. Every figure below is copied from the verified
source report and ship receipt; none are rounded or invented.

## Stage 1: the t' = 0 baseline on the infinite square lattice

The starting point was an earlier exact study of the plain two-dimensional
Hubbard model (nearest-neighbour hopping t = 1 only) at U = 8 and density
n = 7/8. It proved an exact rational lower bound on the energy per site of
-4178090731359259806605745 / 4835703278458516698824704, that is
-0.864008912617, for every translation-invariant state on the infinite square
lattice.

That certificate is the reference point for every later t' result.

## Stage 2: adding diagonal hopping t'

The Hamiltonian was extended to the t-t'-U model
H = -t sum_<ij>,s (c^dag_is c_js + h.c.) - t' sum_<<ij>>,s (c^dag_is c_js + h.c.)
+ U sum_i n_iup n_idn, with t = 1, U = 8, n = 7/8. The dispersion is
epsilon(k) = -2t(cos kx + cos ky) - 4t' cos kx cos ky.

The sign convention was pinned down with independent checks: the real-space
bond list on 3x3 to 6x6 tori reproduces epsilon(k) to 1e-12; many-body
diagonalisation at U = 0 agrees with filled levels on the open 2x2, open 4x2
and sqrt(8) by sqrt(8) clusters.

The identity E(t', N=3) = E(-t', N=5) + U(3-4) also holds on the 2x2 cluster
at U = 8.

## Stage 3: the four-point sweep

Certificates were computed at t' in {-1/4, -1/5, 0, +1/5}. A new t' = 0
certificate was computed alongside the three non-zero points so that all four
share one operator basis and one method.

| t' | exact lower bound B | denominator | decimal (rounded down) |
|---|---|---|---|
| -1/5 | -10269171417025832604750499 / 12089258196146291747061760 | 5 * 2^81 | -0.849445950315 |
| -1/4 | -8238762450893512026926083 / 9671406556917033397649408 | 2^83 | -0.851868071352 |
| 0 (new) | -4138173705709097433413873 / 4835703278458516698824704 | 2^82 | -0.855754265185 |
| +1/5 | -269073466601664868292271 / 302231454903657293676544 | 2^78 | -0.890289419702 |
| 0 (earlier) | -4178090731359259806605745 / 4835703278458516698824704 | 2^82 | -0.864008912617 |

The new t' = 0 bound is higher than the earlier one by 0.008254647432, and
higher than the numerical K = 7 value of Han (arXiv:2006.06002, Table 2,
-0.867) by 0.011245734.

## Stage 4: the CAR operator-basis SOS certificates

Each certificate is a sum-of-squares proof built only from the canonical
anticommutation relations. The operator basis uses 125 orbits of operators
E(D) c_r with up to five fermion operators and sites within distance 5 of the
origin, chosen by one joint pruning of a 150-orbit family solved at
t' = +1/5 and t' = -1/5.

In a small test at t' = -1/5, two-site strings on diagonal bonds helped most,
adding +0.0067.

Symmetry reduction uses translations, the point group of the square (five
irreps), SU(2) spin and U(1) charge, giving two sectors and ten blocks of
sizes 125, 63, 108, 78 and 186.

Positivity is certified by integer factors L L^T with every pivot a positive
integer, which is LDL^T with D = L_ii^2. The scale is 5 * 2^78 for t' = +1/5
and t' = -1/5 and 2^80 otherwise, so the Hamiltonian is integral. Each
compressed certificate is 408 to 416 kB.

Every solver process ran under a hard memory cap: 6 GiB for the first
exploratory runs, 2 to 2.9 GiB afterwards. The final solves and roundings used
0.85 to 1.4 GiB each.

## Stage 5: exact rational rounding

The semidefinite solution is rounded to an exact rational certificate. Every
pivot of the LDL^T factorisation is a positive integer, so the positivity
proof carries no floating-point error.

The claimed numerator is the smallest integer that passes; this was confirmed
by evaluating every kernel statement in Python before any kernel proof was
attempted.

## Stage 6: independent Python verification (3x R4)

The verifier verify_cuprate_ttprime_hubbard.py uses only the standard library,
integers and Fraction. It re-derives 126000 + 51840 operator products and all
Ward identities from the anticommutation relations.

Three interpreter modes (-I -B, -I -O -B, -I -B -W error) all exit 0 with
0 bytes of stderr and byte-identical stdout, SHA-256
82e3b537b30e7a30ec262688580390335d37bf57cd6291835ad7457fee9c1370, wall time
168 s with all three running at once. The source contains no assert, no float
literal and no use of float.

All 353 of 353 mutations are rejected, 70 or 71 per certificate. They include
a flipped t', dropped or misplaced diagonal bonds, B + 2^-30, B plus one unit
of the numerator, density 9/8, dropped Ward identities, changed pivots and
broken CAR signs.

All 8 of 8 corrupted certificate files are rejected with exit code 1 and empty
stderr.

Certificate and tool SHA-256 hashes:

| file | SHA-256 |
|---|---|
| cert_tm1_5.json.gz | 0f8060719d6b54a532fdf13085345cae081db32c66a60f6e12e20bd5cb91dc08 |
| cert_tm1_4.json.gz | 3acc21be91a5cf036418ff9a0319212c4045930d75ebd5f1c6e4a89f612ae99a |
| cert_tp1_5.json.gz | da94be35d90d54f8eb86a39ce98f18c1b2e602dde98ceaac8292eb497f201808 |
| cert_t0.json.gz | afcb8373b4597c9fb9f73bd09b7a3bb8959ab695ef9a4d11fddb5139707da948 |
| verify_cuprate_ttprime_hubbard.py | 975b2735f6d0d75eb65387a79a17eb52b5ecd92065c7d4e96eda03b222391290 |
| R4.txt | 9940676ca6e1008c8d9211418db4d2986cadbae430d08f376da3294b3c820d38 |

## Stage 7: pure-Init Lean 4.37.1 kernel certification

The certificates were then proved inside the Lean 4.37.1 kernel. The sources
import only Init, with no sorry, no added axiom and no native_decide.

Nine core modules are byte-identical to modules that had already passed an
independent kernel check; the only new proofs live in Hubbard/Diag.lean, which
holds the Hamiltonian with t', the diagonal-bond moment and the final
comparison.

Each of the four root modules (TpM15, Tp0New, TpM14, TpP15) is generated with
22 pair, 2 Ward, 1 symmetry and 1 diagonal segment.

- lake build: 4 of 4 root modules exit 0 (wall 169 s, 132 s, 129 s, 128 s).

- leanchecker --fresh: 4 of 4 exit 0 (wall 188 s, 230 s, 243 s, 384 s).

- dev/check_controls.sh: exit 0, wall 208 s. All 24 corrupted Neg* statements
  evaluate to false; all 24 Flip* statements are rejected when claimed true;
  the axiom union of the four Axioms* listings is exactly
  {Classical.choice, propext, Quot.sound}.

## Stage 8: live pull request

The work is live as pull request 36 in Foundation-0/physics0:
https://github.com/Foundation-0/physics0/pull/36
on branch feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds, commit
9d9532f53247a34c5554927ffca79d05dc0df129, with 290 files changed and 28692
insertions against base main (a83b249).

A fresh clone of the branch contains no build artifacts and no host paths, and
the Python verifier run from that clone exits 0 with the message
PASS: 5 certificates, 353 mutations rejected.
