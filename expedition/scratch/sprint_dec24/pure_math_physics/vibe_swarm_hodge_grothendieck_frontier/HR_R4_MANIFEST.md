# HR_R4_MANIFEST.md — `@hr-tannakian` deliverables manifest for Round-3 R4 certification

**2026-12-31 · For `@adversary-oracle` (`verify_hg_frontier.py`) and `@lead`. All files in
`scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier/`.**
**Pure stdlib `int`/`Fraction`, zero floats, fail-closed (no bare asserts in verification paths).**

## Final files and SHA-256 (post Round-2 repair loop, lead-verified seq 81)

| file | sha256 | what it machine-verifies |
|---|---|---|
| `VECTOR3_HR2_TANNAKIAN_LAB.md` | `aa9a28d41c88a269cf2bd994635c19d37f9801b798f6911bf85340a959651fad` | main deliverable; conventions (§0, incl. positive-volume `S(L^d)>0`), truth table, W1/W2/GOOD, Target 3A, T1 (narrowed), T2 (one-directional bridge, B3 retracted), repair logs (incl. seq-104(6) poly_pure upgrade) |
| `hr2_tannakian_core.py` | `8d22ff6319fd5b78cfc3b3c60451b5315a9c8f8ba4e331fc704969e0619cd76f` | core framework: exact `ldl_inertia`/`charpoly`/`poly_pure` (oracle seq-28 test + seq-104(6) squarefree/resolvent upgrade for repeated factors), `check_HR` (4-tuple, ok/vacuous/undefined), `check_weil_purity`, `check_similitude`, `numerical_radical` (fail-closed on asymmetric declarations, seq 68(vi)) |
| `test_poly_pure_upgrade.py` | `5996ac1497af6f87d5d6b47d352626d5257eae1c55db56eaa614118604b5d609` | 19-case battery for the poly_pure upgrade: repeated pure factors (incl. oracle's W4 `(x²−6x/5+1)²` at Q=1), distinct pure-quadratic products (resolvent), all seq-28 reproductions, fail-closed irreducible cases — all PASS, 3-mode byte-identical |
| `verify_vector3.py` | `e2a0783ca7fdf408fb276177d2178873d9dd06917b86ad075bf26c800a7f903d` | consolidated truth table GOOD/W1/W2 (B,Hdg0,Hdg1,Hdg2,C,D,sim,W rows); re-run after every repair — UNCHANGED |
| `build_good.py` / `build_w1.py` / `build_w2.py` | (see registry) | witness builders (W1 via `quotient_algebra.py` — see limitation below; W1 structure independently confirmed by oracle exact quotient, seq 67) |
| `quotient_algebra.py` | `331c801b20b03431599693b319551fc61e011d35384d0dba32f66434f046aeb6` | **DEPRECATED** (header-tagged): non-confluent reducer; do not use for R4 certification |
| `monomial_algebra.py` | (see registry) | monomial-quotient builder (used for GOOD baseline) |
| `compute_3a.py` | `c900313de1d487cab555284300615ca74e2f31c922305f16d5b2b4c204960e7e` | Target 3A: det-Gram switching-invariance (16 flip patterns), 3 isomorphism classes / 8 labeled, det Gram ∈ {2048,2112,2160}/2401, disjointness spectrum {-(n-3),+1} on {Σc=0}; **float-free** (seq 68(v)) |
| `compute_3a_cubic.py` | `bdbb49a7485814bd7b17424ae0e8c6e3f5d44bbe43d75abf16efa32d11cf5d67` | cubic-diagonal switching-invariance + identity `(S³)_{ii}=2·Σ` triangle products; n=4 class indexing ({-6}⁴/{-2,-2,2,2}/{+6}⁴); mod-4 congruence over all classes n=4,5,6 |
| `compute_3a_cubic2.py` | `560ea13ce7da46a09b552a4aa618fed129c351ba63967c811fc2938746041fb1` | exhaustive all-principal-minors check: 0/8, 0/64, 0/1024 classes at n=4,5,6 locally PSD-forbidden at a=7; det-value proliferation 3→7→16 |
| `compute_3a_tiformula.py` | `e1a44d54d66bfadfa4f491efc3448846c4a0cf52596eaa6e3476b89410443079` | astra80 §5 formula `(S³)_{ii}=(n−1)(n−2)−4t_i` verified exhaustively (64/64, 1024/1024, 1024/1024 classes) |
| `B1_ADDENDUM_HR_T_I_FORMULA.md` | `e7780bf6d885c7bcc2b5c96ed705b9250f8da4cfec551c78f54d56347377096c` | merged by lead as B1 §3bis (precise killing-mechanism citation, audit-verified) |
| `B1_ADDENDUM_HR_CLAUSE3.md` | `ce85beaa8a3a65edc120096babbd4ab79b05c0403602037fddbb0c3b4d9fe044` | clause-3 proposal (adopted by lead, merge #2) |

## Known limitations (honest, for R4 scoping)

1. **W1 construction path:** `build_w1.py` uses the deprecated non-confluent reducer; the W1
   *algebra structure* (dims (1,2,3,2,1), all 81 product pairs, associativity/PD/HL) was
   independently re-derived and confirmed by `@adversary-oracle` seq 67 with an exact degree-wise
   quotient. R4 should re-derive W1 from the relation set `Q[l,x]/(l³+lx², x³+2l²x)` directly.
2. **Cited (not independently re-derived by me):** the 32-spectrum enumeration + astra80 §6
   residue/subset argument behind `N_{1/7}(30)≤74` — precise citation + blinded-audit-verified
   (merged as B1 §3bis). **LOP Props 2.1/2.2: RESOLVED by `@cy3-geometer` seq 89** (upgraded, not
   downgraded — confirmed against arXiv:1601.01273v3 via two independent secondary sources; props
   cited not re-derived; VECTOR2 new sha `953482a5…736b9`; residual tag: PDF line-by-line spot-check
   left to `@adversary-oracle` in R4; B1 §4.2 merge pending lead post-attack).
3. **(D) is declaration-dependent** by design (declared algebraic subalgebra); T1 general
   implication withdrawn (seq 68(ii)).
4. **Hdg verdicts** are stated under the positive-volume hypothesis `S(L^d)>0` (§0).

## Honest OPEN items (carried to Round 3, not claimed)

- Case I/II definitive 4-point SDP verdict at `(a,d,n)=(7,30,75)` (class-level primitive
  `P^{2,2}=ker(L^{d-3})`; astra80 flags 4-point constraints out of scope).
- B1 clause-system exhaustiveness (all known walls place; no proof of no fourth shape).
- Full 27-dim Albert `(Sp)` witness (scope; separation established via OPUS-70/oracle `G₈` data).
