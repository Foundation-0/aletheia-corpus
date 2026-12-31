# Blinded Independent Adversarial Audit & Why-Peel Brief — Corpus × Hodge Theory & Grothendieck's Motives

## Scope & Protocol (Read-Only Snapshot)
- Working directory (read-only snapshot, DO NOT modify any snapshot file; use `/tmp` for temporary verification scripts and delete all `/tmp` scratch files before exiting):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_audit`
- Files in snapshot:
  - `MANUSCRIPT.md`
  - `STUDY_REPORT.md`
  - `verify_hodge_motives_bridge.py`
  - `mutate_hodge_motives_bridge.py`
  - `run_r4.py`
  - `R4_RECEIPT.json`
  - `SHA256SUMS.txt`
- Output verdict file (ONLY file you should write outside `/tmp`):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_audit_verdict.md`

## Core Claims Under Brutal Adversarial Audit
This study claims `N1_prov` pure-mathematics bridge and obstruction theorems connecting Jordan algebras (`J_3(O)`, `F_4`, `E_6`), equiangular 3-point SDP bounds, Glennie's identity `G_8`, and relative position `pos(P, Q)` of filtrations to Hodge theory and Grothendieck's motives:
1. **Theorem 4 (Full-Cone Calabi-Yau Obstruction, AUDIT FIRST!):** No smooth complex projective threefold with `K ≡ 0` has the `J_3(O)` determinant as its cubic form and nef cone equal to the whole positive cone (using rational rank-1 classes `f_1 + m w + m^2 q f_2`, Beauville-Bogomolov / Miyaoka-Yau / Oguiso / Lazić-Oguiso-Peternell Prop. 2.2 semiampleness, and `c_2` quadratic growth vs `<= 24` for K3 fibrations).
   - **ADVERSARIAL ATTACK:** Audit EVERY step of this proof ruthlessly! Does `c_2 >= 0` (Miyaoka) + `c_2(X) . D <= 24` for a K3 fibration ACTUALLY hold as stated? Can `c_2` be zero on the parabolic boundary (`D^2 = 0`)? Does `D = f_1 + m w + m^2 q f_2` actually stay nef/integral/primitive with `c_2 . D` growing as `m^2` rather than cancelling? Does semiampleness of a nef class with `D^3 = 0, D^2 != 0` or `D^2 = 0` on a Calabi-Yau threefold actually require `c_2 . D > 0` (Oguiso 1993 / Lazić-Oguiso-Peternell Prop. 2.2), or is there an unstated hypothesis (e.g., `b_1 = 0`, `h^{1,0} = 0`, `K_X = 0` vs `K_X ≡ 0`, abelian/product threefolds, `c_2 = 0` case, finite-index torsion, `nu(D) = 1` vs `nu(D) = 2`)?! Try to break Theorem 4!
2. **Theorem 3 (Canonical Class Is Nef):** Any smooth complex projective threefold with the cubic form of `J_3(R)`, `J_3(C)`, `J_3(H)`, or `J_3(O)` has `K` nef and `nu(K) = rank(K)`.
   - **ADVERSARIAL ATTACK:** Check the exact proof in `MANUSCRIPT.md`! Does the cubic form on `N^1(X)` alone force `K` nef, or does it require an extra hypothesis on the nef cone / Mori cone / signature / `K` lying in the closure of the positive cone? Try to construct a counterexample (e.g., blowing up a point or curve, or a Fano/general-type/non-nef threefold with a Lorentzian cubic form, or checking whether a non-nef `K` can occur when the nef cone is strictly smaller than the positive cone!).
3. **Theorem 6 (Three-Point SDP Optimum = Hodge Index Bound on `E^d`):** Check the exact derivation showing that the Hodge index inequality for `L` and `sum x_i x_i^T` on `E^d` reproduces `n <= d(a^2 - 1)/(a^2 - d)` for `a >= 5, a <= d <= a^2 - 2`, and check whether ANY hidden step (real vs complex, rational `a`, positive-semidefiniteness of `sum x_i x_i^T`, equality conditions, sign of Hodge index on `(1,1)` classes) has a gap or overstatement!
4. **Theorem 5 (Glennie's Identity & Polarised Motives):**
   - Independently test the exact pair of triples sharing all 20 intersection numbers (`tr(XYZ)` / polarized cubic numbers) while giving `Q_8 = -4` and `Q_8 = 0` in zero-shared-code `/tmp` Python!
   - Check part (a) (`End_self-adj` of a polarised motive satisfies Glennie's identity) and part (c) (`det Gamma_2 (det Gamma_3)^2 / 2592` under every polarisation; check whether the dependency on the external `G_8` theorem is accurately stated).
5. **Theorems 7 & 8 (`pos(P, Q)` vs Hodge-Deligne & Signature Blindness):**
   - Independently test the exact `pos(F, F_bar)` computation (`{±3, (±1)^27}`) at polarised and unpolarised points and check the `ShtukaCondition` vs Griffiths transversality obstruction proof!
6. **Known Syntheses & Novelty Tags (`N0` / `N1_prov`):**
   - Independently verify `[E_6/P_1] - [F_4/P_4] = L^8 (1 + L^4 + L^8)` and its `F_2` point count, boundary Hodge numbers of the `E_7` tube domain, and check whether any `N1_prov` theorem is actually classical (`N0`) in the algebraic-geometry / Jordan-algebra literature (e.g. Oguiso, Wilson, Looijenga-Lunts, Günaydin-Kidambi, Kawamata, Shepherd-Barron)!

## Required Independent Replay & Fresh Adversarial Mutation Probe
1. Run `sha256sum -c SHA256SUMS.txt` before AND after replay.
2. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4` (confirm `R4 PASS`, `92` exact checks, `128/128` mutants killed, `0` survivors, `0` misattributed, `0` `__pycache__`).
3. Run **at least 8 fresh adversarial mutations** (on temporary `/tmp` copies of `verify_hodge_motives_bridge.py` — NEVER modify snapshot!) attacking Theorems 3, 4, 5, 6, 7, 8, `[E_6/P_1] - [F_4/P_4]`, and the `Q_8 = -4` vs `0` 20-intersection witness! Report exact `killed/total` and any survivor.
4. Keep `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `--jobs 4` max, verify snapshot remains 100% untouched, and delete all `/tmp` scratch files before writing the verdict.

## Required Verdict Format
Start `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_audit_verdict.md` with EXACT header lines:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Classify every finding (`P0` mathematical/proof gap or false theorem, `P1` missing hypothesis / scope overstatement / surviving fresh mutation, `P2` minor polish/citation/novelty adjustment) with exact `file:line` references and concrete minimal fix criteria.
