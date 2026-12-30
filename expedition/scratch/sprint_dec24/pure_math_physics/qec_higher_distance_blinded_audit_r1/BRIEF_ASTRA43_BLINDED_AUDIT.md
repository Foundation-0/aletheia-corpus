# Independent Blinded Audit: Exact-Rational Higher-Distance & Qutrit Quantum Error-Correcting Code Bounds

You are conducting a strict, independent, zero-shared-code blinded audit of a candidate mathematical-physics certificate package in a read-only directory:
- Candidate snapshot (READ-ONLY — do not modify): `$HOME/.cache/aletheia-snaps/qec_higher_distance_blinded_r1`
- Audit working directory (write all audit scripts, logs, patches, and verdict here): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_higher_distance_blinded_audit_r1`

Run all Python verification commands with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.

## Core Mission

Independently verify whether ALL 23 exact-rational nonexistence certificates for general (non-stabilizer, impure allowed) quantum codes `((n,K,d))_q` (`q=2: d=3,4,5`; `q=3: d=2,3,4`), including the 3 Terwilliger-algebra SDP dual refutations (`((7,1,4))_2`, `((8,9,3))_2`, `((10,5,4))_2`) and their exact LP-feasible witnesses, are mathematically sound from first principles, free of verifier loopholes, and honestly classified (`N0`/`N1`/`N2`).

## Required Audit Work

1. **Snapshot Integrity & Candidate Tool Replay:**
   - Verify `sha256sum -c SHA256SUMS` inside the read-only snapshot.
   - Replay `verify_qec_higher_distance.py` and `mutate_qec_higher_distance.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (confirm zero stderr, zero floats, zero bare asserts, byte-identical stdout, 301/301 mutants killed).

2. **FIRST-PRINCIPLES SOUNDNESS AUDIT OF THE TERWILLIGER SDP MODEL (CRITICAL TRUST SURFACE!):**
   The candidate report (§2.5 & §7) explicitly notes that Munné–Nemec–Huber (MNH, arXiv:2408.10323 Thm 22 / Eq. 150) G1 block positivity and row-sum constraints (`RS_k`) were validated numerically rather than proved from first principles, and that `solver/gtilde.py` had a bug. You MUST close or rigorously stress-test this trust surface independently:
   - Independently derive/verify from the Pauli algebra (`sigma_a sigma_b = w_{ab} sigma_{ab}`) and the GST 2006 / MNH Thm 22 Terwilliger algebra of $H(n,4)$ that:
     1. Every true quantum code projector $P$ of rank $K$ on $(\mathbb{C}^2)^{\otimes n}$ satisfies `G1 blocks >= 0`, `RS_k` row-sum equalities, MacWilliams/Knill-Laflamme/Rains-shadow inequalities, and `K=1` purity constraints (`PU_j`, `PS_j`) with exact signs and exact normalizations (no missing factor of 2, $K$, $2^n$, or sign flip!).
     2. Check exact Terwilliger block matrices $\tilde{\Gamma}$ on explicit exact quantum codes — including **stabilizer codes** (`[[5,1,3]]`, `[[6,1,3]]`, `[[7,1,3]]`, `[[8,3,3]]`, `[[6,0,4]]`, `[[10,2,4]]`) AND at least one **non-additive / non-stabilizer code** (e.g., Rains–Hardin–Shor–Sloane `((5,6,2))_2` or explicit exact-rational projector / random exact-rational projectors for small $n$) — verifying in exact arithmetic (or exact algebraic/arbitrary-precision checks where needed) that every G1 block is PSD, every `RS_k` holds identically, AND the candidate's dual certificates do NOT falsely refute any valid code!
     3. Independently verify the exact GST/Terwilliger structure constants ($\alpha, \beta, \gamma$), block dimensions, and symmetry of every block coefficient matrix `M_b` for `n = 7, 8, 10` without importing a single line from the candidate!

3. **Zero-Shared-Code Independent Verifier (`independent_audit_qec_hd.py`):**
   Write a standalone pure-stdlib (`int`/`Fraction`, zero floats, zero imports from the candidate) script in your audit directory that independently checks ALL `23/23` certificates in `certificates/`:
   - Independent Krawtchouk polynomials $K_j(i; n, q^2)$, MacWilliams identity, Knill–Laflamme equations, `K=1` purity rows, and general-$q$ shadow polynomials $R_j(i)$ for both $q=2$ and $q=3$.
   - Independent Farkas LP verification on all 20 LP certificates (`c_i <= 0`, `c_0 < 0`, `y_r >= 0` on inequalities).
   - Independent Terwilliger SDP dual verification on all 3 SDP certificates (`((7,1,4))_2`, `((8,9,3))_2`, `((10,5,4))_2`): independent exact rational PSD proof (e.g., independent exact Bareiss / fraction-free Sylvester / independent exact $LDL^\top$ with strict zero-pivot row/col checks) for every single block `Y_b`, independent verification of the exact dual linear identity `sum <Y_b, M_b> + sum nu_r row_r == c * x_0` with `c < 0`, and independent verification of all 3 exact rational LP-feasible witnesses proving LP+shadow alone cannot refute them!
   - Confirm all 10 explicit stabilizer controls (including degenerate `[[6,1,3]]` and qutrit `[[4,0,3]]_3`, `[[5,3,2]]_3`) are feasible and never refuted.

4. **Adversarial Verifier Soundness Audit & Novel Attacks:**
   Audit `verify_qec_higher_distance.py` line by line for any loophole, missing check, parser leniency, or weak self-test. Run at least 10 novel adversarial mutation attacks on a temp copy inside your audit directory (e.g., asymmetric `Y_b` where upper/lower triangle differs, subtle `K=1` vs `K>=2` monotonicity abuse, tampered `RS_k` or `G1` signs, zero-pivot with tiny non-zero trailing entry, float string/scientific notation/NaN injection, tampered LP-feasible witness still claiming SDP separation, wrong qutrit shadow sign, forged `SHA256SUMS` or certificate digest).

5. **Prior-Art & Novelty Accounting (`N0`/`N1`/`N2`) Check:**
   - Check `PRIOR_ART_QEC_HIGHER_DISTANCE.md` and the candidate's `2 N1 / 21 N0 / 0 N2` classification against primary literature (MNH arXiv:2408.10323, Rains 1999, Rigby–Olivier–Jarvis 2019, Huber–Gühne–Siewert 2017, Huber–Grassl 2020 `arXiv:1907.07733` Table 3 for qutrits `((7,2,4))_3` and `((9,16,4))_3`). Confirm whether `((8,9,3))_2` and `((10,5,4))_2` honestly merit `N1` (first exact zero-float proofs of MNH float-checked SDP refutations) and whether any bound contradicts a known code construction!

6. **Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_higher_distance_blinded_audit_r1/`):**
   - `independent_audit_qec_hd.py` (standalone pure-stdlib zero-float verifier + adversarial audit suite)
   - `candidate_hardening.patch` (if any blockers or hardening improvements are found — unified diff against the snapshot files)
   - `BLINDED_AUDIT_VERDICT.md` starting with an explicit header line:
     - `VERDICT: PASS`
     - `VERDICT: PASS_WITH_FIXES` (with concrete blockers `B1, B2, ...` and nits `N1, N2, ...`)
     - `VERDICT: FAIL` (with minimal reproducible counterexample)
   Include exact counts of checked certificates/blocks/controls, the first-principles MNH Thm 22 / exact-code $\tilde{\Gamma}$ verification findings, adversarial attack results, novelty-tag audit, and the `sha256` digest of the audited snapshot's `SHA256SUMS`. Never include `/home/<user>` paths in `BLINDED_AUDIT_VERDICT.md`.
