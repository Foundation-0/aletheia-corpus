ALETHEIA-SCOPE: pure-lean

# Blinded Adversarial Mathematical & Software Audit: Exact Quaternary Hamming / Terwilliger Quantum Code Certificates (`qec_terwilliger_grassl_blinded_r1`)

## Role & Blinded Isolation Rules
You are an independent, hostile mathematical and verification auditor reviewing a read-only release snapshot at:
- `$HOME/.cache/aletheia-snaps/qec_terwilliger_grassl_blinded_r1`

Write ALL your outputs ONLY into your working directory:
- `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_blinded_audit_r1/`
Required verdict file:
- `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

You have ZERO information about who authored the snapshot; evaluate strictly on mathematical rigor, exact arithmetic soundness, prior-art honesty, and verifier tamper-resistance.

---

## Audit Checklist (Execute Every Phase Thoroughly)

### Phase 1 · Read-Only Integrity, Reproducibility & Zero-Float Hygiene
1. Run `sha256sum -c SHA256SUMS` inside the read-only snapshot.
2. Execute `verify_qec_terwilliger.py -`, `independent_recheck.py -`, `mutate_qec_terwilliger.py`, and `run_r4.py -` under `CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C` across all three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`). Verify exit 0, zero stderr, and byte-identical stdout digests.
3. Inspect the AST and source of `verify_qec_terwilliger.py` and `independent_recheck.py`: confirm stdlib-only, zero floats, zero `/` true division, zero bare `assert`s, no shared helper modules between primary and secondary verifiers, and confirm read-only execution does not attempt writes inside the snapshot.

### Phase 2 · Mathematical Soundness of Every Proof Family (Zero Hand-Waving!)
Check from first principles (derive independently in scratch Python with `int`/`fractions.Fraction` ONLY, never copying code from the snapshot):
1. **Rains Quantum Weight & Shadow Enumerators + MacWilliams Identities:** Verify the normalization of $(A_j, B_j, S_j)$, distance constraint $K B_j = A_j$ for $1 \le j < d$ (and pure condition $A_j = 0$ for $1 \le j < d$), shadow nonnegativity $S_j \ge 0$, and additive/stabilizer integrality/parity constraints!
2. **Quaternary Terwilliger Algebra $T(n,4)$ / Real Projector Moment SDP & Split Equations:**
   - Independently check the derivation of the 15 SDP dual certificates (`1,166` PSD blocks), including the key flagship records: `p06_2_3_sdp_pure.json`, `q11_43_3_sdp_all.json`, `q13_1_6_sdp_all.json`, `q14_296_3_split_all.json`, `q14_10_5_sdp_all.json`, `q15_139_4_sdp_all.json`, `q16_1171_3_sdp_all.json`, `s16_256_4_sdp_all.json`, `q17_60_5_sdp_all.json`, `s17_64_5_sdp_all.json`, `p17_64_5_sdp_pure.json`!
   - Verify EVERY single constraint row used in the dual linear functional: could ANY valid general quantum code `((n,K,d))_2` or stabilizer code `[[n,k,d]]_2` (degenerate OR non-degenerate!) violate one of the assumed linear/PSD inequalities? Specifically check whether **degenerate (impure)** codes are validly handled in ALL `general_quantum` and `stabilizer` exclusions, and whether purity is ONLY assumed in `pure_stabilizer` records!
   - Independently verify the **split equations** in `q14_296_3_split_all.json` and the **47 integer spectra + shadow collisions** in `s14_8_5_box_all.json` (`[[14,3,5]]` exclusion), plus the impure exclusions `s16_32_5_box_impure.json` (`[[16,5,5]]` impure) and `s17_8_6_impurity_impure.json` (`[[17,3,6]]` impure)!
   - Independently verify the exact-rational LDL^T / Cholesky PSD certificates across ALL 1,166 PSD blocks using your own zero-shared-code script!
3. **Swap / Two-Copy Tests (`ame2`/`ame3` / swap exclusions) & CSS Family Exclusions (`68` records):**
   - Check the mathematical soundness of the swap-positivity / Schmidt-purity inequalities and the CSS restriction (including degenerate CSS codes!).
4. **Stabilizer Check-Matrix Constructions (`85` witnesses):**
   - Independently verify commutation (symplectic inner product mod 2 = 0), linear independence / rank $n - k$, exact minimum weight $d$ of $N(S) \setminus S$ (not just $S$!), and purity classification $d_S < d$ on a broad independent audit (and all `<= 16` / spot-check larger witnesses via independent exact distance verifier!).
5. **Two-Point Feasibility Records (`68` records):**
   - Check that every primal vector satisfies all stated two-point LP constraints exactly.

### Phase 3 · Adversarial Tampering & Bypass Audit
Actively try to break `verify_qec_terwilliger.py` and `independent_recheck.py` (in writable scratch copies inside your working directory — NEVER modify the snapshot!):
- Test: non-canonical JSON, duplicate keys, deeply nested JSON (`RecursionError`), float literals, extra/missing files in `certificates/`, manifest tampering, swapped certificate filenames, altered scope/novelty/statement text, non-regular files/symlinks, oversized files, slightly negative PSD pivot, wrong distance/rank on a witness, non-commuting stabilizer generators.
- If you find ANY real bypass or verifier weakness, craft a minimal unified patch `candidate_hardening.patch` and test it against ALL adversarial probes!

### Phase 4 · Law-4 Novelty & Prior-Art Audit
- Audit `PRIOR_ART_QEC_TERWILLIGER.md` and `REPORT.md`: all 350 records are tagged `N0`. Check whether any claim overreaches beyond `N0`, whether citations (Rains 1998/1999, Gijswijt–Schrijver–Tanaka 2006, Huber–Grassl 2020, Anglès Munné–Nemec–Huber 2024/2025, Anglès Munné–Huber 2026, Lai 2026, Singh 2026, Sanchez 2026, Grassl `codetables.de`) are accurately represented, and whether any subtle phrasing overstates priority or scope.

### Required Verdict Format in `BLINDED_AUDIT_VERDICT.md`
Conclude clearly with one of:
- `PASS`
- `PASS_WITH_FIXES` (list every Release Blocker `B1..` vs Non-Blocker `N1..`, exact proof/code locations, and verify `candidate_hardening.patch` if applicable)
- `FAIL` (exact counterexample or unsound reduction)
Include exact numeric tables of your independent checks (`350/350`, `1,166/1,166` PSD blocks, `R4`, adversarial probes).
