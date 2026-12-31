# ASTRA93 | Batch 3 second-look receipt

**A(27,6,11) ≤ 65,719** for arbitrary binary constant-weight codes. This improves the target's cited 66,078 and the local26 bound 65,756.
[Proofs, primary file references and replay ledger](astra93_fallback_batch3/PROOFS.md) · [Witness outputs](astra93_fallback_batch3/replays/new.log)
13 targets · 4 MISSED_LEAP · 8 SHARPENABLE · 1 DEFECTIVE. Verdicts are relative to the delivered work. Priority is unassessed.
The GLN log records both model versions. No result below depends on attributing a particular step to either one.

## Findings and highest-value next strikes

1. **MISSED_LEAP** · opus27_exact_coding_bounds · §1
   Combine integer variance floors for one 8-set and a disjoint pair with t=19/68. At 65,720 the necessary inequality fails by 531063658125/1156.
   All 11 SDP and 9 permutation certificates pass. Dual bounds alone do not certify relaxation optimality. Formalize the pair count in local26 next.

2. **SHARPENABLE** · opus08_sub200_qldpc_f4_w188 · §2
   Binary CSS [[192,12,14]] has check weight 6. Both ranks are 90. Exhaustive Python searches through 13 visited 57,063,286 and 49,062,489 nodes.
   GF(4) has 127 snapshot improvements, 26 below 200. All seven “dependent” cases have embedded extension proofs. New exact primals verify all 22 strict splits.
   Instantiate the seven Lean extensions. Track C concerns W(188,w) separately. No witness was delivered. Two-circulant row sums exclude 25 of 39 sibling targets.

3. **MISSED_LEAP** · fmm_rigidity_lean · §3
   In this orbit, mixed integral sets have ≤12 terms. Nine-factor traces give 384 AAB and 256 ABB obstructions per component. Test 4+8 survivors at length 12.

4. **SHARPENABLE** · fmm_tcore_lean · §4
   The short lower bound rises from 14 to 15 over F₂ and ℤ. Every candidate first factor at 14 annihilates byte 19. Use off-diagonal inverse tests next.
   The companion search already reports 17. The independent argument here does not replay that search.

5. **SHARPENABLE** · opus56_krawtchouk_zero · §5
   At power-of-two total length, either A or k odd suffices in the conjecture region. Exact valuation proved more generally. Resolve the both-even tie next.
   PARI/GP recovered both offset-seven zeros. The Lean build passes, with choice needed by 60 of 101 source theorems as disclosed.

6. **MISSED_LEAP** · opus56_n2_frontier · §6
   A double cover of K_{p,q} needs pq strong colours iff the normalized binary sign matrix has rank ≤1. Pack rank-two minor witnesses to save more colours.

7. **MISSED_LEAP** · opus56_eim1_cert_math0 · §7
   The greedy metallic clock has exactly q² periodic states in q⁻¹ℤ[β] ∩ [0,1). Two Smith factors count every return. Formalize the conjugate-domain bijection.

8. **SHARPENABLE** · portals_dec29_gln_pnp/opus56_gln_audit.log · §8
   Literal RH conjunct confirmed among statement targets. Unitary cover spectra give cofinite control. Prove the exceptional-place bridge separately.

9. **DEFECTIVE** · shtuka_legs_door/door5_axiomatic_forward · §9
   Quarter-turn symmetry gives unique real metric up to scale despite complex splitting. Use real irreducibility and quantify the index bound uniformly.
   Chain argument survives. Four Mathlib targets still use sorry. The triangular obstruction passes independently.

10. **SHARPENABLE** · lpi378_math_anti_prior_search · §10
    For r nontrivial summands the cropped peak is 2^(r−1) F_{n+4−2r} when n+1≥2r. Count all ties by long-block placement.
11. **SHARPENABLE** · definition_convergence · §11
    Sharp rank-r loss is min(δ, r h_r − Σh_i) at frame determinant cost δ. Port the truncated Smith proof.
12. **SHARPENABLE** · phi_keystone · §12
    For odd h the ambient period d gains exactly F_h/gcd(F_h,F_{hd}/q) in the suborder. Formalize the dyadic exception.
13. **SHARPENABLE** · portal_baez_pmp1 · §13
    For reciprocal degree 2g, g traces suffice and g−1 can fail. Certify two g×g moment matrices. This tests finite purity only.

## Replay and provenance

Original verifiers ran under PYTHONDONTWRITEBYTECODE=1 python3 -I -B with 60-second caps. The 387 coding mutations passed in certificate-sized runs.
The new proofs are mathematical arguments with exact witnesses where indicated. Lean builds cover original claims only. Audited sources were left unchanged.
Run `bash replay.sh` in `astra93_fallback_batch3/`. All four scripts passed `-I -B`, `-I -O -B`, `-I -B -W error` with identical stdout per script.
PYCACHE=0, no `__pycache__`, no floats or bare assertions. Source SHA-256 follows.

    ec4485cec2a8a0cb21dc8b830e1cc9b4bad01f608207a184016022133ec6782d  coding.py
    84276bff07fe3a7ca046ad1a59cdaab575aa5be01c6c7ebfc8ed35960ad675cd  quaternary.py
    4f6f6f3480bfac425260146c94de81372d56656a0018125a59857dfaef47288d  core.py
    6a3c7cd7c61d7afa061a59f6efdfb8e9c44f2c1beb870ff755bbee16636d0abb  clocks.py
    ad16f3ae6217de8fb7116f84be796a47323f0284b2597979159fe123ea307b86  replay.sh
