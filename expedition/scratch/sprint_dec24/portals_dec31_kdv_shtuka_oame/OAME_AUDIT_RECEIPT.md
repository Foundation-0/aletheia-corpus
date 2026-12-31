# OAME exact audit: receipt (2026-12-31)

- **Verifier:** `oame_exact_audit/verify_oame_equations.py`, 85 checks, 0 failed, about 1 s, stdlib only, no bare asserts
  - `9f97a3f3975b7f552ba4d1360f31a0f06b2364a86ea7077a3a0423693c771d0f`
  - Identical output in `-I -B`, `-I -O -B`, `-I -B -W error`; 16/16 source mutants rejected
- **Report:** `oame_exact_audit/OAME_EXACT_AUDIT_REPORT.md`
  - `c2856448d628eb190ea89dfd82f9d21aeb76a9f8c793f9faedbd6b3ff7978ca5`

**Result:** the algebra is almost entirely exact. The faults are in hypotheses and tags.

| Status | Items |
|---|---|
| `EXACT_PASS` | Both PV series; R_ph, b_c, 4πu²; de Sitter window (iff); K̃_χ; ρ+p; Welch; d=6 SIC (exact); F₁₈₁; G₁₃, λ=28; 2/λ_max; η_pump; \|J\| ≤ 1 |
| `ALGEBRA_ERROR` | ΣT·S_gen ≥ Landauer floor (reversible erasure has S_gen = 0); Casimir sign −c_Cas against the required c > 0 |
| `TAG_INFLATION` | PV metric [E] (phantom source, wormhole); Λ_braid (input); "transcendence" of three rationals |
| `OPEN_CONJECTURE_TAGGED_E` | d=6 max MUBs = 3: claimed by two 2026 computer-assisted preprints, not replayed here |
| `NUMEROLOGY_UNMOTIVATED` | Λ_Lock = 3722/2705, t₀ = 1 s, 144 = 24×6, the 181/13/17³ chain |

**Corrections**
- Landauer: −Q_bnd = Π_gen − T·dS_state ≥ N k_B T ln 2 (heat, not entropy generation).
- ΔV_mid belongs to a² = b³/4c (midpoint in L⁻⁴), not a² = 2b³/9c.
- Add hypotheses: Q_H, P_EM ≥ 0; E_hard ≥ 0; dt > 0. U(a): 1/8 does not match ten terms.

**New exact facts**
- PV deflection to all orders: 2Σ(2k)^k I_k/k!·(M/b)^k, convergent exactly for b > b_c; third order is +12.5% over GR.
- V = ax − bx² + cx^m has a positive minimum iff 2b/(m(m−1)c) < x^(m−2) < b/((m−1)c).
- 21 is a non-residue mod 181, so the d=6 SIC does not reduce to F₁₈₁; 61 already splits both poster polynomials.

**Brief corrections:** `physics0` holds no de Sitter or sheaf results; the d=6 MUB status changed in autumn 2026.
