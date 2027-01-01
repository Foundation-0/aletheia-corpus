# TAVISRUDD — T0 EXECUTIVE SUMMARY
**SOP-9/10/18/19/27 | Read-only (SOP-23) | 31 Dec 2026**

**What exists:** `init-working-notes` — 6,949 files, 368 chapters in 10 parts (A–Z), ~1.1 GB. DOI: 10.5281/zenodo.25574602. 30 public repos by `tavisrudd` (Aug–Dec 2026), all disclose AI assistance. Verification: 8 Lean 4 modules (89 declarations, axiom-audited), 364 Python verifiers across 218 dirs, Nix flakes.

**Top 3 high-EV strikes (Stage A→B, NO_FORCED_LINK):**

**1. MDS-CSS Transversal Groups × QEC/CSS/Stabilizer** ★★★★★
`mds-css-transversal-groups`: conductor dim (0/1) selects `F_q²⋊SL_2(q)` vs `F_q²⋊T`; CSS algebra `M_2(F_q)`/`F_q×F_q`; stabilizer-AME rigidity; Lean-checked. Chapter `clifford-linear-circuit-complexity`: 12 thms incl. `thm:mds-css-dichotomy`, `cor:qubit-ame-barrier` (R={1,2,3} for 6-qubit 5-wheel AME).

**2. Equal Radicals of Primitive Triples × abc/lsernau/math0** ★★★★★
Part G chapter: O(X^{88/57+ε}) exceptions for primitive a+b=c triples sharing prime divisors of abc. Elementary: 8/5+ε. Sharp: 88/57+ε (Salberger + Kane). Acta Arithmetica DOI 10.4064/aa-78-2-189-199.

**3. Conference-Cut Spectra + Weyl Threshold × Spectral/Hadamard/Weil** ★★★★☆
`conference-cut-spectra`: order 6 unique symmetric conference order with spectrum {1/5,4/5,4/5}. `weyl-threshold-sampling`: n⁶ one-bit draws vs n^{13/2} independent thresholds. Companions: `finite-tests-for-weyl-sampling` (16 thms), `weyl-density-relations` (8 thms, Lean-verified).

**Other repos:** `kurtosis-monodromy` (n=6 thin ℤ∗ℤ∗ℤ∗ℤ/2, CY/Igusa/Burkhardt; n=7 arithmetic O(2,2)); `sunset-rational` (GSp₁₂(Q₂) open except {4,16,64,256}); `adjacent-odd-descent` (conductor-162 rank+4, PARI/GP); `adaptive-laplace-recovery` ((log R)² vs (log R)^{2/3}); `monotone-quantum-exponential-families` (19 MB, unmined QEC); `math-papers-summary` (241 MB, program map).

**Key paths:** Full report: `./TAVISRUDD_T0_DEEP_MAP.md` | Data: `./tavisrudd/` | Lean: `./tavisrudd/lean/TavisRudd/`
