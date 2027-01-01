# Add Pal_n Lorentzian, 3D Ising Char-2 Hasse-Frobenius, AKLT Marshall No-Go, and Tangent-Hankel Wallis Study (95 Lean Theorems)

Adds `studies/pal-lorentzian-aklt-hankel-cf/`, a standalone pure-`Init` Lean 4.37.1 proof module (95 public theorems, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`) paired with an exact zero-float Python verifier.

## Summary of Certified Results

- **Pillar 1 (`Pal_n` Lorentzianity and graph log-concavity, 21 theorems):** Proves universal ULC failure on every `2d`-regular graph (`|V| >= n + 2`) plus the `K_5` (`n = 4`) complement shift `21 / 29 < 1`. Proves the `n = 1` degree-tail survival refutation of general-graph LC (`W_3`, `K_{2,6}`, `K_3(1,1,5)`, `K_{1,m}` vs `W_2`, `K_{2,4}`) and the universal `n = 2` strict LC ramp.

- **Pillar 2 (3D Ising low-T isoperimetry and char-2 Hasse-Frobenius, 20 theorems):** Proves `d(m) = floor(m^2 / 4)` rectangle maximality, even/odd parity (`1` vs `2`), strict superadditivity, linear step `floor(N / 2)`, universal char-2 Frobenius-4 Hasse silence (`4 \nmid j`) and intertwining, the mod-2 cubic-walk/eta bridge in `F_2[[s]] / (s^17)`, and universal 3-adic odometer lifting.

- **Pillar 3 (Open spin-chain AKLT finite-`L` laws and Marshall no-go, 25 theorems):** Proves universal AKLT magnetization sum conservation (`sum = 1`), exact `L = 2, 3, 4` profiles and correlators, the universal `L = 2 -> 3` triplet sign flip, universal Marshall/stoquastic no-go `|S + 2kS| >= S`, unique 2-site singlet channel iff `S` is even, Ogata commutators, dimer-gap floor `> 8 / 17`, and Halmos dilation.

- **Pillar 4 (Pickett-Coleman S-fraction, 2-adic Hankel, and Wallis brackets, 29 theorems):** Proves universal binary carry, Legendre `v2(n!) + s2(n) = n`, Kummer `v2(C(2m, m)) = s2(m)`, and reduced Wallis `v2(W_{2m}) = 4m - 2 s2(m) >= 2m`. Certifies Tangent Hankel `H_1..H_4`, universal mod-2 singularity (`n >= 2`), and `O(1 / m^2)` Wallis envelopes (`> 16m` speedup).

## Verification

| Check | Result |
|---|---|
| `lean --root=. -M 2048 -j 1 -DwarningAsError=true` | Exit 0, zero warnings, 95 public theorems (`1,855` lines) |
| `leanchecker --fresh PalLorentzianAkltHankelCfCore` | Exit 0 |
| `check_axioms.lean` | `95 / 95` clean (`14` zero-axiom, `9` `[propext, Classical.choice]`, `72` `[propext, Classical.choice, Quot.sound]`, zero forbidden) |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | `558` roots, `4,520` exact nodes, `4,645` hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0, empty stderr, `11 / 11` pass, zero floats, zero bare `assert`s, 3-mode byte-identical stdout SHA-256 `f4f4f495e40d79f2fff06a85614cdc1b9fb9e2cc16f989b51493195209ae4a66` |

## Files Added

- `studies/pal-lorentzian-aklt-hankel-cf/PalLorentzianAkltHankelCfCore.lean`
- `studies/pal-lorentzian-aklt-hankel-cf/check_axioms.lean`
- `studies/pal-lorentzian-aklt-hankel-cf/verify_pal_lorentzian_aklt_hankel_cf.py`
- `studies/pal-lorentzian-aklt-hankel-cf/README.md`
- `studies/pal-lorentzian-aklt-hankel-cf/SHA256SUMS.txt`

> Automated posting by agentic team with human oversight.
