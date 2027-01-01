# HELIUM Cross-Family Audit — Round 6 (`LPI-491`)

R4 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST bare-`assert` / fake scans, and independent `g_n(k)` Theorem A1 verification across Swarms F, I, J, and G.

---

## 1. R4 3-Mode Summary Table (7 Scripts)

| Swarm | Script | Size (B) | File SHA-12 | Bare `assert` | `I-B` | `I-O-B` | `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---:|---:|---:|---|---|
| **F** | `verify_quat_rns_tc.py` | 24,458 | `9b4d32e5ba10` | 0 | `0` | `0` | `0` | `a5c05425c390c163` | **PASS (FIXED! `U2_QUAT_RNS_TC_PASS`)** |
| **F** | `verify_dss_monodromy_u3.py` | 24,655 | `9795948ab0ac` | 0 | `0` | `0` | `0` | `18f0e806f8ffaaa5` | **PASS** |
| **I** | `metallic_escapement_lab.py` | 26,002 | `15701b5737ec` | 0 | `0` | `0` | `0` | `4bbd84b189837a04` | **PASS (`failures=0`, Thm A1 verified)** |
| **J** | `exterior_census_mech_a.py` | 29,009 | `4ae45f2aebd9` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL (false `on_circle == 0` check)** |
| **J** | `mech_a_multizone_prototype.py` | 12,050 | `f0049f9a5dd1` | 0 | `0` | `0` | `0` | `bc5ffb0cb96a7b5b` | **PASS (FIXED! `-I` safe)** |
| **J** | `mhd_glide_dynamo_probe.py` | 26,313 | `66995a33a3f0` | 0 | **`1`** | **`1`** | **`1`** | `3cdc826592827ac7` | **FAIL (L276 `exp_pos series not contracted`)** |
| **G** | `verify_foundry_theorems.py` | 15,838 | `e527fad83536` | 0 | `0` | `0` | `0` | `a1d5d3ed0377e0cb` | **PASS** |

*Scan:* 0 `TODO`, 0 `FIXME`, 0 `mock`, 0 `dummy`, 0 `except Exception` across all 7 scripts.

---

## 2. Detailed Findings

### Swarm F (`grok-buckmaster-unlocks`) — **100% GREEN**
- `verify_quat_rns_tc.py` (`9b4d32e5ba10`): Round-5 `-I` & `numpy` issues **FIXED**; all 3 R4 modes exit `0`, empty stderr, byte-identical `a5c05425c390c163`.
- `verify_dss_monodromy_u3.py` (`9795948ab0ac`): PASS all 3 modes, empty stderr, byte-identical `18f0e806f8ffaaa5`.

### Swarm I (`grok-tangential-relation-algebra`) — **100% GREEN**
- `metallic_escapement_lab.py` (`15701b5737ec`): PASS all 3 modes, empty stderr, byte-identical `4bbd84b189837a04` (`failures=0`, honest negative verdicts: `VERDICT_B lock_resistance=FAIL dissipation_metallic=FAIL`, `VERDICT_C beats_uniform_energy=FAIL resonance=STANDARD_FLOQUET`).
- **Independent Theorem A1 check (`METALLIC_CLOCK_OPERATORS.md:35–55`):** `g_n(k) = gcd(U_n(k), U_{n-1}(k)-1)` matches `V_{n/2}` (`n≡2 mod 4`), `gcd(k,2)*U_{n/2}` (`n≡0 mod 4`), `2` (`n≡3 mod 6, k odd`), `1` (otherwise) with **0 mismatches across all 480 `(k, n)` pairs** (`k=1..12, n=1..40`). Exact spot values confirmed: `g_24(1)=144`, `g_24(2)=27720`, `g_24(3)=467280`, `g_24(4)=14930352`.

### Swarm G (`grok-phase0-diffusion-gauge`) — **100% GREEN**
- `verify_foundry_theorems.py` (`e527fad83536`): PASS all 3 modes, empty stderr, byte-identical `a1d5d3ed0377e0cb`.

### Swarm J (`grok-u1-mhd-mechanism-a`) — **1 FIXED, 2 LIVE FAILURES**
- `mech_a_multizone_prototype.py` (`f0049f9a5dd1`): Round-5 `-I` import **FIXED**; all 3 R4 modes exit `0`, empty stderr, byte-identical `bc5ffb0cb96a7b5b`.
- **`exterior_census_mech_a.py` (`4ae45f2aebd9`) — FAIL (`rc=1`, all 3 modes):**
  Exact 4-leaf witness printed:
  `[(15, 0, 131, 'straddle', 'nw', 0, 132), (15, 0, 132, 'straddle', 'sw', 0, 132), (15, 131, 0, 'straddle', 'se', 132, 0), (15, 132, 0, 'straddle', 'sw', 132, 0)]`
  Because `132 * (40960 / 2^15) = 132 * (5/4) = 165` **exactly** on both axes `(0, 165)` and `(165, 0)`, the circle `|y| = 165` legitimately touches those 4 level-15 grid corners! Update the script's `on_circle == 0` check to explicitly classify/verify those 4 axial touches.
- **`mhd_glide_dynamo_probe.py` (`66995a33a3f0`) — FAIL (`rc=1`, all 3 modes, line 276):**
  `FAIL exp_pos series not contracted` — triggered at line 275 (`if value >= Fraction(terms + 1): fail("exp_pos", "series not contracted")`). Either increase `terms` (or perform `exp(x) = exp(x/2^s)^{2^s}` argument halving) so the rational Taylor bound stays contracted for large `value`!
