# Track S145 (`EXP-Q35d` / Thread `T7`): Mediterranean, Nabataean & Sub-Saharan African Exact Operators

Pure Python 3 standard-library (`int` + `fractions.Fraction`, zero floats, zero `math` imports, zero bare `assert`s) verifier and adversarial test suite certifying:

1. **`E1` — Antikythera Mechanism Epicyclic Gear Trains:** Metonic (`254/19`, `235/19`), Callippic (`76/4`), Saros (`223/19`, `242/223`, `239/223`), and `53`-tooth apsidal turntable (`477/4237` from $254\cdot 223 - 239\cdot 235 = 9\cdot 53$), interposed against `bayt-al-hikma` Ibn al-Shāṭir (`17/13` vs Ptolemy `3915/2047`) and Al-Fārābī `53-TET`.
2. **`E2` — Petra *Siq* & Roman Aqueduct Schur Hydraulics (`L ⧄ B`):** Stepped-basin surge attenuation (`1/3 -> 64/1365`), *Pont du Gard* `1/4000` series conductance, Lyon *Gier* `123 m` `9`-pipe siphon fault tolerance (`8/9`, `7/9`), Haynsworth inertia additivity, and Gate-5 PSD-vs-indefinite separation against `AUDIT-017/019`.
3. **`E3` — Chokwe *Sona* Mirror-Curve Torus-Knot Theorem (`576/576` Grids):** Exact `loop_count(m, n) == gcd(m, n)` across all $(m, n) \in \{1..24\}^2$ plus 2-opt internal-mirror merge/split obstructions.
4. **`E4` — *Bamana* $\mathbb{F}_2^4$ & Yoruba *Ifá* $\mathbb{F}_2^8$ Parity Algebras:** Exhaustive `65,536`-state Judge even-parity theorem, exact Boolean-polynomial identity with `[16, 11, 4]` `A_16` SECDED syndrome masks, and `FWHT_256` character orthogonality.

## Quick Verification

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 ${flags} verify_s145_mediterranean_africa_operators.py --check s145_mediterranean_africa_certificate.json
  python3 ${flags} test_s145_r5.py -v
done
```
