# ASTRA122 · LPI-454 exact replay

[Report](astra122_hume_metallic_clock_whypeel_bedrock/ASTRA122_CLOCK_WHYPEEL_BEDROCK_REPORT.md) · [Verifier](astra122_hume_metallic_clock_whypeel_bedrock/verify_clock_whypeel_bedrock.py) · [Census](astra122_hume_metallic_clock_whypeel_bedrock/PERIODIC_STATES.tsv)

- H1 gives $q^2+1$ periodic states and Smith plus one at every age. Zero and the Parry fixed point share the zero class.
- H2 first collides at $q=2$ in class $(1,0,1)$, with 10 states over 8 residues. Four gaps give the all-$q$ signed correction.
- Cubic $q=1$ through $16$ and quartic $q=1$ through $5$ give 19,571 exact rows. Quartic totals are $1,26,89,286,625$.
- H3 gives $p^{4-r}$ returns at the base matrix period. Rank one occurs exactly for odd $p\mid m^2+4$.
- Rank zero includes $(m,p)=(2,13),(2,31),(3,241)$. No Fibonacci example through 251.
- At $3722/2705$, the half orbit has denominator $2705^n$ for $n\ge1$. A positive rational repeats with period five.
- H1 passed 24,576 return checks. H3 covered 1,296 prime-parameter pairs and 146,715 individual lifts.

Python 3.14.8 with `PYTHONDONTWRITEBYTECODE=1` and integer nanosecond wall times

| Mode | Wall ns | Exit | stderr |
|---|---:|---:|---:|
| `-I -B` | 5783193165 | 0 | 0 B |
| `-I -O -B` | 9627306015 | 0 | 0 B |
| `-I -B -W error` | 10741479568 | 0 | 0 B |

All three stdout streams were byte-identical at 3,118 bytes. `PYCACHE=0`.
Stdout SHA-256 `f124257cf95e933e3d8d79e4d446cea42fb3b4e55d4b38fe17b47f75ad879a8b`
