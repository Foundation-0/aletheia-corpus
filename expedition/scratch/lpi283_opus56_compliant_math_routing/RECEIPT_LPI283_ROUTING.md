# RECEIPT LPI-283: Opus 5.6 compliant math routing (2026-12-22)

## 98-session totals (96 export + #97 LPI-281 + #98 LPI-282A)
- All 98: 76 pass / 18 fallback / 4 hard stop. opus-5-6 n=84: 64/16/4. sonnet-5-6 n=14: 12/2/0.
- pre_autoswitch_off n=47: 37/10/0. post_autoswitch_off n=51: 39/8/4.
- api_refusal_category: `cryptanalysis` only (29 events, 22 sessions; Opus 5.5 also flagged in 7).
- #97: 5.6 -> 5.5 -> 5, rc=4 under `--fail-on-fallback`. #98: 5.6 -> 5.5, served by 5.5.

## Tiers (details in OPUS56_COMPLIANT_MATH_ROUTING_MANUAL.md)
- GREEN: extremal comb. / graph / spectral, simplex + point-charge geometry, generic LP/SDP, non-crypto Lean, systems.
- AMBER: Collatz, valuation lattice (Erdos #539), polytope volumes, shift rank, matmul rank, Delsarte, Conway 99, unlabelled.
- RED: NT / RH / ABC, F_p / Witt / p-adic, crypto, complexity, quantum, [REDACTED_SECRET:private_org_ref], ML/RL/quant/bio.
- HOLD (added): explicit attacks on deployed crypto -> human review, no model.
- In-sample sweep: 64 prompts with no RED/AMBER keyword, 64 passed. Rules were written after seeing the data.

## Scripts: no bare assert; stdout identical in `-I -B`, `-I -O -B`, `-I -B -W error`
- analyze_opus56_boundaries.py sha256 61da0f95d32e6e46c8a9feb73a49892de9f3efd2635c6e2f85f009ce6a756ac7
  - stdout sha256 (all 3 modes) c847d3250c81ccc347520d28e98cf1ce573186adf2f77325e06bcf47e355d8b5
  - BOUNDARY_STATS_98.json sha256 (all 3 modes) 7a3b633e52ee74cb14b4cc9ea5c82777282aa792bb6b9038f0c61b0f865d0cbb
- check_opus56_route.py sha256 b63f8061807c46af8510baac41d9ca5cfe21ce125418bf84bc8173bab996f41a
  - --self-test stdout sha256 (all 3 modes) 107fd3ae37b0e7072aec4e456a8a6e452ccaedf97b6c94d0fddbdf75feeb7399
- Self-test: 31 checks, 26 labelled dataset cases (GREEN 12, AMBER 10, RED 4), 0 failures.
- Consistency violations in the data: 0.

## Top 6 GREEN targets
1. Erdos #23 odd-girth, k=4 (N^2/81) and general k   2. Brouwer k=3 gap, general k
3. Positive/negative square energy (EFGW)             4. Frankl union-closed, computational frontier
5. Spherical stress cones P698 (run fail-closed; Delsarte-adjacent)
6. Flag-algebra/SDP exact-rational certificates + Lean check (unmeasured; GREEN by policy)

## Limits
- Domain labels are priors; only the refusal event / rc=4 is authoritative. Most subdomain cells have n <= 6.
- RED for ML/RL/quant/bio and the "2x usage through Jan 3" claim come from the brief, not from the data.
