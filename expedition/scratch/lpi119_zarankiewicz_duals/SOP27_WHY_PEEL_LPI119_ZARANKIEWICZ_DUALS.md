# SOP-27 Why-Peel · LPI-119 · EXP-LPI119-DUAL · Zarankiewicz 13x15 Farkas duals

BEDROCK_MARKER: YES

N0 (upstream, credited): z(13,15;3,4) = 114, Howe/Huffman/Kohlmeyer/Kruer, Hexagon 2611.00319v1; 6,019 integer duals archived by JENW1N at commit 10385847932c (CC BY 4.0). Note: the dispatch brief said z(13,15;2,2); the archive is (3,4). Corrected everywhere public.
N1 (new): canonical free-variable Farkas form (S154 convention: y free on equalities, yᵀA ≥ 0, yᵀb < 0) with zero acceptance drift vs direct test on all 6,019; support-one characterisation (empty class ⇔ support 1); hitting-set lower-bound theorem and exact minimum-support certificates with checkable primal witnesses for the proved subset (numbers in receipt).

- L0 Observation: upstream supports reach 38; exact minima on proved pairs are often ~1/3 of upstream.
- L1 Mechanism: solver vertices are not sparsity-optimal; surplus coordinates only balance each other.
- L2 Structure: min-support Farkas = min hitting set of complements of feasible subsystems (MUS/MCS hitting-set duality, implicit hitting set loop).
- L3 Provability: lower bound needs only primal rational points + finite transversal search; no solver trust.
- L4 Meaning: empty-class pairs collapse to one coordinate; populated pairs' minimal supports name the few degree classes / edge balances carrying the contradiction.
- L5 Bedrock: Farkas with free equality multipliers + "certificate support meets every feasible-subsystem complement".

LPI-95 5-lens neighbours (U-1..U-5):
- U-1 (same object): finish remaining populated pairs with the resumable search.
- U-2 (dual lens): min-L1 at fixed minimal support; rigidity of margin-1 cases.
- U-3 (transport): shared support patterns across neighbouring degree pairs.
- U-4 (formal): Lean inequality count before/after (no lake builds here; LAKE_BUILDS=0).
- U-5 (method export): the witness-family lower bound applies to any type-count LP corpus (other z(m,n;s,t) archives).

FUTURE_BACK_UNLOCKS: see FUTURE_BACK_UNLOCKS.md.
