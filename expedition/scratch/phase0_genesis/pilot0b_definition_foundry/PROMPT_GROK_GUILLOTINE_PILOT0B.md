# Independent Cross-Family Adversarial Guillotine: Phase-0 Pilot 0B-Carbon (`LPI-490`)

You are an **independent xAI Grok-4.7 adversarial referee** auditing Gemini-4-Carbon's Phase-0 Definition Foundry claim in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0b_definition_foundry/CARBON_DEFINITION_FOUNDRY_PILOT0B.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0b_definition_foundry/oracle_zero_shot_carbon_pilot0b.py`

## Mission (Zero Shared Code — Try Hard to Break & Relabel-Kill It!)
1. **Read** `CARBON_DEFINITION_FOUNDRY_PILOT0B.md` completely and inspect `oracle_zero_shot_carbon_pilot0b.py` ONLY to understand the exact mathematical definitions and claimed predictions (do NOT reuse its helper code!).
2. **Independent Zero-Shared-Code Replay & Torture Test:** Write your own standalone pure-stdlib Python script `grok_guillotine_pilot0b.py` (exact `fractions.Fraction` / `int` / exact cyclotomic or rational arithmetic, run via `python3 -I -B`) to independently test EVERY major claim of the winning primitive `D*` (**Probed Frobenius Algebra `(A, tau, P)`**):
   - **Check 1 (Algebraic Collapse of W1–W5):** Does the 12-line spec genuinely collapse the walls without smuggling hidden extra hypotheses? Check edge cases, sign conventions, and whether W5 curl split holds or hides assumptions.
   - **Check 2 (Zero-Shot #1 — 4-Qubit Pauli Tomography / Forbidden-5 Ceiling):** Independently construct the 4-qubit Pauli algebra / abelian Frobenius algebra, test **Reciprocal Hull Duality** `h_k(w) = h_{m-1-k}(w^{-1})`, test the `15x15` harmonic collapse, and **ACTIVELY HUNT FOR A COUNTEREXAMPLE to the Forbidden-5 ceiling (`h_2 <= 4`)**! Try adversarial weights (signed, sparse, degenerate, near-singular, structured Reed-Muller / bent functions / Hadamard weights) over `Q` (and finite fields if applicable). Can you achieve `h_2 = 5` (or higher) inside a genuine Frobenius algebra, or is `h_2 <= 4` a real algebraic theorem (and if real, is it actually a disguised known theorem like MacWilliams/Gleason/coding-theory Singleton/Plotkin/Griesmer bound or Schur-ring hull bound)?
   - **Check 3 (Zero-Shot #2 — PT-Symmetric Gain/Loss Rings):** Independently test `h_k(C_{2r})` for `r = 2, 3, 4, 5, 6, 7, 8` (including odd and even `r` beyond `C_10`, `C_12`!). Does the claimed formula `min(2k+1, max(0, 2r-1-2k))` hold universally or break for some `r` / non-uniform gain-loss profiles?
   - **Check 4 (Zero-Shot #3 — 2-WL Cospectral `srg(16,6,2,2)` Rook vs Shrikhande):** Independently construct the adjacency matrices of Rook `L_2(4)` and Shrikhande `16`, verify they are cospectral `srg(16,6,2,2)`, and independently compute the Frobenius cubic tensor `C_3` slice min-rank! Does it truly split `2` vs `4`, AND is this genuinely new or equivalent to known 3-WL / Bose-Mesner / Terwilliger / Weisfeiler-Leman cubic tensor invariants (triangle counts / `A_i` entrywise products / Krein triples)?
   - **Check 5 (Anti-Relabeling Audit):** Is `Probed Frobenius Algebra (A, tau, P)` genuinely a **new unlabelled structural primitive (`N2`)**, a **useful unifying repackaging with real zero-shot power (`N1`)**, or a **disguised relabeling of classical objects** (Frobenius algebras + Hankel/Bezoutiant/Bilinear-form hull / LCD codes / Bose-Mesner Terwilliger subconstituent algebra / Gorenstein Artin algebras)? Be brutally honest!

## Deliverable (Strict)
Write ONE concise report (<= 95 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0b_definition_foundry/GROK_GUILLOTINE_PILOT0B.md`

Must start with:
- **Verdict:** one of `GENUINE_NEW_PRIMITIVE_SURVIVED` (`N2`), `USEFUL_UNIFICATION_PARTIAL_NOVELTY` (`N1`), `KILLED_RELABELING` (`N0`), or `FALSIFIED_COUNTEREXAMPLE` (with exact counterexample!).
- Exact independent oracle command & SHA-256 of `grok_guillotine_pilot0b.py` + exact numerical table of every check (including any counterexample found or attempted adversarial sweeps).
- Clear recommendation: `ESCALATE_PHASE1_THEOREM`, `RETAIN_AS_ENGINE_LENS`, or `CLOSE_IN_PHASE0`.
