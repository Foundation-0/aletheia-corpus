# SOP-27 Retrodictive Why-Peel & Four-Test False-Bedrock Sieve: `dawncx0825/JSP-000546` (Erdos #672 & Portfolio)

## Target Surprise / Boundary
- **Portal:** `https://github.com/dawncx0825/JSP-000546` (HEAD `42df82f64f7d85cf791057d154f135521ba10885`, 0 commits delta vs prior audit; 34 public author repos, ~20 Erdos/conjecture repos; Plasma extracts list `E0145`, `E0212`, `E0267`, `E0672` all as `claimed`, none registry-verified).
- **Unexpected Structural Finding:** Three distinct claimed solves (`E0145`, `E0212`, `E0672`) across the author's portfolio share a single upstream trust root (unrefereed `OpenAI/math` 810-module snapshot: spectral height inequality, linear forms estimate, strong Bombieri-Lang), while `E0267` ships a 14-line Lean file (`jsp-000230-erdos-267`) claiming a full theorem, and ZERO exact-operator ML/optimization transfers survive Law 5 (`SiliQuant = 0`, HoloSphere FWHT is a keyword collision only).

## Recursive "Why?" Peeling (3 Layers)
1. **Why 1 (Valuation-Mass Contradiction):** Why can `prod_{i=0}^{k-1} (a + i d) = y^l` fail? Every prime `p` dividing the span carries valuation `0 mod l`; the weighted spectral height inequality bounds total weighted valuation mass of `(a:d)` against projective flags, preventing too many maximal-valuation primes from coexisting.
2. **Why 2 (Threshold Split at `k = 35` / `k = 101`):** Why does the weighted inequality leave a finite small-`k` gap? Weight dominance requires the asymptotic slope constant to overtake the number of AP positions, forcing separate Diophantine descent modules (`SixDescent`, `SixSeven`, `Sextic.no_point`, `CubeMap.cube_mid`, `High.eliminate`, `ThirdCheckpoint.lean`) for small `k`.
3. **Why 3 (Finite Descent vs Imported Spectral Height):** Why do small `k` and large `k` split into totally different proof engines? Small `k` lacks asymptotic valuation excess and relies on explicit low-genus curve nonexistence (explicit Faltings/Siegel descent), whereas large `k` relies entirely on the imported 810-module `OpenAI/math` spectral-height machinery.

## Mandatory T1-T4 False-Bedrock Sieve
- **T1 (Prototype / Capacity / Bug Split):** The Lean axiom audit (`propext`, `Classical.choice`, `Quot.sound`) is clean *conditionally* on the imported `oai-lock.json` snapshot (810 locked modules, 0 `sorry`, 0 bad hash per `work/oai_scan.json`), NOT independently rebuilt from scratch here, and formal statement fidelity of the imported Beal/height theorems vs the stated Erdos #672 theorem has not been independently audited.
- **T2 (Basis / Metric / Representation Swap):** Swapping the height-weight basis changes the explicit small-`k` crossover (`k = 35` for `l >= 3`, `k = 101` for squares) and requires re-verifying the rational interval arithmetic in `supplement/bounds.py` and `verification.txt`. Swapping vocabulary into ML/FWHT fails completely (Law 5 obstruction: `P^1` weighted height bound vs fixed Hadamard butterfly; no operator morphism exists).
- **T3 (Dual / Quotient / Inversion Flip):** Inverting the claim asks whether the 3-way `third_checkpoint` dichotomy (sextic curve, `12/14` cube map, `p >= 11`) exhausts all coprime AP residues, and whether `E0267`'s 14-line Lean artifact actually formalizes the claimed signed expansion / two-prime norm argument rather than a stub or imported assumption.
- **T4 (True-Bedrock Certificate vs Open Boundary):** **FALSE_BEDROCK_SUSPECT (CONDITIONAL EXTERNAL TRUST ROOT).** No independent T4 bedrock certificate exists yet because (a) `lean/` has not been independently rebuilt + `leanchecker --fresh`-verified here, and (b) `E0145`, `E0212`, and `E0672` all terminate in an unrefereed external 810-module dependency rather than a standalone self-contained proof.

## Concrete Next Gates
1. Independent `lake build` + `leanchecker --fresh` + statement-fidelity audit of `JSP546.erdos_672` and `ThirdCheckpoint.lean`.
2. Fast pure-math audit of `jsp-000230-erdos-267` (14 Lean lines vs claimed theorem).
3. Shared-trust boundary check across `E0145` (`jsp-000146-lean`) and `E0212`.
