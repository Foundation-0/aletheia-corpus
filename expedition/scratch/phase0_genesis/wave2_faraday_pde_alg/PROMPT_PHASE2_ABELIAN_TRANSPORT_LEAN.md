# Phase-2 Lean 4.37.1 Formalization & PR Staging: Abelian Signed Transport Stabilization

## Verified Theorem Package (Already Cleared Cross-Family Audit!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/FARADAY_WAVE2_PDE_ALG_ANOMALIES.md` (Anomaly A: Signed Transport on Finite Abelian Groups!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/miracle_w2a_transport.c` (and any companion check scripts in that dir)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/NEON_PROOFCHECK_MIRACLE1_AND_W2A.md` (cross-family verification receipt: `SURVIVED_SHIP_MATH0`!)

## Staging Target
Create a clean, self-contained PR staging directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/math0_pr_stage_transport/`
representing `studies/abelian-signed-transport/` for a public PR to `Foundation-0/math0`.

## Deliverables Inside `math0_pr_stage_transport/`
1. **`AbelianSignedTransport.lean`** (Pure `Init`, ZERO Mathlib imports, Lean `4.37.1`!):
   - Formalize the finite abelian signed transport operator $G$ cleanly over an arbitrary finite abelian group (or explicit finite abelian group structure with commuting left-translation generators and order $L$) AND prove the general algebraic stabilization theorem $G^{2L-1} = G^{L-1}$ (or the exact general theorem stated & verified in Anomaly A!) with **ZERO `sorry`, ZERO `admit`, ZERO custom axioms**!
   - Also formalize the **sharpness lower bound** ($G^{2L-2} \ne G^{L-2}$ on explicit abelian witness, proving $2L-1$ is exact) AND the **non-abelian failure witness** ($A_4$, order-3 generators, failing stabilization at $2L-1 = 5$ and taking $9$ steps — exact decidable/computational witness in Lean!).
   - Verify with `lean` AND standalone `leanchecker --fresh` (NEVER call `leanchecker --help` or `-h` — Lean 4.37.1 OOM bug!) AND `#print axioms` audit (only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`, or none!).
   - MANDATORY K-06 RESOURCE GUARD: Wrap ALL `lean` / `leanchecker` invocations with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`
     (Use `$(which lean)` / `elan` Lean `4.37.1`, e.g. check `lean --version` first; check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/` or `$HOME/.elan` if needed for the exact `lean` + `leanchecker --fresh` invocation command used in `math0#632`!)
2. **`verify_abelian_signed_transport.py`** (Pure Python stdlib, ZERO floats, ZERO bare `assert`s, R4 3-mode parity!):
   - Must pass ALL 3 modes identically:
     - `python3 -I -B verify_abelian_signed_transport.py`
     - `python3 -I -O -B verify_abelian_signed_transport.py`
     - `python3 -I -B -W error verify_abelian_signed_transport.py`
   - Exhaustively checks exact integer/rational orbits across diverse finite abelian groups (cyclic, elementary abelian, products up to order 24+), sharpness witnesses hitting $2L-1$ exactly, AND the non-abelian $A_4$ counterexample (9 steps vs $2L-1=5$)!
3. **`README.md`**, **`PROOF.md`**, **`PR_BODY.md`** — STRICT PUBLIC HYGIENE (`apros` gate!):
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - British English (`characterise`, `formalise`, `stabilise`, etc.), strict ASCII punctuation (`-`, `--`, `'` — ZERO em-dashes, curly quotes, or Unicode arrows/symbols outside standard math where clean ASCII suffices or verify via `verify_apros_gate.py`!), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-0`, `Wave-2`, `Pilot`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names (`Gemini`, `Codex`, `Claude`, `Astra`, `Neon`, `Mistral`, `Grok`, etc.).
   - Include the standard automated-posting disclaimer blockquote in `PR_BODY.md` (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/` or `apros` `SKILL.md` for exact wording).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, AND `PR_BODY.md` — MUST PASS `0/0`!
4. **`SHA256SUMS.txt`** covering `AbelianSignedTransport.lean`, `verify_abelian_signed_transport.py`, `README.md`, `PROOF.md` (`sha256sum -c SHA256SUMS.txt` PASS!).
5. **`STAGE_RECEIPT.md`** (<=35 lines) recording: exact theorem list & count, Lean `4.37.1` build + `leanchecker --fresh` exit codes, `#print axioms` output, R4 3-mode parity outputs, `apros --dupes --strict` results on all 3 markdown files, `sha256sum -c` result, and leak scan = 0.
