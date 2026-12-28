# Local Codex Astra Blitz #4: `1337isnot1337/solved-conjectures` + `kolinhuang0427` + `formal-conjectures` Local Conjecture-Cracker (CPU-Only C++ + Standalone `Lean 4.37.1`)

## Mission
Mine our **LOCAL** repository portals — specifically:
1. `$HOME/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (`1337isnot1337/solved-conjectures`),
2. `$HOME/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/` (OpenAI Dec-25 8 papers notes/extractions),
3. Any local `formal-conjectures` / `kolinhuang0427` / `dujella` / `kintali` / `lpi173_blitz` notes under `$HOME/Projects/expedition/scratch/`
— extract the **exact bare mathematical operators** from 1337's latest solved conjectures, and deploy them with fast local C++ (`g++ -O3`, max 2 threads), exact Python (`int`, `fractions.Fraction`), and standalone `Lean 4.37.1` (`import Init` ONLY) to **CRACK AN OPEN CONJECTURE OR PROVE A STRICT NEW RECORD / DISPROOF / INFINITE FAMILY EXTENSION**!

## Strict Host & Hygiene Rules
- **CPU ONLY, ZERO GPU / ZERO ML TESTING** (`CUDA_VISIBLE_DEVICES=""`).
- Cap threads to **2 threads max** (`OMP_NUM_THREADS=2`, max 2 C++ threads).
- **NO Mathlib `lake build`!** Build ONLY a lightweight standalone `Init`-only Lean 4.37.1 project (`<500 MiB` RAM), verified with `lake build --wfail`, `#print axioms`, AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`).
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local4_1337_conjecture_crack/`. NEVER modify files inside `scratch/portals/solved_conjectured_1337/repo` (read-only portal!).

## Step 1: Bare-Operator Excavation from `1337isnot1337/solved-conjectures`
1. Scan the newest commits / files in `$HOME/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (check `git log -n 20 --stat` and list all conjectures solved there!).
2. Strip vocabulary to bare operators (`Stage A -> B`): What algebraic / combinatorial / modular / exact-LP / parity / incidence / extremal machinery actually closed those conjectures?
3. Identify **3–5 genuinely OPEN sibling conjectures or sharp finite extensions** where that EXACT bare operator (or its dual/next-parameter lift!) can produce a **GENUINE NEW RESULT (`N2` or `N1`)**:
   - e.g., an open problem in `erdosproblems.com` / `google-deepmind/formal-conjectures` (remember: verify carefully that it is NOT already solved in 1337's repo or our own `scratch/`!), OR
   - a **strictly stronger infinite-family generalization / sharp threshold / exact extremal constant** extending one of 1337's solved conjectures or `kolinhuang0427`'s high-dim divisor bound / Dujella's Diophantine/torsion-quad bounds!

## Step 2: Fast C++ (`g++ -O3`) & Exact Proof Execution
Attack your highest-yield target(s) seriously:
- Build fast C++ (`g++ -O3`, max 2 threads) search/verification + exact rational/integer Python (`int`/`Fraction`) proof generators.
- If a candidate target resists after 5–7 minutes, record the exact minimal obstruction cleanly and pivot immediately to your next highest-EV open target!
- Require **TWO zero-shared-code exact oracles** (`int` / `fractions.Fraction`, zero floating point!) confirming every finite witness, counterexample, or rational dual certificate.

## Step 3: Standalone `Lean 4.37.1` (`import Init`) Formal Proof + `leanchecker --fresh`
Build a clean standalone `Init`-only Lean 4.37.1 package inside `local4_1337_conjecture_crack/deliverable/lean/`:
- Prove BOTH the **general universal mathematical theorem** (no mere finite `decide` table alone — prove the structural infinite-family / algebraic theorem!) AND any concrete counterexample / record witness!
- Verify `lake build --wfail`, `#print axioms` (0 `sorry`, 0 custom axioms), and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!

## Step 4: Deliverable & Receipt
Stage a PR-ready `deliverable/` directory (`README.md`, `FINDINGS.md`, `SHA256SUMS` 100% OK, C++ + dual Python oracles, Lean proofs) and write a crisp receipt at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local4_1337_conjecture_crack/ASTRA_LOCAL4_RECEIPT.md`
(Include: exact 1337 bare-operator lineage, exact new theorem/disproof/record statement, prior-art check, dual-oracle verification, Lean + `leanchecker` RC=0 receipts, `SOP-27` Why-Peel, and honest `N0/N1/N2` novelty tag!).
