You are a frontier pure-mathematics formalizer building a landmark, 100% self-contained **Lean 4.37.1 (`Init`-only, ZERO Mathlib, ZERO external dependencies)** + exact Python bilateral verification monument for **`[REDACTED_SECRET:private_org_ref]`**:

**Study:** *Exact Combinatorial Game Theory, Conway Nimber Fields, Wythoff Golden-Ratio Beatty Positions, Dyadic Rationals, and Infinitesimal Obstructions*
**Target deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/deliverable/`
**Target final receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/OPUS56_V39_REPORT.md`

---

### MANDATORY RULES (ZERO EXCEPTIONS)
1. **CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).** NEVER touch the GPU!
2. **Lean `v4.37.1` (`Init`-only):**
   - `lean-toolchain` MUST be `leanprover/lean4:v4.37.1`.
   - `lakefile.toml` MUST have ZERO external packages/dependencies.
   - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `partial` in any theorem/proof!
   - Build MUST pass `lake build --wfail` (`0` warnings) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v CombinatorialGames` (`exit 0`)!
   - Generate `AxiomAudit.lean` printing `#print axioms` for EVERY single public `theorem`/`lemma` in the project, save output to `lean_axioms_receipt.txt`, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or empty `[]`) — ZERO `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`!
   - **CRITICAL:** DELETE `deliverable/.lake/` (or `deliverable/lean/.lake/`) completely BEFORE generating `deliverable/SHA256SUMS`!
3. **Python Exactness & CodeQL Hygiene:**
   - Exact integer/rational arithmetic ONLY (`0` floats anywhere!).
   - `0` bare `assert` statements, `0` shadowed nested loop variables, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` `__pycache__`/`*.pyc`.
   - Must run identically in all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) with byte-identical stdout!
4. **Prose (`apros`) & Clean-Room Hygiene:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Write `deliverable/README.md` and `deliverable/FINDINGS.md` in clean Raz prose (`verify_apros_gate.py <file> --dupes --strict` MUST report `0` errors and `0` warnings on BOTH!).
   - ZERO `/home/` host paths, ZERO internal IDs (`OPUS56*`, `V39`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), ZERO model/vendor/CLI/agent names, ZERO em dashes (`—`) anywhere in `deliverable/`!

---

### FIVE UNIFIED MATHEMATICAL PILLARS (PROVE EVERYTHING FROM FIRST PRINCIPLES!)

#### Pillar 1 — Finite Impartial Games, `mex`, Nim-Sum (`Nat.xor`) & Full Sprague–Grundy Theorem (`Impartial.lean`)
- Define inductive finite impartial games (`IGame`: finite list of option subgames), exact disjunctive sum `G + H`, outcome classes (`PPos` = second-player win, `NPos` = first-player win), and exact impartial equivalence `G ≈ H` (`PPos (G + H)`).
- Prove ALL `Nat.xor` (`⊕`) abelian group laws (`comm`, `assoc`, `self_cancel`, `zero_left`, `xor_lt_of_bit`, etc.) AND exact `mex` laws (`mex_not_mem`, `lt_mex_mem`, `mex_unique`).
- Define `grundy : IGame → Nat` via `mex` over options and **PROVE THE FULL SPRAGUE–GRUNDY THEOREM**:
  1. `PPos G ↔ grundy G = 0`
  2. `grundy (nim n) = n`
  3. **`grundy (G + H) = grundy G ⊕ grundy H`** (and hence `G ≈ nim (grundy G)` for EVERY finite impartial game `G`!)
  4. **Bouton's Multi-Heap Nim Theorem** as an immediate corollary: a list of Nim heaps is a $\mathcal{P}$-position iff their bitwise XOR is `0`, with constructive winning move whenever XOR $\ne 0$!

#### Pillar 2 — Conway Nimber Multiplication (`⊗`), Fermat-Power Finite Fields $\mathbb{F}_{2^{2^k}}$ & Non-Fermat Obstructions (`NimberField.lean`)
- Define Conway's **Nim-multiplication** `a ⊗ b` via exact recursive `mex` (or equivalent Fermat-power splitting with formal proof of equivalence to the `mex` definition on all tested/general ranges — prove the EXACT general algebraic laws cleanly!).
- Prove the fundamental Nimber ring/field laws on $\mathbb{N}$ (or on Fermat blocks $2^{2^k}$ — state & prove as generally as possible with zero `sorry`!):
  - Commutativity `a ⊗ b = b ⊗ a`, associativity `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)`, distributivity `a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)`, identity `1 ⊗ a = a`, zero `0 ⊗ a = 0`, characteristic `2`.
  - Exact Fermat-power squaring identities: `2 ⊗ 2 = 3`, `4 ⊗ 4 = 6`, `16 ⊗ 16 = 24`, and general `2^{2^k} ⊗ 2^{2^k} = 2^{2^k} ⊕ 2^{2^k - 1}` (equivalently `3/2 * 2^{2^k}`!).
  - Exact finite field certification on **$\mathbb{F}_2$ (`< 2`), $\mathbb{F}_4$ (`< 4`), $\mathbb{F}_{16}$ (`< 16`), and $\mathbb{F}_{256}$ (`< 256`)**: closure under `⊕` and `⊗`, zero-divisor freedom (`a ≠ 0 → b ≠ 0 → a ⊗ b ≠ 0`), and explicit multiplicative inverse for EVERY nonzero element!
  - **Exact Non-Fermat Obstructions:** Prove that non-Fermat 2-power blocks $\{0, \dots, 2^m - 1\}$ fail multiplicative closure for $m \notin \{0, 1, 2, 4, 8, \dots\}$ — explicitly certifying `m = 3` (`2 ⊗ 4 = 8 ≥ 8`), `m = 5` (`2 ⊗ 16 = 32 ≥ 32`), `m = 6`, `m = 7`, AND proving the general obstruction whenever `m` is not a power of `2` (or for all odd $m > 1$ / non-powers-of-2)!

#### Pillar 3 — Subtraction Games, Wythoff's Game & Exact Integer Golden-Ratio Beatty Theorem (`WythoffBeatty.lean`)
- Formalize finite subtraction games `SubGame S n` (removing $s \in S$ stones), proving exact Sprague–Grundy periodicity for classic families:
  - $S = \{1, \dots, k\}$ (`grundy n = n % (k + 1)` for ALL $n \in \mathbb{N}$!)
  - $S = \{1, 3, 4\}$ (exact period `7`: `0, 1, 0, 1, 2, 3, 2` for ALL $n \in \mathbb{N}$!)
  - $S = \{1, 3, 6\}$ or $S = \{2, 5\}$ (exact period & preperiod proved universally for all $n$!)
- Formalize **Wythoff's Game** on pairs $(x, y) \in \mathbb{N} \times \mathbb{N}$ (remove any positive number from one heap OR equal positive number from both heaps):
  - Define the greedy sequence $(a_n, b_n)$ (`a_n = mex { a_k, b_k : k < n }`, `b_n = a_n + n`).
  - Prove: (i) `{a_n} ∪ {b_n}` partitions $\mathbb{N}$ with zero overlap (`a_i ≠ b_j` for ALL $i, j$ except `(0,0)`), (ii) strict monotonicity $a_n < a_{n+1}$ and $b_n < b_{n+1}$, and (iii) **Wythoff's Theorem**: $(x, y)$ is a $\mathcal{P}$-position of Wythoff's Game **if and only if** $(x, y) = (a_n, b_n)$ or $(b_n, a_n)$ for some $n \in \mathbb{N}$!
  - **Exact Integer Golden-Ratio Beatty Characterization (ZERO FLOATS!):** Define `beattyPhi n` purely in exact integers (`a` is the unique natural number satisfying $a^2 - a n - n^2 < 0 < (a+1)^2 - (a+1) n - n^2$, which is the exact algebraic characterization of $\lfloor n \varphi \rfloor$ since $\varphi^2 - \varphi - 1 = 0$!), prove **Beatty's Theorem for $\varphi$ and $\varphi^2$** (`beattyPhi n` and `beattyPhi n + n` partition $\mathbb{N}^+$ cleanly without floats!), and prove **`a_n = beattyPhi n` for ALL $n \in \mathbb{N}$**!! (Bridging Wythoff's game directly to exact golden-ratio equilibrium geometry!)

#### Pillar 4 — Conway Partizan Games, Dyadic Rationals $\mathbb{Z}[1/2]$ & Infinitesimal Obstructions (`PartizanConway.lean`)
- Define inductive finite partizan games (`PGame`: finite lists `L` and `R` of left/right options), Conway's mutual-recursion order `G ≤ H` (`∀ gL ∈ G.L, ¬(H ≤ gL)` and `∀ hR ∈ H.R, ¬(hR ≤ G)`), equivalence `G ≈ H` (`G ≤ H ∧ H ≤ G`), strict order `G < H`, fuzziness `G ∥ H`, negation `-G`, and disjunctive sum `G + H`.
- Prove ALL fundamental Conway order & group laws:
  - Reflexivity `G ≤ G`, transitivity `G ≤ H → H ≤ K → G ≤ K`, zero laws `G + 0 ≈ G`, commutativity `G + H ≈ H + G`, associativity `(G + H) + K ≈ G + (H + K)`, exact inverse `G + (-G) ≈ 0`, and order monotonicity `G ≤ H → G + K ≤ H + K`!
- Embed ALL **Conway Dyadic Rationals** `dyadic (k : Int) (n : Nat)` (representing $k / 2^n$) into `PGame`:
  - Prove exact order-preserving embedding: `dyadic k1 n1 ≤ dyadic k2 n2 ↔ k1 * 2^n2 ≤ k2 * 2^n1`!
  - Prove exact additive homomorphism: `dyadic k1 n1 + dyadic k2 n2 ≈ dyadic (k1 * 2^n2 + k2 * 2^n1) (n1 + n2)`!
  - Prove **Conway's Number-Avoidance / Simplicity Check** on canonical dyadics!
- **Exact Non-Number & Infinitesimal Obstructions (HEADLINE THEOREMS!):**
  1. **Star `* = {0 | 0}`:** Prove `* ∥ 0` (fuzzy / incomparable with `0`), `* + * ≈ 0`, and `*` is NOT equivalent to ANY dyadic rational (`∀ k n, ¬(* ≈ dyadic k n)`)!
  2. **Up `↑ = {0 | *}` (GENUINE CONWAY INFINITESIMAL!!):**
     - Prove **`0 < ↑`** (strictly positive!).
     - Prove **`∀ n : Nat, ↑ < dyadic 1 n`** (strictly smaller than $1/2^n$ for **EVERY** $n \in \mathbb{N}$!!)!
     - Prove `∀ m : Nat, m • ↑ < dyadic 1 n` (even finite multiples of `↑` stay strictly below every positive dyadic $1/2^n$!!)!
     - Prove **`↑` is NOT equivalent to ANY dyadic rational**!
  3. **Switch `±x = {x | -x}` (`x > 0`):** Prove `±x ∥ 0`, `±x + (-±x) ≈ 0`, and strict dominance `-x < ±x < x` while `±x` is incomparable with every dyadic in `(-x, x)`!

#### Pillar 5 — Bilateral Exact Certificate Verifier + `>= 600` Random Mutant Lean==Python Parity (`Certificates.lean` + `verify_independent.py`)
- Implement a clean tagged exact integer certificate verifier identically in Lean 4.37.1 (`Certificates.lean`, with formal soundness theorems linking every accepted verdict to Pillars 1–4!) AND pure stdlib integer Python (`verify_independent.py`):
  - Certificate kinds covering ALL 4 pillars: `nim_position`, `nimber_field_op`, `non_fermat_obstruction`, `subtraction_period`, `wythoff_beatty`, `dyadic_order`, `infinitesimal_gap`, `switch_fuzziness`!
  - Typed fault codes for tampered/malformed certificates!
- Include `>= 60` stored certificates (`certificates.json`: accepted + tampered + malformed) AND run **`>= 600` random mutations** cross-checked for **100% Lean kernel == Python verdict parity INCLUDING exact fault code** (`mutation_parity.json`)!

---

### PACKAGING & FINAL CHECKS
1. Run `lake build --wfail`, `lake env "$HOME/.local/bin/leanchecker" --fresh -v CombinatorialGames`, and `lake env lean AxiomAudit.lean > lean_axioms_receipt.txt`.
2. Run `verify_independent.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout!
3. Run `verify_apros_gate.py --dupes --strict` on `deliverable/README.md` and `deliverable/FINDINGS.md` (`0/0` on both).
4. DELETE `deliverable/.lake/` completely, verify `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes, generate `deliverable/SHA256SUMS` and verify `sha256sum -c --status SHA256SUMS`!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/OPUS56_V39_REPORT.md` (`<= 45` lines) summarizing theorem counts, axiom audit, mutant parity, 3-mode stdout SHA-256, `SHA256SUMS` count & digest, and `apros` results!
