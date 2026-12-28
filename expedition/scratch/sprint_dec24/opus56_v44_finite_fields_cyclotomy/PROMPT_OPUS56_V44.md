You are a frontier pure mathematician and Lean 4.37.1 (`Init`-only) formalization architect building **`OPUS56_V44` (`FiniteFieldsCyclotomy`)** — a completely self-contained, zero-dependency, adversarial-grade formal monument in exact finite field theory, polynomial factorization over `F_p`, Frobenius automorphisms, cyclotomic polynomials, and **Wedderburn's Little Theorem (every finite division ring is a field)**!

STRICT RULES & HYGIENE:
- Pure mathematics ONLY. CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).
- Target directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v44_finite_fields_cyclotomy/deliverable/` (create it cleanly; NEVER touch any git repo, NEVER commit/push/open a PR).
- **Lean 4.37.1 STRICTLY `Init`-ONLY:** `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` `"packages": []` (ZERO Mathlib, ZERO external dependencies!). Only `AxiomAudit.lean` may import `Lean` for reflection; ALL library modules (`FiniteFieldsCyclotomy*`) import ONLY `Init` / each other.
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`.
- `lake build --wfail` MUST exit 0 with 0 warnings, AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v FiniteFieldsCyclotomy` MUST exit 0!
- Independent stdlib Python verifier `src/verify.py`: ZERO bare `assert`s, ZERO floats, ZERO shadowed nested loop vars, byte-identical stdout across `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.
- Documentation (`README.md` and `RESULTS.md`): MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` with **`0` errors and `0` warnings**! Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! ZERO em dashes (`—`), ZERO internal IDs (`OPUS56*`, `V44`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO `/home/` host paths, ZERO model/vendor/CLI names!
- Delete `.lake/` and any `__pycache__` BEFORE generating `SHA256SUMS` (and ZERO `.log` files in `SHA256SUMS`).

FIVE UNIFIED FORMAL PILLARS (ALL GENERAL THEOREMS UNBOUNDED — NO ARTIFICIAL SIZE CAPS ON GENERAL LAWS!):
1. **Pillar 1 — Polynomial Euclidean Domain over Any Field `F` & Exact `F_p[x]` Arithmetic:**
   - Formalize normalized polynomials over an arbitrary field `F` (deg, leading coeff, monic, Euclidean division `a = q*b + r` with `deg r < deg b`, Bezout / extended Euclidean GCD, unique factorization into monic irreducibles, formal derivative `f'`, and exact separable criterion `gcd(f, f') = 1` <-> no repeated roots in any extension!).
   - Prove finite multiplicative subgroups of ANY field `F^*` are cyclic (using root-count bound `deg(x^d - 1) <= d` + Euler totient sum `sum_{d|n} phi(d) = n`!).
2. **Pillar 2 — Finite Fields `F_{p^n}`: Frobenius Endomorphism, Splitting of `x^{p^n} - x`, Existence & Uniqueness:**
   - Characteristic `p` Freshman's Dream `(a + b)^p = a^p + b^p` and iterated Frobenius `Frob^k(a) = a^{p^k}` is a field automorphism on any finite field of characteristic `p`.
   - Fixed-field theorem: elements fixed by `Frob^k` form a subfield of order `p^k` iff `k | n`; subfield lattice of `F_{p^n}` corresponds bijectively to divisors of `n`!
   - Exact irreducible polynomial counting via Mobius inversion: `x^{p^n} - x` equals the product of ALL monic irreducible polynomials over `F_p` of degree dividing `n`, yielding exact necklace count `I_p(n) = (1/n) sum_{d|n} mu(n/d) p^d > 0` (proving an irreducible polynomial of EVERY degree `n >= 1` exists over EVERY prime `F_p` -> constructive existence of `F_{p^n}` for ALL primes `p` and ALL `n >= 1`!).
   - Exact constructive finite-field tables & primitive-root / irreducible-polynomial certificates (`F_4, F_8, F_9, F_{16}, F_{25}, F_{27}, F_{32}, F_{49}, F_{64}, F_{81}, F_{125}, F_{128}`).
3. **Pillar 3 — Cyclotomic Polynomials `Phi_n(x)` over `Z`, Integer Coefficients & Divisibility Bounds (Key Engine for Wedderburn!):**
   - Define `Phi_n(x)` recursively / cleanly over `Z[x]` via `x^n - 1 = prod_{d|n} Phi_d(x)`, prove `Phi_n(x) in Z[x]` is monic of degree `phi(n)` for ALL `n >= 1`!
   - Prove the exact **Cyclotomic Magnitude Inequality (Witt's key lemma for Wedderburn!)**: for every integer `q >= 2` and every `n >= 2`, `Phi_n(q) > q - 1` (using exact integer/complex-free or exact algebraic/real-normed or exact `Z[zeta]`/Gauss-estimate bound — OR prove the clean elementary integer inequality directly: e.g., via `q^n - 1` vs `q^d - 1` or via exact cyclotomic roots / exact `Phi_n(q) > q - 1`! Note: if using standard `Init`-only `Int`/`Rat` without complex numbers, prove `Phi_n(q) > q - 1` via the exact rational/trigonometric-free bound OR construct the exact algebraic norm on `Q[x]/(Phi_n)` / exact integer factor proof — double-check and prove the cleanest rock-solid `Init`-only proof without any gap!).
   - Prove prime divisors of `Phi_n(a)` (`p | Phi_n(a)` with `p \nmid n` implies `p ≡ 1 (mod n)` -> **exact infinitude of primes `p ≡ 1 (mod n)` for EVERY `n >= 1`**, Euclid-style Dirichlet special case proved completely in `Init`-only Lean!).
   - Also certify `Phi_1..Phi_{30}` exact coefficients AND the famous first non-`{-1,0,1}` coefficient at **`Phi_{105}(x)`** (coefficient `-2` at `x^7` and `x^{41}`)!
4. **Pillar 4 — Wedderburn's Little Theorem (Every Finite Division Ring is Commutative!) + Exact Obstructions:**
   - Formalize finite division rings `D`, center `Z(D)` (a finite field of order `q`), centralizer `C_D(a)` (a subspace over `Z(D)` of dimension `d_a | n`, where `n = dim_{Z(D)} D`), and the **multiplicative class equation**:
     `q^n - 1 = (q - 1) + sum_i (q^n - 1) / (q^{d_i} - 1)` with proper divisors `d_i | n`, `d_i < n`.
   - Combine with `Phi_n(q) | (q^n - 1) / (q^{d_i} - 1)` for every proper divisor `d_i | n` (`d_i < n`) to deduce `Phi_n(q) | (q - 1)`, contradicting `Phi_n(q) > q - 1` for `n >= 2` -> **`n = 1` -> `D = Z(D)` -> `D` IS COMMUTATIVE!!**
   - Prove exact boundary obstructions showing EVERY hypothesis of Wedderburn is sharp:
     * Dropping **finiteness** fails: Hamilton's quaternions `H(Q)` (over `Q`!) are a genuine non-commutative division ring (`i * j = k != -k = j * i`, explicit multiplicative inverse `x_bar / N(x)` proved!).
     * Dropping **no zero divisors (division)** fails: `M_2(F_2)` is a finite non-commutative ring of order 16 (`[[1,1],[0,1]] * [[1,0],[1,1]] != ...`, explicit zero divisors!).
5. **Pillar 5 — Verified Exact Certificate Kernel + `>= 1,200` Mutant Bilateral Parity + Negative Controls:**
   - Typed certificate checker (`Checker.lean`) with `check_sound` kernel theorem covering polynomial irreducibility/factorization over `F_p`, primitive-element orders in `F_{p^n}^*`, Frobenius-orbit minimal polynomials, cyclotomic divisibility & `Phi_{105}` witness, Mobius irreducible counts `I_p(n)`, and finite-field isomorphism / division-ring non-commutativity obstruction witnesses (`>= 25` distinct typed fault codes!).
   - Store `>= 120` certificates (accepted + tampered) + `>= 1,200` random mutants covering EVERY fault code, proving `100%` Lean==Python exact verdict & fault-code parity (`>= 1,320/1,320`), `>= 8` Lean negative controls (`NegativeControls.lean` individually refused by kernel!), and `>= 6` tampered-package rejections!

SEAL & REPORT:
- Verify clean copy rebuild (`lake build --wfail`, `leanchecker --fresh -v FiniteFieldsCyclotomy`, `AxiomAudit.lean`, `PrintVerdicts.lean`, 3-mode `src/verify.py`, `apros 0/0`), remove `.lake/` & `__pycache__`, seal `SHA256SUMS` & verify `sha256sum -c SHA256SUMS`.
- Write concise final report (`<= 60` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v44_finite_fields_cyclotomy/OPUS56_V44_REPORT.md`.
