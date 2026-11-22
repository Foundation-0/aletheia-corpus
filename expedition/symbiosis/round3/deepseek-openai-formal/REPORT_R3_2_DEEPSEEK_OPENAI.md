# Wave 2 — Round 3, Arm R3-2: `deepseek-ai` + `openai` Formal Verification, Lean 4 Prover & Math-Eval Tomography (plus `anthropics/FlashProve` Exact Spectral Obstruction)

**Oracle Class:** `exact+anchor`
**Honest Novelty Classification:**
- **`N2` (New Exact Mathematical Separation Theorem):** **Depth-$k$ Schatten-Nuclear Obstruction Theorem & Isotropy–Spike Duality** proving that `anthropics/FlashProve@9e2bdd8f` `ScaledGramIteration` can *never* certify the exact integer stretch bound $s = \sigma_{\max}(M)$ on any isotropic/Hadamard/equal-singular-value matrix ($\|M\|_F^2 = m \sigma_{\max}^2$, $m \ge 2$) at any finite depth $k \ge 0$, whereas our `AUDIT-027` Reduced Bareiss Division-Free Integer PSD Certifier certifies $s^2 I - M M^\top \succeq 0$ with exact zero slack in a single pass — verified in pure BigInt arithmetic with full coordinate-free orthogonal/scale invariance (`SF-01` #13).
- **`N1` (Live Commit-Pinned Multi-Lab Tomography & Hardened Gates):** Zero-false-alarm audit of `12` read-only `openai` & `deepseek-ai` repos (`165,557` `.lean` files scanned), live reproduction of cross-lab `-O` R4 verdict flips across `openai/prm800k` and `deepseek-ai/DeepSeek-Math` (establishing upstream genealogy for `zai-org/glm-simple-evals` & `QwenLM/Qwen2.5-Math`), live dead-gate meta-verifier & trust-escape discoveries in `DeepSeek-Math-V2` & `DeepSeek-Prover-V1.5`, and hardened v1.2 Lean 4 & exact-rational math-grader gates (`80/80 = 100.0%` `aletheia mutate` R5 killed).

**Ethics & Prior-Art Compliance (Law 4):**
- All external orgs (`openai`, `deepseek-ai`, `anthropics`) were accessed **strictly read-only** (`0` external PRs, issues, or comments).
- **Law-4 Disambiguation (`R3-P05`):** Google DeepMind publishes a proprietary Gemini-Deep-Think math-proving agent named *Aletheia* (`google-deepmind/superhuman@9b620a9`, `Aletheia.pdf`). `Foundation-0/aletheia` is orthogonal: an open, model-agnostic, zero-dependency epistemic methodology and R1–R5 verification CLI.

---

## 1. Pinned Upstream Inventory (`13` Read-Only Repositories)

| Lab / Repo | Pinned Commit SHA | Scope Audited |
|---|---|---|
| `openai/math` | `4eaee87548250b2682affda7d05d947c05554bae` | `162,417` `OAI/` `.lean` files, `418` `ComparatorChallenges/*.json`, `formalization.yaml`, Foundation-0 priority families `107, 130, 160, 161, 167` |
| `openai/NavierStokesAndEuler` | `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` | `2,659` `.lean` files + `ComparatorChallenges/{Euler,NavierStokes}` |
| `openai/ten-proofs` | `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6` | `23` `.lean` files + `12` `ComparatorChallenges` + `formalization.yaml` |
| `openai/PrimeGaps186` | `61340d0b74163003b32756bb16e91d9209a5e330` | `2` `.lean` files (`3` conditional axioms) + `prime_gap_186_certificate.py` (`2,736` lines) |
| `openai/LongGapsBetweenPrimes` | `03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b` | `2` `.lean` files + `comparator.json` |
| `openai/cdc-lean` | `577e9d9ea326d520f80672ee69b830bf1d513df5` | `16` `.lean` files + `CDCLean/Audit.lean` + `VERIFICATION.md` |
| `openai/prm800k` | `7ecc794703b2877f63226f2477a49b34f9b25163` | `prm800k/grading/{math_normalize.py,grader.py}` |
| `openai/simple-evals` | `652c89d0ca9df547706735883097e9537d40dc47` | `math_eval.py`, `common.py` |
| `deepseek-ai/DeepSeek-Prover-V1.5` | `2c4ba9119eef74d0d611f494261b2c5bae98c69a` | `prover/lean/{verifier.py,ast_parser.py}`, `datasets/minif2f.jsonl` |
| `deepseek-ai/DeepSeek-Prover-V2` | `e598a57ea3284997d4a2a168a069fdd5064afbc8` | `minif2f-solutions.zip` (`438` `.lean` files) |
| `deepseek-ai/DeepSeek-Math-V2` | `665c840782baf7faae8a8b244ea313f3cfcc346f` | `inference/{main.py,math_templates.py,utils.py}` |
| `deepseek-ai/DeepSeek-Math` | `b8b0f8ce093d80bf8e9a641e44142f06d092c305` | `evaluation/{data_processing/answer_extraction.py,eval/eval_utils.py}` |
| `anthropics/FlashProve` | `9e2bdd8f...` (live-checked) | `lean/IntegerModel/Bounds/{LeastBoundCheck,ScaledGramIteration,ScaledGramTestOfLeastBoundNumbers}.lean` |

---

## 2. Outgoing Tomography: `openai` Lean 4 Corpus (`165,119` `.lean` Files)

### 2.1 Zero-False-Alarm Soundness Audit (Honest Results)
- **5 Standalone OpenAI Lean 4 Repos (`2,702` `.lean` files):**
  - **`0` hard kernel trust escapes** (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `debug.skipKernelTC`, `sorryAx`, `ofReduceBool`, `trustCompiler`, `@[extern]`, `@[implemented_by]`) in any proof file across `cdc-lean` (`16`), `LongGapsBetweenPrimes` (`2`), `ten-proofs` (`23`), and `NavierStokesAndEuler` (`2,659`).
  - All `50` `sorry`s (`42` in `ten-proofs`, `4` in `NavierStokesAndEuler`, `3` in `PrimeGaps186`, `1` in `LongGapsBetweenPrimes`) reside exclusively in intentional `ComparatorChallenges/*.lean` / `Challenge.lean` specification placeholders; **`0` proof files import any challenge module**.
  - `PrimeGaps186` declares `3` explicit conditional axioms (`kloosterman3_bound`, `kloosterman2_correlation_bound`, `physical_integral_bounds`) matching its `formalization.yaml`. Its Python certificate (`prime_gap_186_certificate.py`) retains `5` bare `assert`s (L121, L211, L304, L393, L564) mitigated at top-level execution by `if not __debug__: raise ArithmeticError(...)` (L795–802), though helper functions `_ladder`/`_group`/`_schedule` remain callable under `-O` if imported directly.
- **`openai/math` (`4eaee875`, `162,417` `OAI/` `.lean` files):**
  - **`0` hard kernel trust escapes** and **`0` imports of `ComparatorChallenges`** across all `162,417` `OAI/` proof files (pre-filtered via `rg` to `457` candidate files and fully comment-stripped by `lean4_audit_v12.py`).
  - Exactly **`3` `@[csimp]` theorems** appear in `OAI/Combinatorics/LowSpaceSubsetSum/Search/{BudgetedOuterLoop.lean:73, BudgetedReplayLoops.lean:69,129}` — verified by source inspection to be kernel-proved tail-recursion equivalences (`theorem execute_eq ... := by ...`), classified cleanly as `LEAN4_CSIMP_REWRITE_NOTICE` rather than false-positive axiom escapes.

### 2.2 Major Structural Finding: `openai/math` Disables Independent Second Kernel (`nanoda`) on `98.8%` of Challenges
- Across all **`418` `ComparatorChallenges/*.json`** in `openai/math@4eaee875`:
  - **`enable_nanoda: false`:** **`413 / 418` (`98.8%`)**
  - **`enable_nanoda: true`:** only **`2 / 418`** (`ArtinParabolicIntersections.json`, `TraceIdealTransportSupport.json`)
  - **`enable_nanoda` omitted:** **`3 / 418`** (`KadisonRingrose.json`, `LocalSmoothing.json`, `UniversalTensorSquares.json`)
- `formalization.yaml` declares **`review.status: "unchecked"`** and indexes `208` `main_results` vs. `418` Comparator JSON configs.
- **Foundation-0 Priority Families (`107, 130, 160, 161, 167` from `Foundation-0/formal-claims-audit` Issue #3):** All **`8 / 8`** Comparator configs (`MatrixMultiplication`, `MatrixFields`, `ExactFourier`, `UniformFourier`, `QuantitativeVanDerWaerden`, `SidorenkoCounterexample`, `PinnedDistances`, `PlanarUnitDistances`) set **`enable_nanoda: false`**, failing our strict dual-kernel Comparator gate (`validate_comparator_config(..., require_nanoda=True)`). Notice the contrast with Anthropic (`anthropics/formal-math@16a5ce4`, `enable_nanoda: true`, plus 3 bugs patched in `nanoda` in `anthropics/flt@6e837e75`) and OpenAI's own later standalone repos (`NavierStokesAndEuler`, `PrimeGaps186`, `ten-proofs`).

### 2.3 Bidirectional Self-Audit of `aletheia --lean-audit` v1.1 -> v1.2
Stress-testing `aletheia` v1.1 on real frontier lab Lean 4 repos caught BOTH false negatives and false positives, all repaired in `lean4_audit_v12.py`:
1. **False negative closed (from `mistralai/LeanstralSafeVerify`, `#218`):** `set_option debug.skipKernelTC true`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`.
2. **False positive eliminated (from `openai/NavierStokesAndEuler`):** v1.1's `\bpartial\b` false-positived **`18` times** on dot-projection identifiers `SmoothShell.partial` and `hv.partial (1, 0)`. Scoping `partial` to declaration modifiers (`partial def|instance|abbrev`) yields **`0` false positives** across all `26` `.partial` occurrences in `NavierStokesAndEuler`.
3. **Severity separation (from `openai/math`):** Separated kernel-bypassing `@[extern]` / `@[implemented_by]` (hard findings) from kernel-proved `@[csimp]` compiler rewrites (review notices), added `allow_project_imports` (resolving `#220`'s project-import noise), `forbidden_import_prefixes` (enforcing Spec $\not\to$ Proof isolation), `allowed_axioms`, and `ExistsImplication` anti-vacuity notices.

---

## 3. Outgoing Tomography: `deepseek-ai` Prover & Meta-Verifier Suite

### 3.1 `deepseek-ai/DeepSeek-Prover-V1.5@2c4ba911` (`prover/lean/verifier.py`)
1. **4 Live Verifier Trust-Escape Bypasses (`verifier.py:52-53`):** `verify_lean4_file` sets `complete = (not errors) and (not sorries) and not any("declaration uses 'sorry'" or 'failed' in warnings)`. Because it performs **zero `#print axioms` verification, zero static trust-escape audit, and zero target-theorem binding**, proofs using (i) `axiom cheat : False`, (ii) `native_decide`, (iii) `set_option debug.skipKernelTC true`, or (iv) `@[implemented_by Nat.zero]` produce empty `errors`/`sorries`/`warnings` and return **`upstream_complete = True`**. Our `harden_deepseek_prover_verdict` rejects **4/4** (`hardened_complete = False`).
2. **Dead OOM/Thread Retry Loop (`verifier.py:33,47,95-102`):** AST verification confirms `system_messages` is assigned `''` once at line 33 and **never populated from `outputs.stderr`**. Consequently, `Lean4ServerProcess.run()`'s retry loop (`if len(result['system_messages']) > 0:` for `failed to create thread` / `std::bad_alloc` / `Cannot allocate memory`) is **100% dead code**.

### 3.2 `deepseek-ai/DeepSeek-Prover-V2@e598a57e` (`minif2f-solutions.zip`)
- **`438 / 438` `.lean` files have `0` static trust escapes** under `lean4_audit_v12.py`.
- Cross-checking all `438` theorem signatures against `DeepSeek-Prover-V1.5/datasets/minif2f.jsonl` yields **`9` exact statement diffs**, honestly classified without exaggeration:
  - `7` legitimate benchmark bugfixes (missing parentheses in `∏`/`∑` causing Lean 4 precedence corruption in `amc12a_2021_p9`, `induction_prod1p1onk3le3m1onn`, `mathd_algebra_342`, `mathd_numbertheory_343`, `induction_sum_odd`; free variable `x` in `aime_1994_p3`; shadowed binder `(n)` in `mathd_algebra_247`).
  - `1` Lean 4 rational notation update (`25 /. 11` $\to$ `25 / 11` in `amc12a_2021_p18`).
  - `1` added positivity hypothesis `(hn : n > 0)` in `test/mathd_numbertheory_618.lean` (necessary because $n = 0$ is a trivial counterexample to $41 \le n$ given $\gcd(p(0), p(1)) = \gcd(41, 41) = 41 > 1$).

### 3.3 `deepseek-ai/DeepSeek-Math-V2@665c8407` (`inference/main.py` & `math_templates.py`)
1. **`DMV2-01` — One-Sided Meta-Verification Blind Spot (`CS-02`):** `prepare_meta_verification` (L133) skips every rating with `score > 0.75` (`if score > 0.75: continue`), `math_templates.py` L77 explicitly tells the meta-verifier to approve zero-defect `score = 1` evaluations *"even if there are obvious errors"*, and L222 halts refinement immediately whenever `any(record[1] > 0.99999)`. Unanimous false-positive rubber-stamping terminates the loop with **zero meta-verification**.
2. **`DMV2-02` — Disconnected Dead-Gate Meta-Verification (`CS-08`):** Although `main.py` launches `320` worker processes (`--meta_verification_num_processes 320`) and stores `'quality': rating2quality.get(rating, [])` at L349 (key lines `315, 349`), AST inspection proves **`'quality'` is NEVER read anywhere (`0` read sites)** in `meanscore` (L199), ranking (L227), or refinement prompt selection (L254–262).
3. **`DMV2-03` — Live Startup Crash, Bare `assert`s, Unseeded Shuffles:** `args.proof_gen_url`, `args.proof_rate_url`, and `args.infer_script` are referenced (L61–62, L450) without ever being added to `ArgumentParser` — reproduced live as `AttributeError: 'Namespace' object has no attribute 'proof_gen_url'`! Plus `6` bare `assert`s (L75, 184, 185, 217, 255, 363) and `3` unseeded `np.random.shuffle` calls (L226, 238, 256).
4. **Incoming Reverse Extraction:** Repaired in `exact_math_grader_v12.py::symmetric_meta_verified_score`, retaining `DeepSeek-Math-V2`'s 3-tier Prover $\to$ Verifier $\to$ Meta-Verifier + Law-4 no-unproved-citation prompt invariant (`math_templates.py:11,57,155`) while enforcing symmetric meta-verification on `score > 3/4` and exact `Fraction` quality-weighted filtering!

---

## 4. Cross-Lab Math-Grader Contagion Map (`4` Major Labs Linked via `SF-04`)

Reproduced live in isolated subprocesses against unmodified upstream files (linking directly with `zai-org/glm-simple-evals` `#226` and `QwenLM/Qwen2.5-Math` `#223`):

| Defect / Exploit | Upstream Repo & Line | Live Upstream Behavior | `exact_math_grader_v12` |
|---|---|---|---|
| **Live `-O` R4 flip (`+1/2`, `01/2`)** | `openai/prm800k` `math_normalize.py:62` **AND** `DeepSeek-Math` `answer_extraction.py:46` | `-B`: `'+1/2'` / `'01/2'` vs. **`-O -B`: `'\\frac{1}{2}'`** | Identical `Fraction(1, 2)` in all 4 R4 modes |
| **Live `-O` R4 truncation (`5 cm + 3 cm`)** | `openai/prm800k` `math_normalize.py:73` | `-B`: unchanged vs. **`-O -B`: `'5'`** (drops `+ 3 cm`!) | Rejected (`False`) in all 4 R4 modes |
| **Live `-W error` import crash** | `openai/prm800k` `math_normalize.py:14,129` & `grader.py:16,96,111,144,145` | `SyntaxWarning` $\to$ exit `1` under Python 3.12+/3.14 `-W error` | `0` warnings under `-I -O -B -W error` |
| **Comma truncation off-by-1** | `openai/prm800k` `grader.py:78-81,172-173` | `grade_answer('1,999.99999999', '1999') == True` (`_normalize -> '1999'`) | `False` (exact `Fraction`) |
| **Float rounding collapse** | `openai/prm800k` `grader.py:58-62,151-152` | `grade_answer('3.00000005', '3') == True` | `False` |
| **IEEE-754 big-int collision** | `openai/prm800k` `grader.py:72,80` | `grade_answer('100000000000000001', '100000000000000000') == True` | `False` |
| **100x `%` error** | `openai/prm800k` `grader.py:118` | `grade_answer('50%', '50') == True` | `50% == 1/2` (`True`), `50% == 50` (`False`) |
| **Substring unit corruption** | `openai/prm800k` `grader.py:144` | `_normalize('lcm(4,6)') == 'l(4,6)'` | `lcm(4,6) != l(4,6)` |
| **Unescaped `.` in `_is_frac`** | `openai/prm800k` `grader.py:66` | `_is_frac('1a/2b') == True` | `parse_exact_rational('1a/2b') is None` |
| **100x & 1/100x numeric pass** | `DeepSeek-Math` `eval_utils.py:200-208` | `math_equal('100', '1') == True`, `math_equal('0.01', '1') == True` | Both `False` |
| **`abs_tol=1e-3` zero collapse** | `DeepSeek-Math` `eval_utils.py:207` | `math_equal('0.0009', '0') == True` | `False` |
| **Open = closed interval** | `DeepSeek-Math` `eval_utils.py:225-230` | `math_equal('(0, 1)', '[0, 1]') == True` | `False` (`INTERVAL_BRACKET_MISMATCH`) |
| **False equation accepted** | `DeepSeek-Math` `eval_utils.py:261-263` | `math_equal('0=5', '5') == True` | `False` (`x = 5` accepted; `0 = 5` refused) |
| **Unreachable symbolic block** | `DeepSeek-Math` `eval_utils.py:141,145-178` | Unconditional `return str(prediction)` at L141 makes L145–178 dead code (incl. never-appended `brackets = []`) | Clean recursive exact parser |
| **First-match `Answer:` + unseeded RNG** | `openai/simple-evals` `math_eval.py:39,53`, `common.py:177` | `re.search` extracts draft `'999'` over final `'42'`; bare `assert`; unseeded `bootstrap_std` | `extract_last_answer_line -> '42'` |

---

## 5. Exact Mathematical Separation (`N2`, Beyond-Language `SF-01` #13): `anthropics/FlashProve` `ScaledGramIteration` vs. Reduced Bareiss Integer PSD

Stripping disciplinary labels (*"LLM integer inference bounds"* vs. *"spectral rank bounds"* vs. *"Hadamard/MUB frames"*) exposes a **coordinate-free, basis-invariant, scale-invariant, radix-free duality**:

> **Theorem (Exact Depth-$k$ Schatten-Nuclear Obstruction for `ScaledGramIteration`):**
> Let $M \in \mathbb{Z}^{m \times n}$ ($m \ge 2$) and let `levels` be **any** finite list of length $k \ge 0$ of `ScaledLevel` tuples $(A_j, c_j, t_j, b_j)$ with arbitrary (possibly non-symmetric) integer matrices $A_j \in \mathbb{Z}^{m \times m}$ and $c_j, t_j, b_j \ge 0$. If `anthropics/FlashProve@9e2bdd8f` (`ScaledGramIteration.lean`) accepts `scaledGramIterationFitsOf(M, m, n, levels, s)`, then the nuclear norm $\|M M^\top\|_{S_1} = \|M\|_F^2$ satisfies:
> $$\|M\|_F^2 \;\le\; m^{1 - 2^{-(k+1)}} \, s^2 \qquad \Longleftrightarrow \qquad \left(\|M\|_F^2\right)^{2^{k+1}} \;\le\; m^{2^{k+1}-1} \cdot \left(s^2\right)^{2^{k+1}}.$$

**Proof (by induction on $k \ge 0$):** Let $\|X\|_{S_1} = \sum_{i=1}^m \sigma_i(X)$ denote the nuclear norm.
- *Base ($k=0$):* `scaledChainFits(X, [], L)` requires $\|X\|_F \le L$. By Cauchy–Schwarz, $\|X\|_{S_1} \le m^{1/2}\|X\|_F \le m^{1-2^{-1}} L$.
- *Step ($k \to k+1$):* Write $X = c A + E$ with $\|E\|_F \le t$, $c b + t \le L$, and `scaledChainFits(A^\top A, rest, b^2)` at depth $k$. By the inductive hypothesis on $A^\top A$, $\|A\|_F^2 = \|A^\top A\|_{S_1} \le m^{1 - 2^{-(k+1)}} b^2$. Applying Cauchy–Schwarz to $A$ and $E$ gives $\|A\|_{S_1} \le m^{1/2}\|A\|_F \le m^{1 - 2^{-(k+2)}} b$ and $\|E\|_{S_1} \le m^{1/2} t \le m^{1 - 2^{-(k+2)}} t$. By triangle inequality, $\|X\|_{S_1} \le c\|A\|_{S_1} + \|E\|_{S_1} \le m^{1 - 2^{-(k+2)}}(cb + t) \le m^{1 - 2^{-(k+2)}} L$. Setting $X = M M^\top$ and $L = s^2$ completes the proof. $\blacksquare$

**Isotropy–Spike Duality & Quantitative Witnesses (`flashprove_bareiss_obstruction.py`, pure BigInt):**
- **Isotropic flat frames** ($H_4$ with $s_{\text{exact}} = 2$, $H_{16}$ with $s_{\text{exact}} = 4$, $M_{\text{rot}}$ with $s_{\text{exact}} = 5$, and `FlashProve`'s own stream width $m = 5120$ with $M = 10 I_{5120}$): Wave-1 $R_{\mathrm{opt}} = (\operatorname{tr} G)^2 / \|G\|_F^2 = m$ attains **exact sharpness**, while the exact obstruction ratio $\mathcal{O}_k = (\|M\|_F^2)^{2^{k+1}} / (m^{2^{k+1}-1} s^{2^{k+2}}) = m > 1$ **permanently blocks `FlashProve` at EVERY finite depth $k \ge 0$** (e.g., on $10 I_{5120}$, `FlashProve` requires $s \ge 85$ at $k=0$, $s \ge 30$ at $k=1$, $s \ge 11$ at $k=5$, and can *never* certify $s = 10$). Meanwhile, our `AUDIT-027` **Reduced Bareiss Integer PSD Certifier** certifies $s^2 I - M M^\top \succeq 0$ at $s = s_{\text{exact}}$ with **exact `0` slack in 1 pass** (and rejects $s_{\text{exact}} - 1$).
- **Non-scalar dense coupled integer matrix** $M_{\text{dense}}$ (eigenvalues $\{6, 4, 4, 2\}$, $s_{\text{exact}} = 6$): `FlashProve` unscaled $k=0$ rejects $s = 6$; Reduced Bareiss certifies $s = 6$ (`nullity = 1`) and rejects $s = 5$.
- **Rank-1 spike** ($J_4$, $s_{\text{exact}} = 4$): `Wave-1 R_opt = 1`, `FlashProve` $\mathcal{O}_0 = 1/4 < 1$ certifies $s = 4$ at $k=0$, and Reduced Bareiss also certifies $s = 4$ (`0` slack) and rejects $s = 3$.
- **Coordinate-Free Invariance Gate (`#221`):** All `6/6` exact integer invariance tests pass under signed-permutation conjugation $P M P^\top$, exact scaled-Hadamard orthogonal basis rotation $(H_4 M H_4^\top, 4 s)$, and positive integer scaling $(\alpha M, \alpha s)$ ($\alpha \in \{1, 3, 7\}$).

---

## 6. Verification & Reproduction Commands

All deliverables live under `symbiosis/round3/deepseek-openai-formal/` (`0` external deps, `0` bare `assert`s, `0` CRLF, `0` `/home/` leaks, `0` `__pycache__`):

1. **4-Mode Isolated `-I` R4 Bit-Identical Check:**
   ```sh
   for f in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
     python3 $f tomography_probe.py | sha256sum
   done
   ```
2. **Adversarial Unit & Boundary Suite (`10` tests):**
   ```sh
   python3 -I -O -B -W error test_r5_adversarial.py
   ```
3. **`aletheia mutate` R5 Mutation Audit (`80/80 = 100.0%` KILLED, `0` survivors):**
   - `lean4_audit_v12.py`: `24/24` (`100.0%`) KILLED
   - `exact_math_grader_v12.py`: `35/35` (`100.0%`) KILLED
   - `flashprove_bareiss_obstruction.py`: `21/21` (`100.0%`) KILLED
4. **`aletheia audit-check` Gate:**
   ```sh
   python3 -B -W error -m aletheia audit-check . --scripts tomography_probe.py test_r5_adversarial.py flashprove_bareiss_obstruction.py --json
   ```
5. **Live `Foundation-0/formal-claims-audit/scripts/check_verdicts.py` R5 Verification:**
   `aletheia mutate` v1.1 (accumulator refusal sites) independently verified **`9/9` (`100.0%`) KILLED** on `formal-claims-audit/scripts/check_verdicts.py`.
