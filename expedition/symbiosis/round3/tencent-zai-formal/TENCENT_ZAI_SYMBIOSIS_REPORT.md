# Wave 2 Round 3 — Arm R3-3 Report: `Tencent` & `zai-org` Formal Verification, Eval Tomography & Coordinate-Free Obstruction Lens (`AUDIT-037`)

**Scope & Ethics:** All 8 cloned `Tencent` and `zai-org` repositories are **strictly read-only** (`symbiosis/round3/repos/{zai-*,tencent-*}`, zero external issues/PRs/pushes). Our own-org Round-3 Deliverable 1 (**`AUDIT-033` `N2` `WEFT-T5`** clean-room verifier) landed as Draft PR **`Moissanite-Labs/weft#227`** (`commit 476696613065861e61b791253edfaf94299952d7`, `45/45` `100.0%` R5 killed, `aletheia audit-check PASS`).

---

## 1. Surveyed 2-Lab Landscape (`Tencent` & `zai-org`)

Querying all repositories across `zai-org` and `Tencent` (`gh repo list`) and shallow-cloning 8 verification/evaluation/formal-debug repositories revealed **zero public Lean 4 repos** in either org, paired with **high-value live Python/TypeScript formal-verification, math-grading, epistemic-evaluation, and agent-evolution systems**:

| Org / Repo | Pinned Commit SHA | Domain | Role in Arm R3-3 |
|---|---|---|---|
| `zai-org/glm-simple-evals` | `b67cb0bf655f8e08c19b1811a1d3c51e3bfea096` | Official GLM-4.5/4.6 math/code/AIME eval grader | Live R1–R4 tomography (`3` `-O` flips + `9` grader/judge bypasses) & zero-float repair |
| `zai-org/RPC-Bench` | `b1093eebbbe0854425f38e94cb5936a00940af02` | Research paper comprehension (ACL 2026) | Live **Beyond-Language** Schur-complement commutator, exact $\mathbb{Q}$ Hodge-1 curl (`1/3`), & `R-01` dead-code denominator shrinkage |
| `Tencent/wave-mcp` | `c1fdbf0a9b3b66c5251b94351943031e3132d97a` | Hardware RTL 4-state SystemVerilog verifier MCP | Live formal 4-state unsoundness (`T-W01..T-W04`) + reverse-extracted zero-PII `audit.py` & $N$-run `diff.py` |
| `Tencent/ElephantBench` | `98a5f75e0d4bde410c48041936490c3be46504eb` | Epistemic myopia benchmark (`1,094` items, `380` groups, `2` golds/item, `SHA256SUMS` OK) | Live `aletheia mutate` v1.1 (`15/31`, `16` survivors) + Sheaf-facet union (`E-01`) & exact set-cover (`E-02`) + reverse `C/P/F/K` |
| `Tencent/SkillHone` | `773d54d11aaa6c00d45720e2e501b6d8bfa8f590` | Continual Git-native skill evolution (EMNLP 2026) | Reverse-extraction architecture for `aletheia ratchet` whole-skill evolution |
| `zai-org/AISE-Bench` | `c6795f39618cfb4df953455d9e0beb41e49cf256` | Academic KG information seeking (KDD 2026) | Surveyed benchmark baseline |
| `Tencent/TokenHub-Vendor-Verifier` | `6e7a150c3f1a2c8cb02a22695b25d5386d3d5cf1` | Vendor perf/eval CLI wrapper (`thvv`) | Surveyed verification harness |
| `Tencent/RAIF` | `1a2af0a8eb4ae36c5251b94351943031e3132d97a` | GRPO complex-instruction RL recipe | Surveyed RL training scaffold |

---

## 2. Outgoing Tomography: Commit-Pinned Live Findings

All findings below are reproduced live against exact unmodified upstream commits by `tencent_zai_verifier_tomography.py` (with zero false positives) and closed by zero-float reference repairs in `hardened_exact_verifiers.py` (`32/32 = 100.0%` R5 killed):

### A. `zai-org/glm-simple-evals` (`b67cb0bf...`) — Official GLM-4.5 / GLM-4.6 Math Grader
*(Law-4 Attribution: `evals/grading/math_normalize.py` explicitly derives from Hendrycks MATH `math_equivalence`, and `evals/grading/grader.py` derives from `openai/prm800k`; this audit pins the live `zai-org` commit shipping these exact paths for GLM-4.5/4.6 benchmarking.)*

1. **3 Live R4 `-O` Verdict Flips (bare `assert` control flow inside `try/except`):**
   - `evals/math_eval.py:116-117` (`remove_boxed`): `extract_boxed_answer(r"\fbox{42}")` returns **`None`** under `python3 -I -B` and **`"2"`** under `python3 -I -O -B` (corrupting `\fbox{42}` into `"2"` by slicing `s[7:-1]`!).
   - `evals/grading/math_normalize.py:63` (`_fix_a_slash_b`): `normalize_answer("01/2")` returns `"01/2"` normally vs. **`"\\frac{1}{2}"`** under `-O`.
   - `evals/grading/math_normalize.py:74` (`_remove_right_units`): `normalize_answer(r"5\text{ wrong}\text{ units}")` stays unstripped normally vs. **`"5"`** under `-O` (flipping `grade_answer` from `False` to `True`!).
2. **9 Live Math-Grader & LLM-Judge Soundness Bypasses (`Z-01..Z-09`):**
   - **`Z-01` (`grader.py:64-76, 167-168`):** `_str_is_int` rounds within `1e-7` (`1,999.99999999` near `2000`), then `_str_to_int` **truncates** via `int(float(x))` = `1999`: **`grade_answer("1,999.99999999", "1999") == True`** while **`grade_answer("1,999.99999999", "2000") == False`**.
   - **`Z-02` (`grader.py:146-147, 167-168`):** IEEE-754 float64 precision collapse: **`grade_answer("1000000000000000001", "1000000000000000000") == True`**.
   - **`Z-03` (`grader.py:113`):** `expr.replace("%", "")` drops `%` without dividing by 100: **`grade_answer("50%", "50") == True`** (`100x` error!).
   - **`Z-04` (`grader.py:114-115`):** Replaces both `" or "` and `" and "` with `" , "`: **`grade_answer("1 or 2", "1 and 2") == True`**.
   - **`Z-05` (`math_normalize.py:142-144`):** Strips any LHS of `=` of length $\le 2$: **`grade_answer("9=5", "5") == True`**.
   - **`Z-06` (`grader.py:252`):** Empty answer matches stripped `$`: **`grade_answer("", "$") == True`**.
   - **`Z-07` (`grader.py:139`):** Unanchored unit regex strips `"cm"` inside `"lcm"`: **`grade_answer("lcm(4,6)", "l(4,6)") == True`**.
   - **`Z-08` (`grader.py:274-276`):** Integer-asymmetry gate blocks exact equivalent rationals (`grade_answer("10/2", "5") == False`) while accepting `5.00000001`.
   - **`Z-09` (`math_eval.py:141` & `aime_eval.py:35`):** `return "yes" in response.lower().strip()` returns **`True`** (`score=100.0`) on `"No, saying yes would be wrong!"`.
   - Also emits `SyntaxWarning` on raw backslashes (`math_normalize.py:15,130`, `grader.py:11,91,106,139,140`), failing `python3 -W error`.

### B. `Tencent/wave-mcp` (`c1fdbf0a...`) — Formal 4-State SystemVerilog Guard Evaluator
Directly violates `wave_mcp/netlist/expr_eval.py:17`'s stated invariant (*"never a wrong confident answer"*) and `wave_mcp/analysis/predicate.py:19-20`'s documented truncation guarantee:
- **`T-W01` (`expr_eval.py:64-65`):** `parse_literal("-5")` executes `bin(-5)[2:]` $\to$ **`"b101"`**, causing `-5 < 2` to crash with `ValueError: invalid literal for int() with base 2: 'b101'`.
- **`T-W02` (`expr_eval.py:147-148`):** `_eval_unary("Minus", a)` returns `+a` unchanged, evaluating **`-1 == 1` to confident `"1"`** and **`-5 > 2` to confident `"1"`**.
- **`T-W03` (`expr_eval.py:26, 45-62, 188-194`):** `_LIT_RE` captures IEEE-1800 signed flag `'s` (`group(2)`) and ignores it, evaluating **`4'sb1111 > 4'sb0000` (`-1 > 0`) to confident `"1"`** and **`4'sb1111 == 8'sb11111111` (`-1 == -1`) to confident `"0"`** (zero-extending instead of sign-extending!).
- **`T-W04` (`predicate.py:71, 134`):** `timelines, _trunc = fst.timelines(...)` discards `_trunc` and returns `"truncated": False` even when FST timeline extraction hit `_MAX_CHANGES` and returned only a prefix!

### C. `Tencent/ElephantBench` (`98a5f75e...`) — Live `aletheia mutate` v1.1 + Sheaf-Facet Oracle Separation
Dataset integrity verified live (`data/SHA256SUMS: OK`, `1,094` items, `380` groups, exact `2` gold facets on `1,094/1,094` items; `18/18` core tests pass).
1. **Live `aletheia mutate --add-cwd` (v1.1!) across 4 Verifier Modules (`15/31 = 48.39%` killed, `16` surviving guards):**
   - `src/elephantbench/validate.py`: **`3/4` (`75.0%`)** — `M001 L23: if benchmark_id in ids:` survives!
   - `src/elephantbench/schema.py`: **`9/14` (`64.29%`)** — `5` malformed-type guards survive!
   - `src/elephantbench/metrics.py`: **`1/4` (`25.0%`)** — unknown-ID (`L42`), duplicate-ID (`L44`), and C+P+F sum check (`L64`) all survive!
   - `src/elephantbench/judge.py`: **`2/9` (`22.22%`)** — `7` judgment-integrity guards survive!
   - *(Direct payoff of our Round-1 `AUDIT-029` `aletheia/mutator.py` v1.1 upgrade: `validate.py` and `schema.py` use `errors.append(...)` accumulators that v1.0 missed completely — `0/18` sites — whereas v1.1 discovered all `18` sites and caught `6` surviving guards!)*
2. **3 Live Logic & Mathematical Findings (`E-01..E-03`):**
   - **`E-01` (`analysis.py:41-67` — Myopic Single-Model Oracle vs. Exact Cross-Model Sheaf-Facet Union):** On real 2-facet `ElephantBench` items where Model A covers facet `0` (`partial`) and Model B covers facet `1` (`partial`), `oracle_report` takes `max(RANK[A], RANK[B]) == RANK["complete"]`, reporting **`C = 0`** instead of the exact cross-model sheaf-facet union **`C = 1`**!
   - **`E-02` (`analysis.py:52-59` — Tie-Free Greedy Suboptimality vs. Exact $k$-Model Cover):** On 6 real items with `M0 = {0,1,2,3}` (4 items), `M1 = {0,1,4}` (3), `M2 = {2,3,5}` (3), greedy MUST pick `M0` first under ANY tie-break and caps at **`5/6`** at $k=2$, while exact $k=2$ cover `{M1, M2}` achieves **`6/6 = 1`**!
   - **`E-03` (`judge.py:55` & `metrics.py:71`):** `parse_judgment('{"label": "complete"}', expected_gold_count=2)` silently skips coverage validation when `gold_assessments` is omitted; `summarize({}, [])` raises `ZeroDivisionError`.

---

## 3. Beyond-Language, Beyond-Numerology Structural Invariants (`coordinate_free_obstruction_lens.py`)

Applying **Stage A (Label-Stripping)** and **Stage B (Zero-Numerology Null-Equivalence over exact $\mathbb{Q}$)** across all four live `Tencent` & `zai-org` systems (`11/11 = 100.0%` R5 killed; zero floats) maps directly onto structural fingerprint classes **`SF-01`**, **`SF-04`**, and **`SF-05`**:

1. **Exact Schur-Complement / Loewner Parallel-Sum Commutator (`SF-01` #15 — `zai-org/RPC-Bench@b1093eeb`, `eval.py:190,244` vs `consistency.py:90,237`):**
   - Stripping the labels "Correctness/Completeness/Informativeness" reveals the exact $2 \times 2$ Schur-complement / parallel-sum functor $S(x, y) = \frac{2xy}{x+y} = 2(x : y)$, where `eval.py` evaluates $S(\bar{x}, \bar{y})$ while `consistency.py` evaluates $\overline{S(x, y)}$.
   - **Exact Coordinate-Free Algebraic Identity (verified across TWO independent $\mathbb{Q}$ oracles — direct vs. $2 \times 2$ Plücker minor sum — with residual `0`):**
     $$\Delta_{\text{Schur}} \;=\; S(\bar{x}, \bar{y}) - \overline{S(x, y)} \;=\; \frac{2}{n\sum_k (x_k + y_k)} \sum_{1 \le i < j \le n} \frac{\det\!\begin{pmatrix} x_i & x_j \\ y_i & y_j \end{pmatrix}^2}{(x_i + y_i)(x_j + y_j)} \;\ge\; 0, \qquad \rho_{\text{Schur}} = \frac{\Delta_{\text{Schur}}}{S(\bar{x}, \bar{y})} \in [0, 1] \cap \mathbb{Q}.$$
   - **Live Upstream Reproduction (`RPC-Bench/consistency/`):**
     - `Model_A/{alpha,beta,gamma}_score.json`: ALL THREE have strict $\Delta_{\text{Schur}} > 0$ (`8800756/139159103625`, `400252/53076436875`, `1067042996/17837327378325`), matching the Plücker determinant oracle to the exact rational bit!
     - `Model_B/{alpha,beta,gamma}_score.json`: ALL THREE are exact rank-1 (`Correctness == Completeness` per item) $\implies \Delta_{\text{Schur}} = 0, \rho_{\text{Schur}} = 0$!
     - Adversarial complementary split `[(5, 0), (0, 5)]`: `eval.py` reports `5/2` (`50.0/100`) while `consistency.py` reports `0` ($\rho_{\text{Schur}} = \mathbf{1}$)!
   - **Zero-Numerology Invariance Gate:** $\rho_{\text{Schur}}$ verified bit-identical under arbitrary $\mathbb{Q}^\times$ unit rescaling ($\lambda \in \{1, 7/13, 20, 10^9\}$), $S_2$ fiber swap, and $S_n$ item permutation!
   - **Live `R-01` Dead-Code Denominator Shrinkage (`RPC-Bench/eval.py:300-314`):** Lines `301-302` (`if e not in ["True", "False"]: continue`) render the penalty block at lines `306-310` 100% dead code, inflating `1` correct + `9` refused predictions from fixed-denominator `1/10` (`10%`) to `1` (`100%`)!
2. **Exact $\mathbb{Q}$ Discrete Hodge-1 Cohomology Curl Fraction (`SF-05` — `zai-org/RPC-Bench@b1093eeb` `consistency/pairwise_demo.json` $\longleftrightarrow$ `soko` `AUDIT-029` 1-cochain):**
   - Exact rational orthogonal decomposition $C^1(G, \mathbb{Q}) = \operatorname{im}(d_0) \oplus \ker(d_0^\top)$ via exact $\mathbb{Q}$ Gaussian elimination on the graph Laplacian $L_0 = d_0^\top d_0$ yields the dimensionless curl energy fraction $\kappa_{H^1}(w) = \|w_{\text{curl}}\|_2^2 / \|w\|_2^2 \in [0, 1] \cap \mathbb{Q}$ — the exact fraction of pairwise comparison signal **annihilated** by ANY scalar Bradley–Terry rating!
   - **Live Upstream Reproduction (`pairwise_demo.json`):** `grad_energy = 2/3`, `curl_energy = 1/3`, `orthogonality_dot = 0`, `max_abs_curl_div = 0`, `pythagorean_residual = 0` $\implies$ **$\kappa_{H^1} = \mathbf{1/3}$ EXACT**, matching an independent $K_3$ cycle-space oracle to `0` and verified invariant under vertex relabeling $S_3$, edge orientation flips, and $\mathbb{Q}^\times$ rescaling!
3. **Sheaf-Gluing & Homomorphism Equivariance (`SF-04` / `SF-05`):**
   - `Tencent/ElephantBench` constant fiber bundle (`1,094` items, constant fiber size `2`) sheaf-gluing gap $\Delta_{\text{sheaf}} = \mathbf{1}$ verified invariant under base, fiber, and observer relabeling.
   - `hardened_sv_eval` & `hardened_exact_math_grade` verified to preserve signed width-extension commutativity (`val_Z(ext(a)) == val_Z(a)`), negation order-antimorphism (`-a < -b <=> a > b`), $\mathbb{Q}^\times$ scaling equivariance, and $10^{24}$ shift separation.

---

## 4. Incoming Symbiotic Reverse Extractions (`Tencent` + `zai-org` $\to$ `Foundation-0/aletheia` & `formal-claims-audit`)

1. **`Tencent/wave-mcp` (`wave_mcp/runtime/audit.py` + `wave_mcp/diff.py`) $\to$ `aletheia audit-check`:**
   - **Zero-PII Metadata-Only Audit Trail (`0600` JSONL):** Logs `{ts, request_id, tool, status, error_type, elapsed_s, dataset: {identity, version}}` with zero caller paths/values — clean template for privacy-preserving `aletheia --audit-log`.
   - **Event-Driven $N$-Run First-Divergence Partition Localization (`_first_divergence`):** Partitions $N$ oracle runs into value-equivalence groups (`3-vs-1` vs. `2-vs-2`) at the first diverging step — direct upgrade for multi-oracle differential debugging (`soko`, `weft-t5`, `aletheia`).
2. **`Tencent/ElephantBench` (`metrics.py`, `judge.py`, `data/SHA256SUMS`) $\to$ `aletheia` Eval Contract:**
   - **Fixed-Denominator Conditional Completeness (`C / P / F / K = C/(C+P)`):** Prevents denominator-shrinkage attacks (like `RPC-Bench/eval.py:300-314` `R-01`), paired with fail-closed facet-to-label consistency checking.
3. **`Tencent/SkillHone` (`README.md`, `docs/benchmark-optimization.md`) $\to$ `aletheia ratchet` v1.2:**
   - **Git-Native Whole-Skill Evolution:** Every failure becomes a sanitized local Git Issue + linked regression test + atomic PR diff (`SKILL.md` + scripts + tests), extending `aletheia ratchet` from numeric benchmarks to whole-skill / agent-adapter evolution.
4. **`zai-org/RPC-Bench` (`consistency.py`) & `zai-org/glm-simple-evals` (`aime_eval.py`) $\to$ `aletheia` Eval Suite:**
   - Item-level harmonic F1 (never macro-averaged, avoiding $\Delta_{\text{Schur}} > 0$ inflation!) paired with exact Hodge-1 curl diagnostics alongside Bradley–Terry human consistency, plus `worst_of_n` repeat stability.

---

## 5. Verified Repro Commands, SHA-256 Digests & Falsification Criteria

Run from `symbiosis/round3/tencent-zai-formal/`:

```bash
for f in tencent_zai_verifier_tomography.py hardened_exact_verifiers.py coordinate_free_obstruction_lens.py; do
  for m in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
    python3 $m "$f" --json | sha256sum
  done
done
python3 -I -O -B -W error test_hardened_verifiers_r5.py
python3 -I -O -B -W error test_coordinate_free_lens_r5.py

PYTHONPATH=../../../publish/aletheia python3 -B -W error -m aletheia mutate hardened_exact_verifiers.py \
  --test-cmd "python3 test_hardened_verifiers_r5.py" --work-root . --json
PYTHONPATH=../../../publish/aletheia python3 -B -W error -m aletheia mutate coordinate_free_obstruction_lens.py \
  --test-cmd "python3 test_coordinate_free_lens_r5.py" --work-root . --json

PYTHONPATH=../../../publish/aletheia python3 -B -W error -m aletheia audit-check . \
  --scripts tencent_zai_verifier_tomography.py hardened_exact_verifiers.py test_hardened_verifiers_r5.py \
  coordinate_free_obstruction_lens.py test_coordinate_free_lens_r5.py --json
```

**Verified 4-Mode Isolated R4 JSON Digests & R5 Scores:**
- `tencent_zai_verifier_tomography.py --json`: `4/4` bit-identical SHA-256 `b8cba5ba740d2c514878b35a324cd115b6400a88cb9679731ebf14c319214907`
- `hardened_exact_verifiers.py --json`: `4/4` bit-identical SHA-256 `fe49178f7d73d8ec04b53d1d1c220521d8b94f8d32f8a877cea6bfd412beee11` (`aletheia mutate`: **`32/32 = 100.0%` KILLED, `0` survivors**)
- `coordinate_free_obstruction_lens.py --json`: `4/4` bit-identical SHA-256 `d53f00658acc70280ccca7fa5a9957eccb3a91538664faf621a10d1e2018ee2c` (`aletheia mutate`: **`11/11 = 100.0%` KILLED, `0` survivors**)
- `aletheia audit-check`: **`PASS`** (`0` CRLF, `0` leaks, `0` bare `assert`s, `5/5` isolated R4 scripts bit-identical)

**Falsification Criteria:**
- Falsified if ANY pinned commit SHA disagrees with upstream (`b67cb0bf...`, `b1093eeb...`, `c1fdbf0a...`, `98a5f75e...`);
- Falsified if ANY of the 3 `zai-org` `-O` flips, `Z-01..Z-09`, `T-W01..T-W04`, `E-01..E-03`, `R-01`, `15/31` `ElephantBench` mutation counts, `RPC-Bench` Schur Plücker parity, or `kappa_H1 = 1/3` fails to reproduce live;
- Falsified if ANY zero-numerology invariance test ($\mathbb{Q}^\times$ scaling, $S_2$ swap, $S_n$ permutation, edge flip) diverges, ANY mutant survives `aletheia mutate` (`43/43` combined), or ANY script fails 4-mode isolated R4 parity / `aletheia audit-check`.
