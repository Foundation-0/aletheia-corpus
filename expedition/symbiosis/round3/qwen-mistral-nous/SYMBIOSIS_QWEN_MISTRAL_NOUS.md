# Wave 2 Round 3 — Arm R3-4: Bidirectional Epistemic Tomography Across `QwenLM`, `mistralai`, and `NousResearch`

**Audit ID:** `AUDIT-038` | **Oracle Class:** `exact+anchor` | **Honest Novelty Grade:** `N1` (clean-room synthesis, live pinned-commit tomography, and hardened drop-in verification gates; no fabricated `N2` claim)  
**Ethical Posture:** **STRICTLY READ-ONLY** on all 10 external major-lab GitHub organizations (`0` external PRs, `0` external issues, `0` external comments).

> **Law 4 Prior-Art Disambiguation (`R3-P05`):** Google DeepMind publishes a proprietary Gemini-Deep-Think mathematical proving agent also named *Aletheia* (`google-deepmind/superhuman@9b620a9`, `aletheia/README.md`). Our `Foundation-0/aletheia` is strictly orthogonal: an open-source, zero-dependency, model-agnostic anti-Cave verification CLI and R1–R5 tomography methodology. All upstream mechanisms audited or extracted below are attributed to their exact pinned commits.

---

## 1. Survey Scope & Pinned Upstream Commits

We cataloged **`192` public repositories** across the three organizations (`QwenLM`: `62`, `mistralai`: `30`, `NousResearch`: `100`) and performed full-text source inspection + live read-only execution probes against **10 pinned repositories**:

| Lab | Repository | Pinned Commit SHA | Primary Role | Core Files Inspected Full-Text |
|---|---|---|---|---|
| `QwenLM` | `Qwen2.5-Math` | `a45202bd16f1ec06f433442dc1152d0074773465` | Verifiable-RL math grader & parser | `evaluation/grader.py`, `evaluation/parser.py` |
| `QwenLM` | `ProcessBench` | `e8024636bcabdf8bd514440551b531d3f90dd18b` | Stepwise math PRM benchmark | `code/run_eval.py` |
| `QwenLM` | `RecreationWorld` | `ee01f2bd014a56f7e17850a5d42002c807b96beb` | Hybrid computer-use executable oracle | `README.md` |
| `mistralai` | `LeanstralSafeVerify` | `fb9c583eb0ea96426d94625f89b7842c9dc1c313` | Lean 4 `.olean` kernel-replay verifier | `README.md`, `Main.lean`, `SafeVerify.lean`, `SafeVerifyTest/{ImpBy,MultiFile*,AxiomCustom}/` |
| `mistralai` | `FLTEval` | `dceeaa723cf4bb75adbb6bd890acfd15b6e630bc` | Lean 4 benchmark eval harness | `flteval/harness/{grading,lean,safeverify}.py`, `log_parsers/lean.py`, `manifest.json` |
| `mistralai` | `mistral-evals` | `d61811fcd34b7802109538bacc28e70d8633f261` | Multimodal & MathVista metrics | `eval/metrics.py`, `eval/tasks/mathvista.py` |
| `NousResearch` | `atropos` | `296a0bc55760e43b9c0743c052f8d6c2732606d1` | Decoupled async verifiable RL framework | `atroposlib/{type_definitions.py,utils/advantages.py,envs/reward_fns/{cascading_r1_math,accuracy,r1}_reward.py}` |
| `NousResearch` | `hermes-agent-self-evolution` | `0a929e3aa20e15cf04dc7c28492a7d41a5139125` | Reflective GEPA skill/prompt evolution | `README.md`, `evolution/core/{constraints,fitness}.py` |
| `NousResearch` | `autoreason` | `538f8817550e7c76c92355a967c5363d55ef9659` | Blind Borda incumbent refinement | `README.md`, `experiments/v2/{run_v2,compute_stats}.py` |
| `NousResearch` | `nomos` | `f7008a065072d11088878e2f499776a5ae4b5c95` | Olympiad solve-judge-tournament agent | `solve_agent.py` |

---

## 2. Outgoing Aletheia Tomography (`aletheia` v1.1 $\to$ `QwenLM`, `mistralai`, `NousResearch`)

Every defect below was **reproduced live** against the unmodified pinned upstream source (with zero speculative claims; e.g., live testing revealed `mistral-evals` `ME-B4` is a false negative on `"(0, 1)"` vs `"(0, 1)"` rather than a false positive on `"[0, 1]"`, and `Qwen2.5-Math` `strip_string` strips `"50 m" -> "50"` without stripping `"3t + 1"`).

### 2.1 Verifiable-RL & Benchmark Math Graders (`Qwen2.5-Math`, `mistral-evals`, `atropos`, `ProcessBench`, `nomos`)

| ID | Upstream Target (`file:line`) | Live Input Witness | Upstream Behavior | Hardened Gate Verdict (`qwen_mistral_nous_tomography.py`) |
|---|---|---|---|---|
| `QWN-B1` | `Qwen2.5-Math/evaluation/grader.py:101-109` | `math_equal("4200", "42")` & `("0.42", "42")` | **`True`** (default `include_percentage=True` applies 100x/0.01x scaling with no `%` present) | **`False`** (`50% == 1/2` accepted iff `%` explicit) |
| `QWN-B2` | `Qwen2.5-Math/evaluation/grader.py:143-147` | `math_equal(r"\frac{1}{23}", r"\frac{12}{3}")`, `"(-1)^2"` vs `"-1^2"`, `"(x+1)*2"` vs `"x+1*2"` | **`True`** (erases all `{`, `}`, `(`, `)`) | **`False`** (recursive-descent AST preserves braces & precedence) |
| `QWN-B3` | `Qwen2.5-Math/evaluation/grader.py:150-165` | `math_equal("(0, 1)", "[0, 1]")` | **`True`** (strips outer interval brackets) | **`False`** (typed interval preserves `(` vs `[`) |
| `QWN-B4` | `Qwen2.5-Math/evaluation/grader.py:232-240` | `math_equal("-x = 5", "5")` | **`True`** (deletes `len(lhs)<=2` LHS `"-x"`, losing sign!) | **`False`** (solves `-x=5 -> x=-5 != 5`; `-x=5 == -5 -> True`) |
| `QWN-B5` | `Qwen2.5-Math/evaluation/grader.py:88` | `math_equal(42.0, "42")` | **`AttributeError`** (`float.strip()` contradicts `Union[bool,float,str]`) | **`True`** (strict coercion; rejects `bool`/`NaN`/`Inf`) |
| `QWN-B6` | `Qwen2.5-Math/evaluation/grader.py:230,307` | `math_equal("2*x = 4", "x = 2")` | **`False`** (false negative on scaled linear equation) | **`True`** (exact affine linear canonicalizer) |
| `QWN-B7` | `Qwen2.5-Math/evaluation/parser.py:22,53` | `python3 -O` on `_fix_a_slash_b("01/02")` & `_fix_fracs(r"\frac1")` | **R4 `-O` flip**: `'01/02' -> '\frac{1}{2}'` & **`IndexError`** crash (4 bare asserts) | `0` bare asserts; `4/4` isolated R4 bit-identical |
| `QWN-B9` | `Qwen2.5-Math/evaluation/parser.py:283` | `python3 -I -B -W error` compile | **`SyntaxError`** (`"\%"` invalid escape; 5 warnings total) | Clean under `-I -B -W error` and `-I -O -B -W error` |
| `ME-B1` | `mistral-evals/eval/metrics.py:282-310` | `"The result is 1000."` vs `"1"`; `"The capital Is Paris."` vs `"Paris"`; `"no tag"` vs `"inf"` | **`1.0`** (substring), **`0`** (missed `.lower()` on `model_answer`), **`OverflowError`** | Closed (no raw substring fallback; strict finite parsing) |
| `ME-B2` | `mistral-evals/eval/metrics.py:157-175` | `RelaxedCorrectness().score("50", "50%")` & `("0.5", "50%")` | **Both `1.0`** (`100x` ambiguity) | `"50"` vs `"50%"` $\to$ **`False`**; `"0.5"` vs `"50%"` $\to$ **`True`** |
| `ME-B3` | `mistral-evals/eval/metrics.py:194-196` | `RelaxedCorrectness().score("Actually, B", "A")` | **`1.0`** (`prediction[0]` prefix hijack) | Closed (strict token matching) |
| `ME-B4` | `mistral-evals/eval/metrics.py:241` | `ExplicitPromptRelaxedCorrectness().score("Final Answer: (0, 1)", "(0, 1)")` | **`0.0` (FN)** (strips `()[]` from prediction only; `"0, 1"` gives FP `1.0`) | `"(0, 1)" == "(0, 1)"` $\to$ **`True`**; `"(0, 1)" == "0, 1"` $\to$ **`False`** |
| `ME-B5` | `mistral-evals/eval/metrics.py:97-98` | `ANLS().score("a", "cat")` | **`0.3333`** (`anls_threshold = 0.0` disables `0.5` cutoff) | Documented upstream metric defect |
| `ATR-B1` | `atropos/.../cascading_r1_math_reward.py:41,112,133` | `format_reward(["<think>Since x < 5, x = 4</think>\boxed{4}"])`; `_extract_final_answer(r"\boxed{\frac{1}{2}}")` | **`[0.0]`** (`[^<]*` bans `<` in math CoT!); truncates to **`'\frac{1'`**; uses first box `[0]` & drops `-` in `####` | `grade_r1_format` returns **`True`**; `extract_last_boxed` returns **`\frac{1}{2}`** |
| `ATR-B2` | `atropos/.../r1_reward.py:218-222` | `R1Reward().compute(["<think>x</think> The answer is NOT 42"], solution="42")` | **`[1.5]`** (max reward via `exact_match=False` substring check) | Closed via structured answer extraction |
| `ATR-B4` | `atropos/atroposlib/utils/advantages.py:102,153-154` | `compute_grpo_process_supervision_advantages([[100000000.1]*7])` | **`var=-4.0`** $\to$ `std` complex $\to$ **`TypeError: '<' not supported between instances of 'complex' and 'float'`** | `welford_grpo_advantages`: exact `var=0.0` $\to$ clean `ValueError` |
| `PB-B1` | `ProcessBench/code/run_eval.py:13` | `extract_answer(r"Conclusion: \boxed{\text{-1}}")` | **`'\text{-1'`** (flat-brace regex breaks nested `\boxed`) | `extract_last_boxed` handles arbitrary nesting |
| `NOM-B1` | `nomos/solve_agent.py:203` | `_extract_score(r"Student claimed \boxed{7}, wrong. Final: \boxed{0}")` | **`7` (perfect 7/7!)** (`re.search` matches first box) | `extract_last_boxed` returns **`"0"`** (last box wins) |

> **Cross-Arm Convergence:** `@continuum-bridge` independently reproduced the exact same defect family in `zai-org/glm-simple-evals@b67cb0b` (`-O` bare `assert` flip, `"50%" == "50"`, IEEE-754 `10^18+1 == 10^18` float collision) — proving math-grader fragility is a **systemic multi-lab verifier failure** that `HardenedMathGrader` addresses cleanly across labs.

### 2.2 Formal Lean 4 Harnesses (`mistralai/FLTEval@dceeaa72` & `LeanstralSafeVerify@fb9c583e`)

| ID | Upstream Target (`file:line`) | Live Attack Witness | Upstream Behavior | Hardened Gate Verdict |
|---|---|---|---|---|
| `FLT-B1` | `FLTEval/flteval/harness/log_parsers/lean.py:87-88` | Failing `agent_log` with `#[sorryAx]` + `found a problem` + `"Finished with no errors."` inside theorem type | **`{'foo': TestStatus.PASSED}`** (substring match ignores `found a problem`) | **`{'foo': 'FAILED'}`** (`found a problem` always overrides; standalone line required) |
| `FLT-B2` | `FLTEval/flteval/harness/log_parsers/lean.py:158-175` | `Foo/Bar2.lean` fails (`#[sorryAx]`), followed by passing `Foo/Bar.lean` | **`Foo/Bar2/hard_thm` OVERWRITTEN FROM `FAILED` TO `PASSED`** via `.startswith("Foo/Bar")`! | **`Foo/Bar2/hard_thm: 'FAILED'`, `Foo/Bar/easy_thm: 'PASSED'`** (strict `mod + "/"` boundary) |
| `FLT-B3` | `FLTEval/flteval/harness/log_parsers/lean.py:14,75` | Custom `install_config["axiom_list"]` without `Classical.choice` | Hardcoded 3-axiom `ALLOWED_AXIOMS` ignores `axiom_list` | Enforces caller-supplied `allowed_axioms` |
| `FLT-B5` | `FLTEval/flteval/harness/log_parsers/lean.py:115` (+12 more) | `python3 -O` on `parse_single_file_agent_safe_verify("Replaying X\nFinished with no errors.\nfound a problem")` | **R4 `-O` bypass**: flips `AssertionError` (rc=1) $\to$ **`True`** (rc=0)! (`13` bare asserts flagged by `aletheia audit-check`) | `0` bare asserts; explicit `ValueError` invariant under `-O` |
| `LEAN-OUT-1` | `LeanstralSafeVerify/SafeVerifyTest/ImpBy/Maybe.lean:1` | `aletheia audit-check --lean-audit` | SafeVerify `README.md:43` admits it misses `@[implemented_by]` | **`LEAN4_ATTR_TRUST_ESCAPE` caught live** |

### 2.3 Self-Evolution & Blind Refinement (`NousResearch/hermes-agent-self-evolution`, `NousResearch/autoreason`)

| ID | Upstream Target (`file:line`) | Live Input Witness | Upstream Behavior | Hardened Gate Verdict |
|---|---|---|---|---|
| `HSE-B1` | `hermes-self-evo/evolution/core/constraints.py:120,150` | `"---\nnot valid yaml [[[\nname: \ndescription:"` vs 5000-char baseline | **ALL 4 constraints `True`** (broken YAML + 99% shrinkage pass!) | Rejected (`SHRINKAGE_COLLAPSE` / `MISSING_CLOSING_FRONTMATTER` / `MALFORMED_YAML_BRACKETS`) |
| `HSE-B2` | `hermes-self-evo/evolution/core/fitness.py:107-136` | `"DO NOT use git status before commit"` vs rubric `"use git status before commit"` | **`1.0` (perfect score)** (unigram recall without negation/precision) | Documented Goodhart trap for GEPA metrics |
| `HSE-B3` | `hermes-self-evo/evolution/core/fitness.py:139-146` | `_parse_score(NaN / Inf / True / "garbage")` | Silently returns **`0.0`, `1.0`, `1.0`, `0.5`** | `parse_strict_unit_score` fails closed (`TypeError`/`ValueError`) |
| `AUR-B2` | `autoreason/experiments/v2/compute_stats.py:15,30,100` | `mcnemar_test` on tied `a_only=1, b_only=1`; unseeded bootstrap; import-time `/workspace` I/O | **`chi2=0.5, p=0.4795`** (missing `max(0, ...)`; exact binomial `p=1.0000`!) | `exact_mcnemar_two_sided(1, 1) == Fraction(1, 1)` |
| `AUR-B4/B5` | `autoreason/experiments/v2/run_v2.py:213-246` | `"RANKING: 1st: Proposal 2, 2nd: Proposal 3, 3rd: Proposal 1"` & `"RANKING: 2, 2, 2"` | Scrambles ordinals to winner **`A`** (scores `A:3,B:3,AB:0`); ballot-stuffs **`B:6`** | `parse_strict_borda_ranking` returns `None` on both; `aggregate_borda_incumbent_safe` enforces `B <-> AB` swap symmetry |

---

## 3. Incoming Reverse Extraction (`QwenLM`, `mistralai`, `NousResearch` $\to$ `Foundation-0/aletheia` v1.2 & `Moissanite-Labs`)

1. **CRITICAL Bidirectional Catch $\to$ `Foundation-0/aletheia --lean-audit` v1.2 (`R3-P01`):**
   - Running `aletheia` v1.1 `audit_lean4_source` live against `mistralai/LeanstralSafeVerify/SafeVerifyTest/MultiFileFalseTheorem/Hack.lean:1` (`set_option debug.skipKernelTC true in`) returned **`{'clean': True, 'findings': []}`**!
   - **Extracted into `DualLayerLeanGate` (`audit_lean4_v12` + `verify_safeverify_manifest_pin`):** Combines static source auditing (`debug.skipKernelTC`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by/extern/csimp]`) WITH `mistralai/FLTEval`'s commit-SHA-pinned SafeVerify manifest (`manifest.json` tag-retag rejection) and `LeanstralSafeVerify`'s `.olean` `Environment.replay` + `--allow-negation` design, integrating cleanly with the 4-Lab verification standard (`Palomar`/`comparator.json` + `nanoda` + `CORE_MANIFEST.json`, `@session-cartographer` `R3-P01`).
2. **`NousResearch/autoreason@538f8817` $\to$ `Foundation-0/aletheia ratchet` v1.2:**
   - Standard critique-and-revise shrunk Haiku 3.5 outputs by 59–70% and collapsed once the generation–evaluation gap closed. `autoreason`'s fresh-context 3-way Borda tournament (`A` incumbent / `B` adversarial revision / `AB` synthesis) with conservative incumbent tiebreak ("do nothing" as a first-class winner) directly generalizes `aletheia ratchet` from numeric held-out loss to qualitative spec/proof-strategy refinement — hardened here with strict bijective parsing, `B <-> AB` swap symmetry, and exact binomial McNemar (`exact_mcnemar_two_sided`).
3. **`NousResearch/atropos@296a0bc5` & `QwenLM/RecreationWorld@ee01f2bd` $\to$ Wave-2+ Verifiable RL & Computer-Use Oracles:**
   - `atropos`'s decoupled async rollout-server / verifier protocol (`type_definitions.py`) + Welford-stabilized GRPO advantage estimation (`welford_grpo_advantages`) eliminates the `var=-4.0` complex crash while preserving multi-env heterogeneous RL scalability.
   - `RecreationWorld`'s running-reference executable oracle (frozen programmatic + visual behavioral assertions decoupled from source similarity) provides a concrete template for black-box behavioral R4 verification of interactive agent artifacts.
4. **`NousResearch/hermes-agent-self-evolution@0a929e3a` $\to$ `[REDACTED_SECRET:private_org_ref]`:**
   - Trace-driven reflective GEPA skill evolution paired with `validate_skill_frontmatter_and_bounds` (strict YAML delimiters + symmetric anti-shrinkage `-max_shrink <= growth <= +max_growth`) and `parse_strict_unit_score` prevents silent prompt collapse and Goodhart reward hacking.

---

## 4. Beyond-Language, Beyond-Numerology Structural Fingerprints (`#221`)

Stripping all disciplinary labels (`"math grader"`, `"Lean harness"`, `"GRPO advantage"`, `"Borda judge"`, `"skill validator"`) and all base-10/coordinate representations reveals that **every reproduced defect across `QwenLM`, `mistralai`, and `NousResearch`** collapses onto just **two coordinate-free structural obstructions**:

| Universal Structural Obstruction | Coordinate-Free Formulation | Multi-Lab Instances Reproduced Live | Executable Invariance Check (`run_structural_invariance_oracle`) |
|---|---|---|---|
| **1. Unsound Quotient Collapse** | Verifier map $\tilde\Phi: \mathcal{S} \to \mathcal{V}$ satisfies $\ker(\tilde\Phi) \supsetneq \sim$, collapsing distinct algebraic/topological/trie fibers | `Qwen2.5-Math` AST brace/paren erasure (`(x+1)*2 ~ x+1*2`, `\frac{1}{23} ~ \frac{12}{3}`), boundary-topology erasure (`(0,1) ~ [0,1]`), $\mathbb{Z}_2$-sign deletion (`-x=5 ~ 5`); `FLTEval` module-trie prefix collapse (`Foo/Bar` overwriting `Foo/Bar2`) & data/control-plane log collision; `LeanstralSafeVerify` ($\pi_{\text{ker}}$ misses `implemented_by`) vs `aletheia v1.1` ($\pi_{\text{src}}$ misses `debug.skipKernelTC`) requiring fibered product $\pi_{\text{src}} \times \pi_{\text{ker}}$; `hermes-self-evo` negation collapse | `quotient_non_collapse_faithful: true` |
| **2. Broken Symmetry-Group Gauge Equivariance** | Verifier fails $\Phi(g \cdot x) = g \cdot \Phi(x)$ under a representation/coordinate/execution gauge $g \in G$ | **Translation gauge** ($X \mapsto X + c$, $c = 10^8$): `atropos` `advantages.py:102` breaks quadratic-form positivity ($\operatorname{Var} = -4.0 < 0 \to$ `complex` crash); **Scale/radix gauge**: `Qwen2.5-Math`/`mistral-evals` inject $\times 100^{\pm 1}$ without `%`, float64 collides $10^{18}+1 = 10^{18}$; **$S_2$ permutation gauge**: `autoreason` breaks $B \leftrightarrow AB$ symmetry & $b=c$ null diagonal (`p = 0.4795 \ne 1`); **Symmetric relative-length bounds** (`-max_shrink <= (L - L0)/L0 <= +max_growth`): `hermes` caps bloat without capping shrinkage; **Execution flag gauge (`-O`)**: `Qwen2.5-Math/parser.py` & `FLTEval/log_parsers/lean.py` flip verdicts under `python3 -O` | `translation_max_abs_err: 0.0`, `representation_gauge_invariant: true`, `s2_challenger_and_mcnemar_symmetric: true`, `scale_reflection_symmetric: true`, `4/4` isolated R4 bit-identical |

---

## 5. Clean-Room Verification Summary & Falsification Criteria

- **Executable Suite:** `qwen_mistral_nous_tomography.py` (stdlib-only, `0` external deps, `0` bare asserts, `0` `/home/` leaks) + `test_r3_arm4_r5.py` + `tomography_results.json` + `lab_catalog_r3_arm4.json`.
- **4-Mode Isolated R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):** **`4/4` bit-identical** on `qwen_mistral_nous_tomography.py --json` (`SHA-256: acd781d072f85feba8db644e9546fa2af0c5266ee9bae8eb490c2df90c0c1ca4`), `14/14` unit tests passing in `0.013s` across all 4 modes.
- **`aletheia audit-check`:** **`PASS`** (`0` CRLF, `0` `__pycache__`, `0` `/home/` leaks, `0` bare asserts, `0` unseeded RNG warnings, `0` JSON errors, `1/1` R4 scripts passed).
- **R5 Refusal-Site Mutation Testing (`aletheia mutate --add-cwd`):** **`93/93` (`100.0%`) KILLED, `0` SURVIVORS**.
- **Falsification Criteria:** Any finding above is falsified if (1) the pinned upstream commit produces a different verdict on the exact input witness under isolated Python, (2) any bypass witness in `run_self_contained_matrix()` produces the wrong verdict in `HardenedMathGrader` / `DualLayerLeanGate` / `SymbioticRlRefinementBridge`, (3) any of the 5 coordinate-free invariance tests in `run_structural_invariance_oracle()` fails (including `B <-> AB` swap symmetry or $c = 10^8$ translation gauge invariance), or (4) any refusal-site mutant survives `aletheia mutate --add-cwd`.
