# Track S150 (`EXP-Q37a` / `PREREG-W19` Amendments 1 & 2): Trans-Historical Operator Socratic Seminar Harness (*Bayt al-Ḥikma S³*)

- **Preregistration Anchors:**
  - `PREREG_W19_AMENDMENT1_TRANS_HISTORICAL_SOCRATIC_SEMINAR.md`: `f84d4514a40d44fdaf8e5253e285b82ab7e1f2c1be6e5848daf9013e101c7128`
  - `PREREG_W19_AMENDMENT2_ALETHEIA_SCHOLAR_SEAT.md`: `0afbe97519b87aef1f0688debb1b381195c2df7aad770a57d5f066a120761007`
- **Core Engine & R5 Test Suite:**
  - `tools/socratic_operator_seminar.py` (`99aed2fc04c328c856d2690e28d5969e04767b9b6c851a115a2ba79ab858c723`)
  - `tests/test_socratic_operator_seminar_r5.py` (`9f70b492f1b1600e06dd7712eed72e7cd20a0b1ab3426d29b6648b57b43fcfd7`)
- **Dry-Run Certificate:** `track-s150-trans-historical-socratic-seminar/s150_dry_run_seminar_certificate.json`
  - `payload_sha256 = 9838c29716d1da5352cd2bba9ce66acbcb7a90f8301a67618148d324b2fb4d05`
  - `certificate_sha256 = a74b70cfde3639468e56d8d7fe120b628cec1861c6367827dac6ab549a468e67`
- **Execution Regime:** 100% pure Python 3 stdlib, **zero AST floats**, **zero bare `assert`s**, CPU-only deterministic (`CUDA_VISIBLE_DEVICES=""`), zero laptop energy/power claims, zero `/home/` or private-org leaks, zero model/vendor tokens in prompts or dossiers.

---

## 1. Architecture — Zero Cosplay, 100% Executable Bidirectional Compounding

1. **Mandatory 4+1 Structured Turn Schema (`ANTI_THEATER_GATE` — `S150-G3`):**
   - Every turn MUST supply typed `corpus_anchor`, `composition_or_challenge` (`mode in {compose, challenge, repair, obstruct}`, non-self-echo in Round 1), `executable_conjecture` (`def check_case(case): -> bool` + `1..64` float-free test cases), and `target_frontier` in the 8-repo public allowlist (`Foundation-0/{continuum, aletheion, cave-expedition, bayt-al-hikma}`, `Moissanite-Labs/{holosphere, silikernels, silisense}`, `aska-physical/optifab`).
   - **`SEAT-0` (`The Aletheia Scholar`, Amendment 2)** additionally MUST supply non-empty `epistemic_web_interpositions` listing live cross-corpus hits with non-empty `shared_operators` and explicit Law-5 `gate_status`.
   - **AST Triviality & Sandbox Enforcement:** Rejects prose-only turns (`THEATER_MISSING_FIELD`), empty test cases (`THEATER_EMPTY_SPEC`), trivial constant-True oracles such as `return True` (`THEATER_TRIVIAL_ORACLE`), float literals (`SANDBOX_FLOAT_FORBIDDEN`), bare `assert`s (`SANDBOX_BARE_ASSERT`), dunder attribute escapes (`SANDBOX_FORBIDDEN_ATTR`), forbidden builtins (`SANDBOX_FORBIDDEN_NAME`), and non-allowlisted imports (`SANDBOX_FORBIDDEN_IMPORT`, allowing only pure `fractions`, `itertools`, and `math.{gcd, isqrt}`).
2. **Isolated Inter-Round Executable Referee:**
   - Executes each validated `check_case(case)` inside a scrubbed `python3 -I -B` subprocess with minimal pure-math `__builtins__` and strict CPU timeout (`1..30 s`).
   - Emits deterministic SHA-256-sealed `PASS_WITNESS`, `MINIMAL_COUNTEREXAMPLE` (exact first failing index, input payload, and reason — including strict `type(res) is bool` enforcement), or `REFEREE_TIMEOUT` payloads fed verbatim into Round $r+1$.
3. **Live `EPISTEMIC_WEB_INTERPOSITIONS` Auto-Detect Bridge (`Amendment 2`):**
   - `run_live_interpose(..., backend="auto | rag_graph | web_indexer")` automatically invokes `tools/epistemic_rag_graph.py --interpose --mode stage1 --verify-operators` when `cartography/epistemic_rag.sqlite` is present (verified live at `graph_sha256 = 10c63d0f0699614da5df400764e401fcb9c7f50835ebfa11a2c66c3f69e54b91`), with clean fallback to `tools/epistemic_web_indexer.py --interpose`. Strips wall-clock telemetry (`elapsed_us`) to preserve 100% 3-mode `-I` determinism.
4. **Provenance & Bidirectional Compounding DAG Tracker (`S150-G2` & `S150-G5`):**
   - Enforces strict causal ordering (`src.round_num < dst.round_num`), computes `max_dag_depth`, tracks `counterexample_repairs` (`MINIMAL_COUNTEREXAMPLE -> PASS_WITNESS`), `cross_seat_compositions`, and explicit bidirectional pollination edges (`historical_to_modern_edges`: historical seat $\to$ `SEAT-0`, and `modern_to_historical_edges`: `SEAT-0` $\to$ historical seat).
5. **Multi-Variation & Chair Support (`--variation scholars | civilizations | operators | single`, `--chair aletheia | none`):**
   - Supports full `EXP-Q37b` matched-budget ablations (`Arm A+` 7-seat chaired, `Arm A-` 6-seat unchaired, `Arm B+` 7-seat civilizations, `Arm C+` / pure `Arm C` 6-seat label-stripped operators verified by `assert_variation_c_label_stripped()`, and `Arm D` 1-seat single-agent control).

---

## 2. Live Corpus Grounding & Dry-Run Certification (`S150-DRYRUN-PILOT0-ARM-A-PLUS`)

- **Live Auto-Ingested Verified Receipts (`13 / 13 = 100.0% VERIFIED_LIVE` across ALL 7 traditions `T1–T7` + `S146` RAG Graph, `0` pending, `0` fabricated hashes):**
  - `VERIFIED_LIVE`: `S89`, `S90`, `S92`, `S127`, `S138`, `S139`, `S140`, `S142`, `S143`, `S144`, `S145`, `S146`, `BAYT`.
- **Synthetic `ANTI_THEATER_GATE` Rejection Battery (`5 / 5` Rejected Fail-Closed):**
  1. `prose_missing_conjecture` $\to$ `THEATER_MISSING_FIELD`
  2. `empty_test_cases` $\to$ `THEATER_EMPTY_SPEC`
  3. `trivial_constant_true_oracle` (`return True`) $\to$ `THEATER_TRIVIAL_ORACLE`
  4. `float_literal_in_oracle` (`3.14`) $\to$ `SANDBOX_FLOAT_FORBIDDEN`
  5. `seat0_missing_interpositions` $\to$ `THEATER_MISSING_INTERPOSITIONS`
- **3-Round Bidirectional Dry-Run Results (`PASS`):**
  - **Round 1:** `R1-SEAT-0` (*Aletheia Scholar*, with live `rag_graph` interpositions) certifies rational Cayley/stereographic unit-sphere norm preservation (`PASS_WITNESS`, `3/3`); `R1-SEAT-4` (*Qin Jiushao*) submits an intentionally incomplete first-pair CRT conjecture broken live by the isolated referee (`MINIMAL_COUNTEREXAMPLE`: `(0, 0, 1) mod (260, 365, 584)`).
  - **Round 2:** `R2-SEAT-0` repairs `R1-SEAT-4` via Law 2b Steelman into the exact all-pairs gcd compatibility & `1,460×` Maya phase-compression theorem (`PASS_WITNESS`, `3/3`, **`historical -> modern` + `counterexample_repair`**); `R2-SEAT-5` (*Khipukamayuq / Sona*) extends `R1-SEAT-0` via torus-orbit coprimality `orbits == gcd(m, n)` (`PASS_WITNESS`, `4/4`, **`modern -> historical` + `cross_seat_composition`**).
  - **Round 3:** `R3-SEAT-6` (*Ibn al-Nafīs / Antikythera*) composes `R2-SEAT-5` with exact rational Schur complement boundary conductance `g_eff == g12 + (g13*g23)/(g13+g23)` (`PASS_WITNESS`, `3/3`, **`max_dag_depth = 3`**).
  - **Dry-Run Gate Scorecard:** `pass_witness_count = 4`, `minimal_counterexample_count = 1`, `max_dag_depth = 3`, `counterexample_repairs = 1`, `cross_seat_compositions = 3`, `historical_to_modern_edges = 1`, `modern_to_historical_edges = 1`, **`S150-G2 PASS`**, **`S150-G5 PASS`**. *(Note per Law 4: this self-test proves harness mechanics and dynamic DAG certification; empirical `S150-G1` novel discovery yield awaits Live Multi-Architecture Pilot 1.)*

---

## 3. Verification Gates & Artifact SHA-256 Manifest

- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tools/socratic_operator_seminar.py --self-test`: bit-identical SHA-256 `7f147b78ee8305cbadf997c3083779a1aba7f2b052ad37c51997dce7be887939` ×3 (`--check-cert PASS`).
  - `tests/test_socratic_operator_seminar_r5.py`: **`6/6 OK ×3 -I`** (`0.51 s`, `0` AST floats, `0` bare `assert`s).
- **`aletheia mutate --max-mutants 0 --work-root tools --add-cwd`:**
  - Default: **`71 / 71 = 100.0%`** (`survived = 0`, `truncated = False`).
  - `--guards require_ok`: **`71 / 71 = 100.0%`** (`survived = 0`, `truncated = False`).
- **Whole-File AST `BoolOp` Mutation Kill Rate:** **`27 / 27 = 100.0%`** (`0` survived).
- **Verified File SHA-256 Manifest (excluding this report, hashed post-write):**
  - `tools/socratic_operator_seminar.py`: `99aed2fc04c328c856d2690e28d5969e04767b9b6c851a115a2ba79ab858c723`
  - `tests/test_socratic_operator_seminar_r5.py`: `9f70b492f1b1600e06dd7712eed72e7cd20a0b1ab3426d29b6648b57b43fcfd7`
  - `track-s150-trans-historical-socratic-seminar/s150_dry_run_seminar_certificate.json`: `7f147b78ee8305cbadf997c3083779a1aba7f2b052ad37c51997dce7be887939`
  - `track-s150-trans-historical-socratic-seminar/dossiers/seat0_aletheia_scholar.json`: `8ffdb124c4b5dc127be0ecb555c149d54afaf3d9cbc85a91bb0b0c9c703239d7`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_a_plus_scholars_chaired.json`: `49ade692030aac47cc35ea758064e2963316e37af16a241cd949bd6ac1d624f4`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_a_minus_scholars_unchaired.json`: `4f1e6885a1a221ca594e75c29105e17d177d437014e42bb46eb0760bf5733725`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_b_plus_civilizations.json`: `91b82d4c5c5ec0e4362628ca0fbf342635e05449d6940b3b5c43f59547ba6c13`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_c_plus_operators.json`: `e17649474f2b9c01a4a6465be9bae188e639d7b86aabfba14c04fffb93b47bd7`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_c_operators_label_stripped.json`: `f03322ec2410649f32d59263174f5f82fc1e5eae81b9bb3a609ac0d4702906b1`
  - `track-s150-trans-historical-socratic-seminar/dossiers/variation_d_single.json`: `fd27a3179e6363e7784b3f86469ddf81448663aff38694d5c08a992a99cf6f14`
  - `track-s150-trans-historical-socratic-seminar/dossiers/pilot1_prompts_arm_a_plus.json`: `7d2f58e9230a864ad62ea3814519b1d4b979c5b01d4067d199bd1a0f1e4ea3ee`
