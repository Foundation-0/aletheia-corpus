# Deep T0 Excavation & Stage A->B Transfer Study: `anomalyco/blood/compiler/prove/` for Non-Lean Mathematical Structures

**Context:** Priority PI Insight Addendum (`#8702`) to Portal 818 (`#8694`, `anomalyco/blood`, MIT, `dev@9c199f5`, read-only external study).
**PI Law-2b Steelman:** *"IR abstract-interp verifier from blood could be very useful for certain mathematical structures that are not suited for lean, especially esoteric ones touched on by neural networks, tensor math, and our continuum theory."*
**Key Correction to Earlier Scope:** `compiler/prove/` is **not** a failed substitute for Lean 4; it occupies the **missing middle tier** between empirical float tests and dependent theorem proving — deterministic, zero-`assume`, zero-SMT-in-CI abstract interpretation emitting **linear-time zero-search replay certificates** over domains where Lean 4 real analysis or IEEE-754 directed-rounding formalization is prohibitively heavy.

---

## 1. Exact T0 Architecture of `compiler/prove/` (`prove-zerorc-v2`, `dev@9c199f5`)

### 1.1 Single-Pass `BirCfg` & Three-Layer Fail-Closed Gate
- **T0 Sources:** `compiler/prove/README.md:1-64`, `compiler/prove/verify_bir.blood:1-210`.
- **IR & CFG Representation (`BirCfg`, `verify_bir.blood:55-78`):** Built once per function over flat `buf<u32>` CSR successor/predecessor tables, Cooper–Harvey–Kennedy (`CHK`) immediate dominator tree (`idom`), reverse-postorder `rank`, Euler tour `(tin, tout)` for $O(1)$ dominance, SSA `(def_block, def_inst)` tables, and `FnFlags` (`has_proof_sites`, `has_infer_sites`, `has_field_alias_hazard`).
- **Three-Stage Pipeline (`verify_bir.blood:105-196`):**
  1. *Structural / SSA / Type Validation* (`build_bir_cfg_structural`) — rejects malformed types/SSA before any abstract interpretation runs.
  2. *Numeric Abstract Interpretation (`Mode.Infer` vs `Mode.Check`)* (`walk_bir_cfg_pass`).
  3. *Ownership Verification* (`verify_bir_own_cfg`).
- **Capability-Sealed `VerifiedUnit` (`verify_bir.blood:80-89`):** Opaque wrapper with private `input: compiler.UnitInput` minted exclusively by `verify_direct_unit` in `Mode.Check`. Direct emission requires this token; unverified IR cannot reach codegen.
- **Zero-`assume`, Zero-Bypass, Zero-SMT-in-CI Invariants (`README.md:45-50`):** BIR has **no `assume` op** and **no `--no-prove` flag**. Unproved guards stay `Bounds.Checked`. External SMT solvers (Z3/Bitwuzla) are strictly offline differential soundness oracles for transfer functions, never part of CI or production verification.

### 1.2 IR-Agnostic Abstract Domain & Product Lattice (`FlowFacts`)
- **T0 Sources:** `compiler/prove/kernel.blood:59-797`, `compiler/prove/kernel/facts.blood:1-260`, `compiler/prove/kernel/sssp.blood:1-200`, `compiler/prove/domain.blood:1-350`.
- `kernel.blood` knows neither CFG nor BIR — it is a pure reusable numeric domain (`FlowFacts`, `facts.blood:6-24`):
  1. **Stamped Integer Intervals (`Span`, `kernel.blood:59-63`):** `Unsigned { bits, lo, hi } | Signed { bits, lo, hi }` with exact `uspan_meet` / `uspan_join`, `CheckedStrict` vs `Saturating` interval arithmetic (`kernel.blood:101-190`), exact non-wrapping `shift_span_exact` / `scale_span_exact` / `reflect_span` (`kernel.blood:264-322`), and exact width-widening `join_span` (`kernel.blood:330-340`).
  2. **Affine Value Forms (`Aff { root, offset, scale }`, `kernel.blood:343-344`).**
  3. **Difference-Logic Zone Edges (`DiffEdge { a, b, c }` meaning $a - b \le c$ over $\mathbb{Z}$, `kernel.blood:347`):** Solved deterministically by `DiffPlan = DenseBf | DenseSpfa | Sparse` (`sssp.blood:39-199`) with $O(1)$ version-stamped `SsspRow` memoization (`sssp.blood:19-33`).
  4. **Scaled Difference Edges (`ScaledEdge { a, sa, b, sb, c }` meaning $s_a a - s_b b \le c$, `MAX_SCALED_EDGES = 64`, `kernel.blood:350-356`):** Tightened via overflow-checked `tighten_scaled` (`kernel.blood:535-652`) and bridged lazily over 2-hop chains (`facts_scaled_chain_bound`, `facts.blood:216-256`).
  5. **Non-Wrapping Subtraction Relations (`SubRel { dst, lhs, rhs }`, `MAX_SUBREL_SCAN = 64`, `kernel.blood:364-365`, `facts.blood:150-210`).**
  6. **Arena-Indexed Boolean Guard DAG (`BoolArena`, `MAX_BOOL_DEPTH = 24`, `MAX_BOOL_STEPS = 512`, `propagate.blood:180-220`).**
- **Trail Undo Backtracking (`BirMark`, `domain.blood:142-151`, `walk.blood:760-767`):** Dominator-tree traversal mutates `BirEnv` in place using compact undo logs (`span_undo`, `edge_undo`, `scaled_undo`, `rv_undo`, `sv_undo`), avoiding whole-state snapshots between sibling subtrees.

### 1.3 Fixpoint, Widening, Loop Refinement & `Infer`/`Check` Parity
- **T0 Sources:** `compiler/prove/kernel/propagate.blood:1-155`, `compiler/prove/domain/walk.blood:522-527, 769-838, 1466-1591`, `compiler/prove/domain/loops.blood:1-350`, `compiler/prove/domain/loops/refine.blood:30-200`, `compiler/prove/domain/join.blood:1-250`.
- **Bounded Relaxation (`FlowFacts.propagate_edges_with`, `propagate.blood:9-155`):** Stamp-indexed incremental edge relaxation capped at `MAX_DIFF_PASSES = 32` (`kernel.blood:76`). **Soundness invariant (`propagate.blood:6-8`):** exhausting the pass budget stops with partially tightened sound spans and **never returns `Conflict`** (treating budget exhaustion as contradiction would mark feasible subtrees dead and silently skip proof checks).
- **Single-Pass Dominator-Tree Widening + Structural Loop Refinement (`walk.blood:776-808`, `loops/refine.blood:30-200`):** Instead of unbounded chaotic CFG fixpoint iteration, `dom_between_with` identifies cycle headers (`is_cycle`), **widens (`havoc`s to $\top$)** all loop-written slots (`vb_fresh_slot`), then applies deterministic induction refinement (`vb_loop_refine`: `LoopStep = StepUp | StepDown | MonotoneUp | MonotoneDown`, once-per-iteration `OnceIterCache`, `HeaderConj` guard bounds, trip-count caps, and `LoopMask` bit-and bounds).
- **Two-Pass Element-Span Collection + Mandatory `Mode.Check` Replay (`walk.blood:1466-1591`):** Pass 1 collects monotone container element spans (`ElemAcc = Bot | Range | Top`, `domain.blood:7-12`) under `Mode.Infer`; Pass 2 re-walks with seeded spans; **`Mode.Infer` then replays `Mode.Check` on the candidate (`walk.blood:1553-1589`)** and steps down (`allow_wrap_upgrade = false`, `use_elem_span = false`) until `Mode.Check` passes cleanly. Crucially, **`Mode.Check` walks even infeasible subtrees (`walk.blood:522-527, 821-826`, `README.md:19-21`)** so forged proof claims inside dead branches are still rejected!

### 1.4 Zero-Search Replay Certificate Format (`compiler/prove/witness_tests.blood:1-130`)
- **Trusted Core:** `witness_add_i64`, `replay_diff_witness_scoped`, `replay_neg_cycle_i64` — **zero search, zero recursion, zero heap allocation, zero solver imports**.
- **Path Certificate (`src - dst <= bound`):** Finite list of active edge indices `[e_0, ..., e_{k-1}]` checked linearly: `active_len <= edges.len()`, every endpoint `< node_limit`, exact chaining `e_i.a == cur`, overflow-checked `i64` sum `<= bound`, final `cur == dst`. Empty witness (`k == 0`) passes iff `src == dst && 0 <= bound`.
- **Contradiction Certificate (`0 <= -1`):** Non-empty closed cycle (`k >= 1`) with `cur == start` and checked sum `<= -1`.
- **10 Typed Rejection Codes (`WitnessErr`):** `EdgeOutOfRange`, `NodeOutOfRange`, `BrokenChain`, `WeightOverflow`, `WrongDest`, `BoundExceeded`, `EmptyBoundExceeded`, `CycleNotNegative`, `CycleEmpty`, `CycleNotClosed` — hardened against 20 adversarial mutations (`M01..M20`).

---

## 2. Stage A -> Stage B Exact-Operator Transfer to Three Non-Lean Domains

**Bare Operator Extracted (`Stage A`):** Separate untrusted/heuristic fixpoint discovery (`Mode.Infer`) from a minimal, deterministic, zero-search, zero-`assume`, zero-SMT replay kernel (`Mode.Check`) checking SSA transfer enclosures, loop initiation + consecution invariants, and linear-time edge/cycle witnesses over an exact rational ($\mathbb{Q}$) + difference-edge product domain.

| Domain (`Stage B`) | Why Lean 4 Is Heavy Here | Exact Abstract Domain & Transfer Rules | Zero-Search Certificate & Real Targets Verified in `blood_abstract_interp_proto.py` |
|---|---|---|---|
| **(A) Neural Networks & Quantized Inference** | Multi-layer directed-rounding arithmetic, hardware fixed-point saturation (`Q15.16`), hybrid ball-box geometry, and arbitrary-horizon state recurrences require massive IEEE/real-analysis boilerplate in Lean. | Exact $\mathbb{Q}$ intervals (`QInterval`) + interval meet (`min(Ball, Box)`) + exact directed-rounding transfers + loop-invariant norm induction (`initiation` + `consecution`). | **(A1) `Dory 2.0 4B L6.down_proj` `Q15.16` ANE:** statically refutes unpeeled `38,448.5 > 32,767` (`OVERFLOW_PROVED`), certifies `exact-16` 2-peel `[0, 5,765.7] <= 32,767` (margin `27,001.3`). **(A2) `WD-CSD v6` (`264 B`):** certifies hybrid `min(Ball, AsymBox)` tightness (`0.0003` vs `9.375` skew), Zero-Underestimation, and rejects raw simplex CE (`15.0 > 10.0`). **(A3) `HouseholderDelta`:** certifies $\|a_t(I-\beta_t u_t u_t^\top)\|_2 \subseteq [0, 1]$ for $|a_t|\le 1, \beta_t \in [0,2]$ as a widening-free inductive loop invariant for ALL $t \in \mathbb{N}$. |
| **(B) Tensor Math (`FP16`/`BF16`/`INT8` Rounding & Mixed-Radix Strides)** | Bit-exact IEEE binary16/binary32 rounding modes (`RNE`/`RU`/`RD`) over real binades + 5D stride inequalities combine non-linear ULP step functions with integer difference constraints. | Pure-$\mathbb{Q}$ exact IEEE-754 `RNE`/`RU`/`RD` rounding operators (zero Python floats!) + Blood `DiffEdge`/`ScaledEdge` + `replay_diff_witness_scoped`. | **(B1) Real `PRQ-HKV-01` (`l4_archive.py:237-240`):** statically catches `127 * fp16_rne(0.126/127) = 0.1259613 < 0.126` (`0` FN!), and certifies `_fp16_scale_ceil` (`fp16_ru`) across entire continuous binades! **(B2) Real `PRQ-HKV-02` (`torch_mla.py:231-233`):** statically catches 1-ULP `ceil(x * fp32_rne(1/bscale)) < ceil(x / bscale)` drop on `bscale = 49/65536`, certifies `div_ru`. **(B3) GQA 5D Strides:** zero-search path witness certifies `offset <= B*H_kv*C*BC*D - 1` and catches planted `t <= BC` off-by-one. |
| **(C) Continuum Theory (`[REDACTED_SECRET:private_org_ref]`, `continuum`, `ContinuumCore`, Dissipative Flows)** | Continuous-time / perturbed dissipative gradient flows, Lyapunov decay, and trigonometric discrete-to-continuum scale-crossing limits trigger heavy Mathlib real-analysis dependencies (`Filter`, `Real.sin`, `Tendsto`). | Exact $\mathbb{Q}$ Taylor/Maclaurin bracket enclosures + inductive absorbing-ball invariant (`V_{k+1} <= rho_max * V_k + eps`) + Schur recurrence fixed-point enclosure. | **(C1) Dissipative Gradient Flow ($\lambda_L = \rho_{\max} - 1 < 0$):** certifies inductive Lyapunov contraction & absorbing ball $R^* = \epsilon / (1 - \rho_{\max})$ for $\mu$-strongly convex $L$-smooth flow with perturbation $\epsilon$, and refutes unstable step $\eta > 2/L$. **(C2) Steklov Scale-Crossing (`ContinuumCore`):** certifies exact $\mathbb{Q}$ tube for $2/(N^2 \sin^2(\pi d/N)) \to 2/(\pi^2 d^2)$ via Maclaurin sine + Machin $\pi$. **(C3) Bruhat–Tits Schur Contraction:** certifies subcritical invariant $R_L \le p/(p-\rho)$ for $\rho < p$ and refutes critical pinch $\rho = p$. |

---

## 3. Preregistered Stage-1 Kill Gates (`KG-AI-1..5`)

Before expanding this prototype into a production verifier crate/package, Stage-1 MUST pass all five kill gates (executed deterministically in `blood_abstract_interp_proto.py`):
- **`KG-AI-1` (Zero-Float Trusted Core):** `Mode.Check` uses exclusively exact `int` / `fractions.Fraction` arithmetic (`0` IEEE `float` operations in the trusted checker), `0` bare `assert`s, `0` external solvers/SMT, `0` `assume` ops.
- **`KG-AI-2` (Cross-Domain Coverage):** `>= 1` non-trivial real certificate emitted by `Mode.Infer` and replayed in linear time by `Mode.Check` from EACH of (A) Neural Nets, (B) Tensor Math, and (C) Continuum Theory (`9` real cases verified in Stage 1).
- **`KG-AI-3` (Zero False Negatives on Real Bugs):** Both real upstream bugs **`PRQ-HKV-01`** and **`PRQ-HKV-02`**, plus unpeeled `Dory L6` ANE overflow (`38,448.5`), `WD-CSD` simplex CE (`15.0 > 10.0`), unstable gradient step (`eta > 2/L`), and Bruhat–Tits pinch (`rho = p`), MUST be statically rejected (`0` false negatives).
- **`KG-AI-4` (Adversarial Forgery Soundness — `10/10` Planted Faults Caught):** Every forged certificate (tightened interval, broken loop consecution, mutated/flipped/OOB/overflowing `DiffEdge` witness, empty/non-negative cycle, forged claim inside an infeasible branch, pass-budget-as-conflict misuse) MUST fail closed with its exact typed `WitnessErr` code.
- **`KG-AI-5` (`3x R4` Bit-Exact Determinism & Hygiene):** Identical stdout SHA-256 across `-I -B`, `-I -O -B`, `-I -B -W error`, `aletheia audit-check PASS`, `PRIV = 0`, `H4 = 0`.
