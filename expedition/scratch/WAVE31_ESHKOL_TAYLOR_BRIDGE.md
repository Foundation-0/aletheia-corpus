# Wave-31 Excavation `EXP-Q115b`: Eshkol Exact Taylor-Tower AD, `with-region` Arena & Lean Bridge

**Scope & Provenance:** Strictly CPU-only, read-only scout (`ZERO GPU`, `ZERO` PyTorch CUDA, `ZERO` edits to shared cartography ledgers, `ZERO git push`). Upstream verified live via `gh api` + shallow clone at pinned `690b8453253b030e7abb307d2d93c65e0664e486` (`2026-11-26T19:06:46Z`, `#958`). All local paths below are `$HOME`-relative. Law-5 (`OWN_TERMS_FIRST`): every transfer is restated in our own exact operators first; upstream names are provenance only, never smuggled as our semantics.

---

## 0. Live Corrections to the Brief (Load-Bearing)

| Brief Claim | Live Verdict at `690b8453` | Consequence |
| :--- | :--- | :--- |
| License `Apache`/open-source | **`MIT`** (`LICENSE`: `MIT License, Copyright (c) 2025 tsotchke`; `gh api .license.spdx_id == MIT`; per-file `SPDX-License-Identifier: MIT`) | Code patterns reusable with MIT notice; do **not** cite as Apache-2.0. |
| `395` Lean `4.12.0` formalization **modules** | **`395` top-level theorems (not modules), and not on `master`**: open PR `#962` (`feat/sblc-relax-v140 -> master`) claims `12/12` files, `395` theorems = `287` strengthened + `108` new `EshkolSBLCRelaxation.lean`. At pinned `690b8453`: `proofs/lean/` = `11` files / `146` theorems; whole repo = `44` `.lean` files / `312` theorems / `9,526` lines. | Any `395`-module transfer is `⧇` until `#962` merges; Stage-1 must pin `690b8453` counts, treat `#962` as unmerged candidate. |
| Repo state | `private == false`, `default_branch == master`, `177` stars, `pushed_at 2026-11-27T02:30:37Z`; `20+` open PRs incl. `#962,#960,#959,#967,#973..#980` | Excavate pinned tree only; open-PR claims are hypotheses, not landed facts. |
| `0thernes/secmesh-pqsi/*.esk` | `private == false`, root `LICENSE` = **Apache-2.0** (API `NOASSERTION` due dual docs licensing), `5` files under `eshkol/*.esk`, each `SPDX Apache-2.0`, all `double`-seeded `(derivative ...)` inside `(with-region ...)` | Cross-resonance is API-shape only; zero exact-`Q` seeds upstream (see §4). |

---

## 1. Eshkol Exact Taylor-Tower AD — Own-Terms Restatement

### 1.1 Representation (three coefficient regimes, one recurrence kernel)

- **Object:** univariate truncated series `f(x0+t) = sum_{k=0..K} c[k] t^k`, hence `f^(n)(x0) = n! c[n]` (`inc/eshkol/eshkol.h:289-396` `esh_taylor_t {order_k, flags, epoch:u64, exact_c*, c[]}`; heap subtype `HEAP_SUBTYPE_TAYLOR=23`). Seeds: variable `{x0,1,0,...}`, constant `{v,0,...}`.
- **Coefficient flag (`ESH_TAYLOR_COEFF_MASK` bits 0..7):** `0=F64` (raw `double c[]`), `1=RATIONAL` (`exact_c` overlays `eshkol_tagged_value_t[]`: `int64`/bignum/rational via `lib/core/rational.cpp`+bignum), `2=CARRIER` (ADR-0027 recursive level carrier: coefficients are themselves scalars/jets/towers of strictly smaller epoch). Plus `TANGENT_FLAG 0x100` (parallel reverse-seed series, P5), primal-sign hints `0x200/0x400`, `TANGENT_EXACT 0x800`.
- **Tiers:** order `<=2` keeps legacy 4-jet `{v,d1 e1,d2 e2,d12 e1 e2}` / 8-jet hyper-dual byte-for-byte; order `>=3` literal-`K` → compile-time monomorphized unrolled SSA `[K+1 x double]` alloca (zero heap); dynamic-`K` → heap tower runtime loops (`lib/core/runtime_taylor.c`, `4,033` lines; `lib/backend/autodiff_codegen.cpp`, `16,013` lines; design `docs/design/AD_TAYLOR_TOWER.md`, `732` lines).
- **Single source of truth:** `lib/core/taylor_recurrences.def` (`102` lines) X-macro table consumed by both runtime kernel and IR emitter + auto-generated `d=8` analytic gate; `scripts/check_taylor_unary_routes.py` fails any builtin without a row (SW-210: dispatchers fatal-error, never answer with primal).

### 1.2 Exact recurrences (the transferable algebra)

For series `u,w -> s` (all `O(K)`/`O(K^2)`, ascending-`j` explicit `fma` in F64 tier so `mono(K) == runtime(K)` bit-exact):

- `add/sub/neg`: `s_k = u_k +/- w_k`; `mul`: Cauchy `s_k = sum_{j=0..k} u_j w_{k-j}`; `div`: `s_k = (u_k - sum_{j>=1} w_j s_{k-j})/w_0`.
- `exp`: `s_k=(1/k) sum_{j=1..k} j u_j s_{k-j}`; `log`: `s_k=(u_k-(1/k)sum_{j=1..k-1} j s_j u_{k-j})/u_0`; coupled `sin/cos`; `pow u^r`: `s_k=(1/(k u_0)) sum (j r-(k-j)) u_j s_{k-j}`; `sqrt/tan/sinh/cosh/tanh/sigmoid/relu` derived.
- **Integral family** (`asin/acos/atan/asinh/acosh/atanh/log2/log10/exp2/cbrt`, opcodes `13..22`): one recurrence `s_0=f(u_0), s_k=(1/k) sum j u_j d_{k-j}` with algebraic `d=f'(u)` series (e.g. `atan: d=1/(1+u^2)`). Piecewise `floor/ceiling/truncate/round` (`23..26`): `s_0=f(u_0), s_{k>0}=0`; `abs/relu`: whole-series `sign(u_0)` branch, zero subgradient at kink.
- **Poles/zero-base (SW-222/SW-225):** structurally-zero perturbation coeff contributes `0` even against `inf` (`zfma/pertMul`); division recurrence (not reciprocal-jet) gives closed-form IEEE pole values (`d/dx 1/x @0 = -inf`); `u^r @ u_0=0`: integer `r` exact repeated Cauchy, else first-nonzero-index `m` analysis (`sqrt @0: +inf,-inf,...`; `m>1 -> NaN`).

### 1.3 Exactness contagion (P6, ESH-0191) — the Pillar-B hinge

- Exact seed (`int64`/bignum/rational point) ⇒ `COEFF_RATIONAL` tower; `add/sub/mul/div` + integer `pow` dispatch through exact bignum/rational substrate (`exact_binary`: pure-int via bignum, division/any-rational via `eshkol_rational_binary_tagged_ptr`, bignum-capable, never demotes for int64 overflow — the `x/3` bignum-scale fix).
- First inexact operand, unrepresentable op, or transcendental (`exp/log/sin/cos/tan/sqrt/sinh/cosh/tanh` on F64 path) ⇒ **whole tower** rebuilt `COEFF_F64` (`taylor_materialize_exact_or_demote`); coefficients never mixed-tagged. Tagged integral family keeps rational tails past irrational `s_0` (witnesses: `(derivative-n atan 0 3) = -2` exact, `(derivative-n cbrt 8 3) = 5/3456` exact).
- **Perturbation confusion (Siskind-Pearlmutter):** process-wide never-reused `u64` epoch per live context (ADR-0057); binary ops combine perturbations only on epoch match, foreign tower lifted whole as constant `c[0]`-carrier (ADR-0027 levels, unbounded depth/order); extraction asserts epoch match (compile error literal-`K`, runtime trap dynamic). Reverse-over-Taylor (P5): parallel seed-tangent `c'[k]=d c[k]/d(seed)`, linearized recurrences in lockstep, extraction via unchanged `eshkol_ad_mixed_record` hook.
- **Multivariate:** `gradient/hessian` order `<=2` legacy jets; order `>=3` mixed partials via Griewank-Utke-Walther directional interpolation over univariate towers `f(x+t v_i)` + linear solve (`lib/core/ad/guw.esk`, `sparse_guw.esk`, `tensor_tower.esk`); Taylor models (P8) add interval remainder `TM=(sum c_k t^k) + R` with directed rounding (`rigorous_taylor_models.esk`, `interval_jet.esk`).

---

## 2. Pillar B Transfer Map (`Foundation-0/continuum` [roots], `cave-expedition` [seed], `aletheia` [method])

Our incumbents (verified locally): pure-`Q` Sylvester inertia `P M P^T = L D L^T` Bunch-Kaufman `1x1/2x2` + Faddeev-LeVerrier/Descartes independent cross-check (`$HOME/Projects/expedition/track-s17-zone-canon-sylvester-inertia/zone_sylvester_oracle.py`, stdlib `int/Fraction` only, zero floats on trust path); OptiFab Schur metrology (`track-s51-...`); pure-`Init` Lean `4.36.0` Loop-Schur (`track-s76-circular-pc-loop-schur-holonomy/CircularPCLoopSchur.lean`, zero imports: `loop_schur_2node_metric_exact`, `loop_schur_3node_metric_exact` over `Int` by `ac_rfl/omega`); velocity-engine toolchain `leanprover/lean4:v4.36.0` (`$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/lean-toolchain`). `publish/continuum` + `repos/continuum` are currently one-line theory stubs — the transfer target is greenfield exact-operator content, not a refactor.

### 2.1 Clean transfers (exact, non-smuggled)

| # | Eshkol Operator (own-terms restatement) | Our Exact Form | Why Clean |
| :--- | :--- | :--- | :--- |
| T-B1 | Truncated ring arithmetic in `R[t]/(t^{K+1})`: Cauchy `mul`, triangular `div` solve, `exp/log/pow` triangular recurrences | `Q[e]/(e^k)` over `fractions.Fraction` tuples; Lean `List Int` scaled-integer / `List (Int x Nat)` rational-pair lists, pure `Init` | Recurrences use only `+,-,*,/` by `w_0`/`u_0`/`k` and finite sums — field axioms of `Q` suffice; no analysis, no limits, no `Classical.choice`. Derivative extraction `n! c_n` is `Nat` factorial times `Fraction`. |
| T-B2 | Exactness contagion as a *type-level* regime flag: exact subgraph stays exact, first transcendental/inexact demotes whole tower, never mixed-tagged | Two disjoint Python types `QTower` (all-`Fraction`) vs `FTower` (float, non-trust); Lean inductive `TowerQ k` with no float constructor at all | Stronger in our terms: instead of runtime demotion, transcendental on `QTower` is a *refusal* (`None`/uninhabited branch) except integral-family points with rational `d`-series and rational tail (T-B3). Fail-closed beats demote-silently for certificates. |
| T-B3 | Integral-family trick: `f(u)` via algebraic `d=f'(u)` series keeps exact tails (`atan@0`, `cbrt@8`) | Admit only `(f, x0, k)` where `f(x0) in Q` (or tail-only certificate `c_1..c_k in Q` with `c_0` marked opaque) and `d` built from `mul/div/int-pow` | Gives exact higher derivatives of selected transcendentals at rational points without claiming `exp/sin` series over `Q` in general. |
| T-B4 | Epoch tags against perturbation confusion; foreign level = whole constant carrier | De Bruijn-style level index `lvl : Nat` in Lean tower type `QTower lvl k`; Python oracle carries `epoch:int`, binary op requires `epoch_a==epoch_b or is_constant_lift`; nested = tower-of-towers `QTower (lvl+1)` with `QTower lvl` coeffs | Directly certifies nested `d/dx d/dy` and reverse-over-forward shapes our Schur/Jacobian chains need; confusion becomes a type/epoch refusal, testable by Siskind-Pearlmutter controls (§5). |
| T-B5 | GUW: mixed partials from directional univariate towers + exact linear solve | Directional seeds `x + e v` for `v in Q^m` (unit + pairwise-sum directions), recover Hessian/Jacobian-tensor entries by exact `Fraction` Gaussian elimination; cross-check vs nested-tower Jacobian | Avoids dense `O(m^n)` multivariate jets; solve matrix is small, rational, and independently checkable. Hessian `H_ij = [D_{e_i+e_j}^2 - D_{e_i}^2 - D_{e_j}^2]/2` style polarization is exact over `Q` (char `0`). |
| T-B6 | Schur/inertia composition (not in Eshkol; composition in our terms): tower-Jacobian `J`, tower-Hessian `H` feed block elimination | For symmetric block `M=[[A,B],[B^T,C]]` over `Q` with `A` tower-certified Jacobian block: exact Schur `S=C-B^T A^{-1} B` via fraction-free/Bareiss or `Fraction` `LDL^T`; inertia `In(M)=In(A)+In(S)` (Haynsworth) certified by incumbent Bunch-Kaufman `LDL^T` + Descartes/Faddeev-LeVerrier second oracle | Eshkol supplies exact derivative *entries*; inertia logic remains entirely ours (S17/S51/S76). No upstream inertia claim is imported. |
| T-B7 | X-macro single-table + auto-gate per primitive; fatal (not primal-copy) on missing recurrence | One preregistered primitive table (name, arity, recurrence id, exact-domain predicate, test point, exact expected `k! c_k`); oracle, Lean defs, and R5 controls all generated/checked against that table; unknown op ⇒ refusal | Prevents the SW-210 silent-primal failure class in our engine by construction. |

### 2.2 Obstructions `⧇` (explicit, do not transfer)

- `⧇-B1 F64 tier & FP-contraction bit-exactness:` `mono==runtime` via identical explicit `fma` + ascending-`j` is an IEEE statement. It proves nothing over `Q` and must not enter certificates; our trust path forbids floats entirely (float tower, if kept, is a non-trust performance mirror cross-checked *against* `Q`, never vice versa).
- `⧇-B2 Transcendentals over Q:` `exp/log/sin/cos` towers at generic rational points have irrational/transcendental coefficients; Eshkol demotes to F64. Exact-`Q` engine must refuse (except T-B3) — any Stage-1 claim of exact `exp(1/2)` coefficients in `Q` is false.
- `⧇-B3 Branch/piecewise at kinks & poles:` `abs/relu @0` zero-subgradient and IEEE pole infinities (`+/-inf`, `NaN`) have no `Q` value. Transfer only as *domain predicates*: `u_0>0 / u_0<0` smooth-side series exact; `u_0=0` ⇒ `REFUSE_NONSMOOTH`; `w_0=0` in `div`, `u_0=0` non-integer `pow` ⇒ `REFUSE_POLE`. Silently returning `0` derivative at a kink would corrupt inertia signs.
- `⧇-B4 Tagged-value/heap representation:` 16-byte tagged values, `HEAP_PTR` subtype dispatch, arena-resident bignum/rational pointers, `exact_c` overlay punning, LLVM monomorphization — none exists in Python/Lean-`Init`. Transfer the *algebra*, re-derive representation (tuples/lists); do not transliterate `runtime_taylor.c`.
- `⧇-B5 Reverse tape & closures/control flow (P5/P9):` reverse-over-Taylor seed tangent, AD nodes, differentiable loops/branches/continuations assume a Lisp compiler + mutable tape. Stage-1 scope is closed-form expression DAGs (straight-line `+,-,*,/,int-pow` + T-B3 leaves); general program AD is out of scope and unproved in our Lean.
- `⧇-B6 Taylor-model remainders:` interval `R` with directed-rounding floats is rigorous numerics, not exact-`Q` equality. Only the polynomial part transfers; enclosure claims need a separate exact-rational interval (`[Fraction lo, Fraction hi]`, outward by construction) design — deferred, not Stage-1.

### 2.3 Eshkol Lean tree audit vs our `4.36.0` pure-`Init` standard (`[propext, Quot.sound]`, zero `Classical.choice`)

Measured on pinned clone (regex census, all `44` `.lean`):

- **`proofs/lean/` (`11` files, `146` theorems, `2,868` lines):** standalone Lean `4.12.0` Prelude, zero imports. Files: `ContinuationCoalescence(3)`, `CostedContracts(13)`, `GrothendieckBeyondFrontiers(9)`, `GrothendieckEra1Functional(15)`, `GrothendieckEra2SGAMotivesGRR(18)`, `GrothendieckEra3EsquissePerfectoid(6)`, `GrothendieckEra3StacksDerivators(9)`, `GrothendieckPillarsSixOps(14)`, `ProbabilitySheafHoare(27)`, `StochasticBLCConfluence(12)`, `WorkStealingArenaTwoCell(20)`. Content is finite/structural models (abstract `SmallCat` with bundled `id_comp/comp_assoc` fields, ledger `commit_*` refusal theorems by `simp/decide/omega`, BF16-tie counterexample, Hoare rules over bundled structures) — **not** proofs about the C++/LLVM Taylor kernel or arena runtime (no refinement theorem linking `runtime_taylor.c` recurrences to Lean series semantics was found; that gap is `⧇-B7` below).
- **`sorry`/`axiom` census (whole repo):** `sorry` token `6` occurrences — **all inside header comments** claiming `zero sorry` (zero proof-body `sorry` found); custom `axiom` declarations `0`; `admit` token `8` — all the arena function named `admit`/`admitted`, not the tactic. `#print axioms` guards are widespread in `verification/`.
- **`verification/` (`28` files incl. `blc-memo`, `matmul`, `nested-regions`, `lean-kernel`, `heat-p0`, `authorization`, `timeout-decimal`, `blc`):** imports are `Init`/`Init.Core` + sibling modules only (zero Mathlib). **But** `verification/blc-memo/{Syntax,Readback,Lookup,LinkedPair,Dispatch,Correspondence}.lean` carry checked-in guards: `depends on axioms: [propext, Classical.choice, Quot.sound]` — i.e. **fails our zero-`Classical.choice` standard** (`⧇-B8`). By contrast `verification/nested-regions` theorems `pop_layout/pop_child` report `[propext, Quot.sound]` only (README + driver), matching our standard.
- **PR `#962` (open, unmerged):** claims `12` files / `395` theorems (`287+108`), `0 sorry/0 custom axioms`, new `EshkolSBLCRelaxation.lean` (`108` thms, `[propext, Quot.sound]` only: total expectation/variance, Rao-Blackwell, REINFORCE unbiasedness), plus CI `.github/workflows/lean-proofs-math.yml` (`4.12.0 -DwarningAsError=true`, forbids `sorry/admit/axiom`). Not present at `690b8453` — cite as candidate only.
- **Compatibility `4.12.0 -> 4.36.0`:** files use only Prelude/`Init` + `Nat/Int/List/Option`, `simp/omega/decide/rcases` — surface-portable in principle, but not mechanically guaranteed: `List.set`/`getD`/simp-set drift, `decide` kernel-reduction cost, and any `Classical.choice` leakage via `by_cases`/noncomputable defs must be re-audited per theorem under `4.36.0` with `#print axioms` allowlist `[propext, Quot.sound]`. Bundled-structure theorems (associativity/adjunction laws taken as fields) port as *model* theorems; they do not become Mathlib-free proofs of the named deep results (GRR, perfectoid tilting) — specification-adequacy gap `⧇-B7`: theorem *statements* encode finite shadows of the headlines. Our Stage-1 therefore re-proves only finite list-arithmetic identities we actually need (§5), importing zero upstream Lean files.

---

## 3. Pillar A: `with-region` Lexical Arena vs Our Static CUDA/C++ Arenas

### 3.1 Eshkol mechanism (own terms)

- Syntax `(with-region ['name | ('name size)] body...)` (`ESHKOL_WITH_REGION_OP`): `region_create` mallocs control block (deliberately non-arena, single-owner, `O(1)` steady-state in hot loops, ESH-0214) + `arena_create(max(size_hint,1024), default 8192)`; `region_push` links parent, captures `escape_base` (enclosing arena that provably outlives region) *before* codegen hijacks `__global_arena`, pushes on thread-local stack (`MAX_REGION_DEPTH` checked); body allocates by bump (`arena_block` chain, `arena_allocate_aligned`, grows by malloc-ing blocks unless `arena_create_bounded` no-grow mode); `region_pop -> region_destroy` frees whole arena + name + struct (complete bounded release).
- **Escape discipline (the hard part):** result/store escapes are deep-evacuated (transitive copy) into `escape_base` via forwarding map (`runtime_regions_evacuation.cpp`, write barrier + with-region result escape + unwind share one driver); pinned regions (continuation captured inside may outlive frame, SW-59/SW-74) are **not** reclaimed — blocks adopted zero-copy into enclosing arena (`arena_adopt_blocks`, never re-allocated/rewound, charged to parent accounting), parent re-pinned transitively. Scopes inside arenas: `push/pop/commit_scope`, `arena_scope_end_retaining` (copy-out named survivors, never scan payloads for pointer-like words), per-iteration loop scopes.
- **Lean model (`verification/nested-regions/proof/`, `5` files, `[propext, Quot.sound]`, built with Lean `4.35.0` driver):** `ArenaBump` (aligned bump `ordinary_aligned` for `a in {8,16,64}`, non-overlap `reserves_fresh/apart`, cursor-store `preserves_byte`, early-failure heap-preservation — all under `<2^60` no-wrap premises), `ArenaLedger.admit/grant_sound` (valid-state preservation, generation revocation), `Reclamation.authorize/Permit` (rewind to `mark` allowed only with `Evidence.complete: survives -> accounted` + `Outside` separation + `MetadataOK` no-split-grant; `stays_revoked` across bump/rewind histories), `NestedRegions.pop_layout/pop_child/checked_binding` (pop restores parent layout/domain, child region absent from slots, survivors outside rewound extent). Native gate (`ESHKOL_VERIFICATUM_NESTED_STACK`) checks identities/prefix/inactive-slots before `region_destroy`, aborts on mismatch; evidence boundary explicitly states holder-completeness + runtime-refinement remain open.

### 3.2 Our incumbents

`constexpr` whole-layout static arenas, zero dynamic alloc after one backing allocation: `track-s232-silqing-v2/silqing_arena.hpp` (`1,642` lines: `constexpr compute_silqing_arena_layout(...)` P0-P8 offsets/sizes, `static_assert` wire/VRAM/`<=6.2 GiB`/hot-slot/scratch-fit, 64B canary, fail-closed `ValidationError` descriptor validation), `track-s233-siligemma-v3/siligemma_v3_arena.hpp` (`915` lines), `track-s235-silisphere-v2/s235_silisphere_v2_arena.hpp` (`1,017` lines; brief name `silisphere_v2_arena.hpp` lacks the `s235_` prefix). Lifetimes are static partitions (backbone/hot-bank/KV-ring/scratch/canary), not lexical scopes; reclamation is ring/slot reuse under compile-time budgets.

### 3.3 Transfers vs obstructions

**Clean transfers (invariants, not code):**

- T-A1 **Permit-gated rewind:** adopt `Reclamation.Permit` shape for scratch/slot reuse — reuse of any static subrange requires (i) enumerated survivor set, (ii) proof/check each survivor extent is `Outside` the rewound extent, (iii) no-split-grant (no live object straddles the mark), (iv) generation monotonicity so revoked grants stay revoked. Implementable as `constexpr`/host-side layout checker + Lean `Nat`-interval theorems mirroring `ArenaBump.ordinary_aligned/reserves_fresh` under our fixed alignments (`16/64/256`).
- T-A2 **Parent-restoration binding check:** `pop_child` discipline (domain restored, depth decremented, exactly vacated slot cleared, all inactive slots zero, child id absent) transfers to nested scratch scopes / loop-window collapse and double-buffer ping-pong: assert full slot vector, not just cursor, at scope exit (their denial control keeps right domain/depth but stale child in last slot — cursor-only checks miss it).
- T-A3 **Complete-release accounting:** malloc-control-block lesson restated for us: every host-side bookkeeping allocation paired exactly once, promoted/adopted bytes charged to the enclosing budget counter (never dropped from accounting — SW-74 leak hid because uncounted). Our canary/telemetry partition should charge adopted/pinned bytes identically.
- T-A4 **Early-failure heap preservation + bounded no-grow mode:** `arena=0 or n=0 -> (0, heap unchanged)` and `arena_create_bounded` (overflow ⇒ `NULL`, never malloc) match our fail-closed ethos; formalize as: failed static-alloc/layout-validation mutates zero bytes and returns typed error.
- T-A5 **Never scan payloads for pointer-like words** (`arena_scope_end_retaining` contract): survivors are named explicitly and re-pointed by caller — directly applies to expert-bank/KV slot promotion where bit patterns can alias addresses.

**Obstructions `⧇`:**

- `⧇-A1 Dynamic block growth + malloc/free control blocks, thread-local region stack, mutex/thread-safe arenas, work-stealing routing:` incompatible with device code and our zero-dynamic-alloc static layout; only the bounded no-grow contract transfers.
- `⧇-A2 Deep evacuation/forwarding of arbitrary Lisp heap graphs (closures, continuations, hash tables) + write barriers:` our tensors are flat extents with static descriptors; transitive graph copy has no device analogue and must not be emulated — escape = explicit named-extent copy only (T-A5).
- `⧇-A3 Continuation pinning / `call/cc` stack snapshots with invisible interior pointers:` no counterpart in CUDA kernels; the transferable residue is only the accounting rule (T-A3) that un-reclaimable bytes must be promoted + charged, never silently leaked.
- `⧇-A4 Lean-to-runtime refinement gap (upstream-acknowledged):` Lean proves the *model* transition; completeness of native survivor inventory and that C++ implements the model remain open upstream. Our adoption must therefore prove/check the *layout function itself* (`constexpr` offsets) rather than claim kernel memory safety from interval theorems alone.
- `⧇-A5 Host LLVM/CPU pointer semantics:` 64-bit host addressing, `2^60` no-wrap premises, byte-heap `Nat -> UInt8` model do not model device memory spaces, alignment/coalescing, or concurrent block/warp access; device-side race/aliasing invariants need separate SiliKernels/HoloEmit arguments.

---

## 4. Cross-Resonance: `0thernes/secmesh-pqsi/eshkol/*.esk` (Apache-2.0, Eshkol v1.3.6)

All five programs share one shape — closed-form scalar functions, first-order `(derivative f x0)` at `double` points, whole computation wrapped in a named `(with-region 'secmesh-...)` whose result is only `display` side-effects (no escaping heap value, so evacuation is vacuous):

| File | Differentiated Own-Terms Object | Exact-`Q` Residue |
| :--- | :--- | :--- |
| `finite_key_ad.esk` | `H_min^DI(S)=1-log2(1+sqrt(2-(S/2)^2))`, `H_vN^DI`, gap, finite-key epsilon objective @ `S=2.50` | Algebraic skeleton (`sqrt` of rational at rational `S` with rational radicand) partially T-B3-admissible; `log2/entropy` values transcendental ⇒ derivatives exact only as formal `d`-series tails, values `⧇-B2`. |
| `qgt_geodesic.esk` | Surplus identity `det(g)-Omega^2/4 = (C^2/4) sin^2(theta/2)` checked as float residual @ `pi/3, pi/4` | Identity is a trig-polynomial identity — as a *formal* polynomial identity in `sin/cos` generators it is Lean-provable by ring normalization over `Int` coeffs (our S76 style); float residual `~0` proves nothing. |
| `chern_ising_ad.esk` | `c_eff^2+C^2=1`, GHZ QFI `N^2 sin^2(2a)`, Ising barrier linear in `phi0` | Barrier derivative (`2kJ`) is exact-`Q` trivially; conservation is again a formal trig identity. |
| `monogamy_commitment_ad.esk` | `sqrt(8-S^2)`, `sqrt(1-C^2)`, `sqrt(1-TV^2)` ceilings @ `2.4/0.6/0.8` | Best Stage-1 fodder: at those rational points radicands are rational squares (`8-2.4^2=2.24` no; `1-0.6^2=0.64=0.8^2` yes; `1-0.8^2=0.36=0.6^2` yes) — exactly the T-B3 rational-`sqrt` admissibility test. |
| `bandwidth_opt.esk` | Quadratic/affine mesh byte counts, `d/dN`, ceiling elasticity @ `N=32` | Pure polynomial/rational — fully exact over `Q` (derivatives are affine); ideal smoke corpus. |

Verdict: resonance confirms API ergonomics (`derivative` + lexical region as scratch discipline for sensitivity reports) but contributes **zero** exact coefficients, zero higher-order (`derivative-n`/`taylor`) use, and zero nested-AD evidence. Reuse as Stage-1 *test-function corpus* (re-seeded at exact rational points, Apache-2.0 attribution), not as evidence.

---

## 5. Stage-1 Spec: Track S241 Candidate — Pure-`Q` Taylor-Tower Exact AD & Schur-Inertia Certificate Engine (Preregistered)

**Question:** Can exact derivatives/Jacobians/Hessians of rational expression DAGs, computed by a truncated `Q[e]/(e^k)` tower with epoch discipline, feed our incumbent exact Schur/Sylvester inertia certifier with bit-exact (rational-equality) agreement against two zero-shared-code oracles, under pure-`Init` Lean `4.36.0` theorems with axioms `<= [propext, Quot.sound]`?

### 5.1 Frozen scope & artifacts (no scope growth after preregistration)

- **Expression DAG grammar (closed):** leaves `Const(q:Fraction)`, `Var(i)`; nodes `Add, Sub, Neg, Mul, Div (denominator c0 != 0), IntPow(n:Int, base c0 != 0 if n<0)`; T-B3 leaves `Atan, Cbrt, SqrtRat` admitted only when admissibility predicate (§5.3) holds. Everything else (`exp/sin/log` generic, `abs/relu/floor`, loops, closures) ⇒ typed refusal. Order `k in {1,2,3,4,6,8}`, vars `m <= 4`, matrix dim `<= 8` (Stage-1 bounds; larger ⇒ refusal, not slowdown-tolerance).
- **Oracle-1 (subject):** Python stdlib only (`int`, `Fraction`, `math.factorial` on `Nat` only): `QTower = tuple[Fraction,...]` length `k+1` + `epoch`; ops implement §1.2 recurrences; `deriv_n = factorial(n)*c[n]` (`Fraction`, exact `==`); directional/GUW Jacobian+Hessian recovery (T-B5); Schur `S=C-B^T A^{-1} B` + Haynsworth inertia via incumbent S17 Bunch-Kaufman code path imported read-only or reimplemented from spec (pin decision in prereg JSON).
- **Oracle-2 (independent, zero shared code):** symbolic differentiator over the same DAG grammar producing derivative *expressions* by term rewriting (sum/product/quotient/chain rules), evaluated with `Fraction`; plus exact rational finite-difference *identity* check only where it is an exact theorem (polynomials: forward-difference with `Fraction` step `h` divided-difference equals derivative for degree `< k` via Stirling numbers — used solely as third vote on polynomial subcorpus, never as float approximation). Oracle-2 shares no functions/files with Oracle-1 (separate authorship pass, separate module, grep-gate on shared identifiers).
- **Lean (`4.36.0`, pure `Init`, zero imports beyond `Init`):** scaled-integer series `QSer k := List Int` with common-denominator certificate or `List (Int × Nat)` reduced pairs; prove (§5.2) by `simp/omega/ac_rfl` + `Int` ring lemmas, `#print axioms` allowlist enforced by driver.
- **Corpus:** (a) polynomial/rational families `x^p`, `p(x)/q(x)`, Rosenbrock-quadratic, `2/3`-node Loop-Schur energies from S76 (bridges to `loop_schur_*_metric_exact`), secmesh bandwidth quadratics + monogamy ceilings (rational reseeds); (b) random DAG fuzz with frozen seed list in prereg JSON (rationals with numerator/denominator digit caps, digit-growth recorded).

### 5.2 Exact Lean theorems to prove (statements frozen; names are ours)

1. `qser_add_coeff`, `qser_mul_cauchy` (coeff `k` of product = finite `List` convolution sum), `qser_mul_comm`, `qser_mul_assoc_trunc`, `qser_one_mul`, `qser_add_comm/assoc` (truncated ring laws to order `k`).
2. `qser_div_unique` (`w0 != 0 -> exists! s, trunc_mul s w = u` via triangular recursion), `qser_intpow_succ` (integer power = iterated Cauchy, negative via `div`).
3. `qser_deriv_extraction` (seed `{x0,1,0..}` through `Add/Mul/Div/IntPow` DAG evaluation ⇒ coeff `n` times `n!` equals Oracle-2-style formal derivative value — stated against a Lean-defined formal derivative on the DAG inductive, by induction on DAG).
4. `qser_epoch_constant_lift` (foreign-epoch tower under binary op = evaluation with that sub-DAG replaced by its `c0` constant — perturbation-confusion safety, Siskind-Pearlmutter shape).
5. `hessian_polarization_q` (`2*H_ij` recovery identity from three directional second derivatives, over `Int`-scaled rationals, char-0 division by `2` explicit).
6. `schur_haynsworth_2x2` + block statement for `<=8` as `LDL^T` congruence invariance: if `P M P^T = L D L^T` certificate checks (`Int/Fraction`-scaled checker def returns `true`) then inertia read from `D` signs (`1x1` sign, `2x2` determinant/eigen-sign rule) — checker-soundness form in S76 style, no eigenvalue existence claims.
7. Refusal soundness: `evalQ_dag_transcendental_none`, `evalQ_div_zero_c0_none`, `evalQ_kink_none` (admissibility predicate false ⇒ evaluator returns `none`).

### 5.3 Admissibility & refusals (fail-closed)

Exact leaf admitted iff: `SqrtRat(u)`: `u0 = a^2, a in Q, a != 0` (then `pow` recurrence `r=1/2` stays in `Q`); `Cbrt(u)`: `u0 = a^3 != 0`; `Atan(u)`: tail-certificate mode (`c0` opaque, `c_1..` from `d=1/(1+u^2)` exact) or `u0=0` full mode. All other transcendentals, `w0=0`, `u0=0` with non-integer/`n<0` pow, kink points, epoch mismatch on extraction, digit-cap overflow, `k/m/dim` over frozen bounds ⇒ distinct typed refusals — counted as PASS only when raised exactly as preregistered.

### 5.4 R5 must-fail controls (`>=25`, domain-valid; each must be rejected or must disagree-and-abort)

1. `exp` at `x0=1/2` exact request; 2. `sin` at `x0=1`; 3. `log` at `x0=2`; 4. `sqrt` at `x0=2` (irrational `c0` full-mode); 5. `sqrt` at `x0=0`; 6. `cbrt` at `x0=2`; 7. `div` by series with `w0=0, w1=1` (`1/x @0`); 8. `div` by zero series; 9. `pow(x,1/2)` non-integer exponent encoding; 10. `pow(x,-1) @0`; 11. `abs @0` derivative request; 12. `relu @0`; 13. `floor` any derivative `n>=1` as exact-`Q` claim; 14. epoch-confusion: extract inner-epoch coeff as outer derivative (Siskind-Pearlmutter `d/dx[x * (d/dy x*y @2)]` wrong-epoch variant); 15. nested-constant violation: inner pass independent of outer var must stay constant (mutated oracle that leaks must be caught by Oracle-2 disagreement); 16. GUW with collinear/insufficient directions (singular recovery matrix); 17. Hessian of non-`C^2` piecewise DAG at kink; 18. Schur with singular pivot block `A` (request `A^{-1}` route); 19. non-symmetric matrix fed to inertia certifier; 20. `2x2` Bunch-Kaufman pivot mis-signed `D` (mutant certificate); 21. permuted `P` inconsistent with `L D L^T` (mutant); 22. factorial-extraction off-by-one mutant (`(n-1)! c_n`); 23. Cauchy convolution truncated one term early (mutant); 24. mixed-tag tower (one float coeff injected into `QTower`); 25. float seed (`0.1`) passed as exact point; 26. rational with denominator `0` / unreduced non-canonical input claiming canonical cert; 27. digit-cap overflow DAG (must refuse, not truncate); 28. `k=9` / `m=5` / `dim=9` over-bound requests; 29. secmesh `log2`-entropy value claimed in `Q`; 30. Lean-side: theorem file with injected `sorry`, injected `Classical.choice` (via `by_cases` on undecidable prop), or `Mathlib` import — driver/allowlist must reject all three mutants.

### 5.5 Success metrics & `KILL_IF` (falsifiable, preregistered)

- **PASS requires all:** (i) Oracle-1 vs Oracle-2 exact `Fraction ==` on 100% of admitted corpus (derivatives to order `k`, full Jacobian, full Hessian); (ii) Schur/Haynsworth inertia triples agree with direct whole-matrix `LDL^T` inertia on 100% of admitted block corpus; (iii) all `>=25` R5 controls fail exactly as typed; (iv) Lean file builds on `4.36.0` with `0 sorry/0 warnings`, every `#print axioms <= [propext, Quot.sound]`; (v) `python3 -O` parity, zero floats on trust path (AST/grep gate), CPU wall-time + max rational digit growth reported.
- **`KILL_IF`:** any Oracle-1/Oracle-2 rational disagreement unexplained by a preregistered refusal; any `Classical.choice`/`sorry`/Mathlib in Lean closure; any float reaching a certificate field; any R5 control accepted; Hessian/GUW recovery requiring float solve or tolerance comparison; digit growth forcing silent truncation; epoch-confusion control producing the wrong-but-plausible derivative without refusal. Any `KILL_IF` ⇒ track stops at Stage-1 negative result, bridge downgraded to T-B1-only (univariate polynomial/rational derivatives), no Schur composition claim.

### 5.6 Pure-`Q` Smith `EV/cost` ranking (candidates from this excavation)

| Rank | ID | EV (`Q`) | Cost (`Q`) | `EV/cost` | Candidate |
| :---: | :--- | :---: | :---: | :---: | :--- |
| 1 | `EXP-Q115b-S241` | `25/8` | `3/2` | `25/12` | S241 as spec'd above (tower + GUW Hessian + Schur-inertia, Lean §5.2). |
| 2 | `EXP-Q115b-A1` | `13/8` | `3/2` | `13/12` | Permit-gated static-arena rewind checker (T-A1/T-A2) + Lean interval port for SiliStack layouts. |
| 3 | `EXP-Q115b-B2` | `45/32` | `2/1` | `45/64` | Exact-rational interval Taylor models (`[Fraction]` enclosures) — only after S241 PASS. |
| 4 | `EXP-Q115b-B3` | `9/8` | `5/2` | `9/20` | Port/re-prove selected `#962` SBLC-relaxation variance theorems to `4.36.0` if/when merged — blocked on upstream merge + adequacy audit. |

---

## 6. Verdict

Eshkol is a genuinely exactness-aware AD compiler: the truncated-Taylor recurrence algebra, whole-tower contagion discipline, epoch anti-confusion mechanism, integral-family exact tails, and GUW directional recovery transfer cleanly to a pure-`Q` / pure-`Init` derivative engine — stronger in our fail-closed form — and compose with (never replace) our incumbent Schur/Sylvester inertia certifiers. The `with-region` contribution to Pillar A is its *permit/evidence invariant shape* and parent-restoration slot discipline, not its LLVM/CPU runtime. The headline Lean numbers require correction (MIT not Apache; `395` theorems on an open PR, `146` at pin; `Classical.choice` present in part of `verification/`), and no upstream proof links Lean models to the Taylor/arena runtimes — Stage-1 S241 is therefore a re-derivation with preregistered kills, not an import.
