# Portal 355 Excavation Report — `astral-sh/ty` (`1.0.0`) & `astral-sh/ruff` (`crates/ty_*`)

- **Portal ID:** `Portal 355` (`2026-12-02`)
- **Primary Portal:** [`astral-sh/ty`](https://github.com/astral-sh/ty) (`isPrivate: false`, `MIT`, `20,293` stars, `359` forks, `1,017` open issues+PRs, default branch `main`, HEAD [`775a21d4fb2a453cb41d3659a1c499590a7d62c8`](https://github.com/astral-sh/ty/commit/775a21d4fb2a453cb41d3659a1c499590a7d62c8), stable release `1.0.0` published `2026-12-01T16:48:40Z`)
- **Implementation Monorepo:** [`astral-sh/ruff`](https://github.com/astral-sh/ruff) (`isPrivate: false`, `MIT`, `51,674` stars, default branch `main`, HEAD [`da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2`](https://github.com/astral-sh/ruff/commit/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2); `astral-sh/ty` pins git submodule `ruff` at [`481071f9f57999c484d5920b5d6ca8f97b132f20`](https://github.com/astral-sh/ruff/commit/481071f9f57999c484d5920b5d6ca8f97b132f20), `21` commits behind `ruff@main`)
- **Novelty & Scope Accounting (`Law 4`):** **`N0`** (`static_source_verified` + public GitHub API + `SOP-19` local RAG; read-only excavation, zero system packages installed, zero `cargo test` compilation performed on `astral-sh/ruff`).

---

## 1. Monorepo Architecture, Non-Default Branches, Open PRs & Portfolio (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 Split Wrapper vs. Monorepo Source Layout

`astral-sh/ty` is **not** a standalone Rust crate tree: it hosts the issue tracker, MkDocs documentation (`docs/`), `BENCHMARKS.md`, release packaging (`dist-workspace.toml`, `cargo-dist`, `maturin`, PGO/BOLT scripts in `scripts/`), and the `ruff` git submodule. Per [`CONTRIBUTING.md`](https://github.com/astral-sh/ty/blob/775a21d4fb2a453cb41d3659a1c499590a7d62c8/CONTRIBUTING.md), all Rust source development and PRs target **`astral-sh/ruff`** across **15 `crates/ty*` crates**:

`ty`, `ty_combine`, `ty_completion_bench`, `ty_completion_eval`, `ty_ide`, `ty_module_resolver`, `ty_project`, `ty_python_core`, `ty_python_semantic`, `ty_server`, `ty_site_packages`, `ty_static`, `ty_test`, `ty_vendored`, `ty_wasm`.

### 1.2 Non-Default Branches & Open PRs (`SOP-9`)

- **`astral-sh/ty`:** `45` branches, `17` open PRs (`1,000` open issues + `17` open PRs = `1,017`).
  - **High-signal unmerged branch:** [`david/gradual-set-theoretic-types`](https://github.com/astral-sh/ty/compare/main...david/gradual-set-theoretic-types) (`5` commits ahead, `304` behind `main`) adds a 225-line formal primer `docs/advanced/set-theoretic-gradual-types.md` plus five Excalidraw/SVG diagrams (`types-as-sets`, `subtyping-poset`, `type-relations`, `gradual-type-relations`, `gradual-union-intersection`) explicitly defining gradual types as sets of static materializations (`G1 | G2 = {m1 | m2}`).
  - Other active branches: `david/type-system-reference`, `david/check-scripts-with-ty` (PR `#5061`), `micha/standalone-ty-interpreter-docs`, `typedrat/publish-ty-wasm-npm` (PR `#4338`), PGO/BOLT/benchmark branches (`charlie/codex-ty-pgo-codegen`, `crmarsh/benchmark-*`).
- **`astral-sh/ruff` (`ty` label):** `387` open PRs labeled `ty`. Key active type-system/soundness PRs:
  - [`#27323`](https://github.com/astral-sh/ruff/pull/27323) (`[ty] Treat bottom-materialized invariant generics as disjoint`, targeting `ty#4122`),
  - [`#27920`](https://github.com/astral-sh/ruff/pull/27920) (`[ty] Preserve tuple Never shape and disjointness invariants`),
  - [`#27953`](https://github.com/astral-sh/ruff/pull/27953) (`[ty] Add design proposal for runtime-empty types`),
  - [`#28473`](https://github.com/astral-sh/ruff/pull/28473) (`[ty] Preserve union alternatives during cycle normalization`),
  - [`#29648`](https://github.com/astral-sh/ruff/pull/29648) (`[ty] Preserve cycle evidence in generic inference`),
  - [`#31206`](https://github.com/astral-sh/ruff/pull/31206), [`#31196`](https://github.com/astral-sh/ruff/pull/31196), [`#31237`](https://github.com/astral-sh/ruff/pull/31237) (hot generic specialization & `object`/`Never` alias bounds).
- **High-signal open `astral-sh/ty` issues (type algebra & cycle walls):**
  - Algebraic / disjointness / negation: [`#202`](https://github.com/astral-sh/ty/issues/202) (disjointness of complements), [`#216`](https://github.com/astral-sh/ty/issues/216) (`AlwaysTruthy | bool` vs `AlwaysTruthy | Literal[False]`), [`#666`](https://github.com/astral-sh/ty/issues/666) (top/bottom materialization for assignability), [`#2233`](https://github.com/astral-sh/ty/issues/2233) (`~AlwaysFalsy`/`~AlwaysTruthy` elimination), [`#3618`](https://github.com/astral-sh/ty/issues/3618) / [`#3619`](https://github.com/astral-sh/ty/issues/3619) (callable/protocol overload disjointness), [`#4654`](https://github.com/astral-sh/ty/issues/4654) (generic equivalence vs declared bounds), [`#4952`](https://github.com/astral-sh/ty/issues/4952) (disjointness filtering in generic call solver), [`#5098`](https://github.com/astral-sh/ty/issues/5098) (refactor-sensitive `unsound-return`).
  - Cycle convergence / non-termination: [`#3837`](https://github.com/astral-sh/ty/issues/3837) (`[panic] Recursive TypeOf across multiple union arms exhausts cycle iterations`), [`#4613`](https://github.com/astral-sh/ty/issues/4613) (hang on decorated class in `while` loop), [`#4614`](https://github.com/astral-sh/ty/issues/4614) & [`#4615`](https://github.com/astral-sh/ty/issues/4615) (cycle-iteration panics), [`#4899`](https://github.com/astral-sh/ty/issues/4899) (`ParamSpec` memory blowup/panic), [`#2871`](https://github.com/astral-sh/ty/issues/2871) (loop headers + overloads collapsing to `Unknown`).

### 1.3 Organization Portfolio, Nested Links & Benchmarks (`SOP-10`, `SOP-18`)

- **`astral-sh` public GitHub org (`isPrivate: false` verified):** `uv` (`92,845`★, Apache-2.0), `ruff` (`51,674`★, MIT), `ty` (`20,293`★, MIT), `rye` (`14,153`★, MIT, archived), `python-build-standalone` (`4,582`★, MPL-2.0), `ruff-pre-commit` (`2,056`★), `ruff-vscode` (`1,686`★), `setup-uv` (`922`★), `ty-vscode` (`387`★, MIT), `uv-pre-commit` (`360`★), `hawk` (`345`★), `agent-plugins` (`323`★), `ty-pre-commit` (`166`★, Apache-2.0), `ty-extensions` (`9`★, MIT — runtime `Intersection`, `Not`, `Top`, `Bottom`, `static_assert`).
- **Hugging Face symmetric check (`SOP-18`):** `0` public models, `0` public datasets, `0` public spaces under author `astral-sh`.
- **Key nested dependency:** [`salsa-rs/salsa`](https://github.com/salsa-rs/salsa) (`isPrivate: false`, `Apache-2.0`, `3,053`★, pinned at `0.28.7` in `astral-sh/ruff/Cargo.toml:194` with `salsa_unstable` feature).
- **1.0.0 Benchmarks ([`BENCHMARKS.md`](https://github.com/astral-sh/ty/blob/775a21d4fb2a453cb41d3659a1c499590a7d62c8/BENCHMARKS.md) & [`CHANGELOG.md`](https://github.com/astral-sh/ty/blob/775a21d4fb2a453cb41d3659a1c499590a7d62c8/CHANGELOG.md)):** Fastest on `16/18` CLI projects (e.g., `black`: `55.4 ms` vs Pyrefly `87.5 ms`, Zuban `145.4 ms`, mypy `935.7 ms`, Pyright `1.707 s`; aggregate `1.46x` faster than Pyrefly, `3.56x` faster than Zuban) and `95%` pass rate on Python's typing conformance suite (up from `29%` at Beta; mypy `57%`).

---

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Heritage Check (`SOP-16`)

- **Artifact:** `scratch/INTERPOSE_PORTAL355_TY.json` (`schema: aletheia.turn0_interpose.v1`, `rag_available: true`).
- **Automated Pillar Matrix (`2/7` lexical hits; Law-5 audited):**
  1. `architecture_silicon` (`score=1`, term `fixed-point` -> `recurrent_loop_state_transport`): **Lexical-only (`OBSTRUCTION`)** — Salsa incremental DAG fixpoints have no operator transfer to GPU recurrent state transport or PTX kernels.
  2. `optimization_quantization` (`score=1`, term `lattice` -> `convex_covering_packing`): **Lexical-only (`OBSTRUCTION`)** — order-theoretic Boolean/Heyting type lattices are algebraically distinct from Euclidean sphere-packing / quantization lattices.
  3. **Manual Law-5 audit of automated `0`-score misses:** Genuine structural hits sit in **`pure_math_formal`** (fibered interval orders, monotone fixed-point lattices, Kleene/Tarski convergence bounds) and **`verification_swarm`** (property-based axiom testing, static type/reachability oracles for Python verification harnesses).
- **Top `EXACT_OPERATOR_VERIFIED` RAG Hits (`8` returned):**
  - `track:track-s21b-escher-self-application-dual-miner` (`ppr=18361/1000000`, `rrf=113/550` — self-application fixed-point tomography; structural kinship to recursive `μa. B` fixed points, but distinct domain),
  - `repo:Foundation-0/bayt-al-hikma` (`ppr=4679/1000000`, `rrf=4/37`),
  - `track:track-s67-blockh4-and-reentrant-flip-ceer`, `repo:Foundation-0/point-charges`, `repo:Foundation-0/ramanujan`, `track:track-s167-es-siliquant-holosphere`, `track:track-s22c-f2x-perfect-polynomials-frontier`, `track:track-s101-bend2-ptx-loom-compiler-tomography` (compiler tomography kinship via incremental static analysis, not PTX/Bend interaction nets).
- **`SOP-16` Historical-Corpus Interposition (`Law 5` Verdict: `NO_FORCED_BRIDGE`):**
  - Checked `Foundation-0/bayt-al-hikma/heritage-exact-operators/` (5 engines: Tusi couple, Kashi chords, Khayyam cubics, Haytham/Farisi/Biruni optics-shadows, Thabit/Khazini/Nafis arithmetic-hydrostatics-physiology) and local `islamic-scientific-heritage-text/06_encyclopedias_institutions/abu_ali_al_husayn_ibn_sina_370_428h/` (which contains Arabic critical editions of Ibn Sīnā's *Kitāb al-Najāt fī al-Manṭiq*, *Manṭiq al-Mashriqiyyīn*, *al-Ishārāt*, and *al-Shifāʾ*).
  - **Honest Law-5 Obstruction:** Classical Avicennian syllogistic/modal logic studies categorical and temporal modalities (*ḍarūrī*/*mumkin*), NOT gradual `Top[T]`/`Bottom[T]` set-theoretic materialization intervals or Salsa demand-driven monotone fixpoint DAGs; no exact operator map exists in `bayt-al-hikma`, so we strictly record **`NO_FORCED_BRIDGE`** (zero vocabulary smuggling).

---

## 3. Deep Exact-Operator Analysis

### 3.1 Gradual Set-Theoretic Type Algebra (`ty_python_semantic`)

In [`crates/ty_python_semantic/src/types/relation.rs`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/relation.rs#L52-L185), `ty` models every gradual type $T$ as a **fiber** $\mathcal{M}(T) \subseteq \mathcal{P}(\mathcal{V})$ of fully static materializations bracketed by its static upper/lower envelope $(\mathrm{Bottom}[T], \mathrm{Top}[T])$:

- For any fully static type $S$, the fiber is singleton: $\mathrm{Bottom}[S] = \mathrm{Top}[S] = S$.
- For `Any`/`Unknown`, the fiber spans the full lattice: $(\mathrm{Bottom}[\text{Any}], \mathrm{Top}[\text{Any}]) = (\text{Never}, \text{object})$.
- For invariant generics (`list[Any]`), `Top[list[Any]]` and `Bottom[list[Any]]` cannot be eliminated into plain Python types and are carried explicitly via `Specialization::materialization_kind: Option<MaterializationKind>` ([`generics.rs#L1202-L1210`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/generics.rs#L1202-L1210)); `ty` deliberately keeps `Bottom[list[Any]]` distinct from `Never` (`materialization.md:77-81`) to avoid spurious mutual assignability across unrelated gradual types.

Over these fibers, `relation.rs` defines **four core predicates**:

| Predicate (`relation.rs`) | Fiber Formula | Order Properties | Structural Role |
|---|---|---|---|
| `is_subtype_of` (`TypeRelation::Subtyping`) | $\forall m_D \in \mathcal{M}(D),\, \forall m_C \in \mathcal{M}(C): m_D \subseteq m_C \iff \mathrm{Top}[D] \subseteq \mathrm{Bottom}[C]$ | Transitive, antisymmetric; **irreflexive on gradual types** (`Any </: Any`; only `Never <: Any`, `Any <: object`) | Exact fiber-worst-case invariant |
| `is_assignable_to` (`TypeRelation::Assignability`) | $\exists m_D \in \mathcal{M}(D),\, \exists m_C \in \mathcal{M}(C): m_D \subseteq m_C \iff \mathrm{Bottom}[D] \subseteq \mathrm{Top}[C]$ | Reflexive on all types; **non-transitive** (`int ~> Any ~> str`, `int /~> str`) | Lossy existential shadow through gradual fiber |
| `Redundancy { pure }` (`is_equivalent_to` uses mutual `pure: true`) | $\mathrm{Top}[C \cup D] \equiv \mathrm{Top}[C] \land \mathrm{Bottom}[C \cup D] \equiv \mathrm{Bottom}[C]$ | Sits strictly between `Subtyping` and `Assignability`; reflexive (`Any <=_red Any`, `(Any & A) <=_red Any`) | Simultaneous dual-endpoint envelope order; **`Divergent` exempted** to preserve cycle termination |
| `is_disjoint_from` (`DisjointnessChecker`) | $\mathrm{Top}[A] \cap \mathrm{Top}[B] = \emptyset$ | Symmetric, irreflexive except `Never`; **one-sided soundness** (aims for `0` false positives, accepts conservative `false`) | Powers `A & B -> Never`, narrowing, reachability, `disjoint-cast` |

**Algebraic Audit via `property_tests.rs`:** [`crates/ty_python_semantic/src/types/property_tests.rs`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/property_tests.rs) encodes QuickCheck invariants partitioned into `mod stable` (18 axioms: equivalence reflexivity/symmetry/transitivity, subtype transitivity/antisymmetry, disjointness symmetry/irreflexivity, `Never`/`object` bounds, `Type::negate == IntersectionBuilder::add_negative`) and **`mod flaky` (8 currently violated/incomplete algebraic laws)**: double negation `~~T == T`, `T & ~T` disjointness (`ty#216`), intersection subtype/assignability projections (`ruff#14899`), permutation invariance of 3-way unions/intersections (`ruff#15513`), union-member non-disjointness, contravariant negation `S <: T => ~T <: ~S` (`ruff#16913`), and `Top[T] ~> T` / `Bottom[T] ~> T`. Crucially, [`property_tests/type_generation.rs#L25`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/property_tests/type_generation.rs#L25) notes `TODO: add variants that exercise generic classes and specializations thereof`, leaving generic `Top`/`Bottom` and `TypeForm` corners uncovered by QuickCheck.

### 3.2 Exact Structural Parallel & Law-5 Boundary to `EXP-Q127` Wall-Breaker Tomography

- **Exact Fiber-Projection Structural Parallel:**
  - In `EXP-Q127` (`Track S259`), passive linear/symmetric boundary observers ($r=2$ Dirichlet-to-Neumann $\Lambda_2$ or symmetric power $P(V)=V^T G_{\mathrm{sym}} V$) sit on a codimension-1 degenerate submanifold that projects distinct internal objects ($K_{1,d}$ vs. $K_d$, $+\beta J$ vs. $-\beta J$) through a **lossy shadow fiber**. Resolving the fiber requires a transverse multi-component observable ($\partial_r \Lambda_r|_{r=2}$, $D_{\mathrm{skew}}$) that distinguishes both sides of the equivalence class instead of collapsing it.
  - In `ty`, `is_assignable_to` ($\exists$-materialization: $\mathrm{Bottom}[D] \subseteq \mathrm{Top}[C]$) is the exact order-theoretic analogue of a **lossy shadow projection**: it collapses the gradual fiber (`int ~> Any ~> str`), breaking transitivity and hiding incompatibility. By contrast, `is_subtype_of` ($\forall$-materialization: $\mathrm{Top}[D] \subseteq \mathrm{Bottom}[C]$) enforces worst-case fiber invariance, while `TypeRelation::Redundancy` is a **dual-boundary envelope tomograph** requiring *both* upper (`Top`) and lower (`Bottom`) fiber boundaries to agree — and `ty` must explicitly exempt `Divergent` from redundancy quotienting (`relation.rs:173-176`) because erasing a cycle-tracking fiber marker destroys downstream fixpoint identifiability.
- **Strict Law-5 Anti-Smuggling Obstruction:** This parallel is strictly at the level of *fibered quotient vs. dual-endpoint invariant preservation*. `ty`'s gradual lattice is a discrete, finite-depth Boolean/Heyting syntax algebra with heuristic budgets — **not** a continuous Banach $W^{1,r}$ variational operator, Bruhat–Tits Euler product, or Berry curvature. There is zero PDE or analytical transfer between `ty` and `EXP-Q127` Arms A–D.

### 3.3 Salsa Incrementality & Fixed-Point Cycle Convergence Walls

- **Hard Salsa Ceiling:** `salsa 0.28.7` caps fixpoint iteration at `pub const MAX_ITERATIONS: u8 = 200` ([`salsa-rs/salsa/src/cycle.rs#L58`](https://github.com/salsa-rs/salsa/blob/master/src/cycle.rs#L58)), packing `(iteration: u8, cancellation_count: u8)` into `IterationStamp(u16)`. Exceeding 200 iterations **panics** (`infer.rs:42-44`).
- **Four-Layer Convergence Architecture in `ty_python_semantic`:**
  1. **Non-monotonic initial window (`TAINTED_CYCLES = 3`, [`lib.rs#L302`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/lib.rs#L302)):** Iterations `<= 3` overwrite rather than union previous results (unless `DynamicType::AmbiguousOverload` degrades precision) so early `Divergent`-polluted narrowing does not permanently poison the union (`types.rs:2785-2815`).
  2. **Monotonic union widening + nest reduction (`types.rs:2816-2836`, `3961-4215`):** After iteration 3, `cycle_normalized_impl` joins `[previous, self]` in stable order, widens growing tuples (`widen_growing_tuples`), and runs `recursive_type_normalized` (`F(F(Divergent)) -> F(Divergent)`).
  3. **Hard type-cycle cutoff (`MAX_TYPE_CYCLE_ITERATIONS = 16`, [`types.rs#L2777`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L2777)):** At iteration `>= 16`, any non-converged type falls back to `Type::unknown()`, leaving 184 iterations of headroom before Salsa's 200-iteration panic.
  4. **Auxiliary monotone latches & structural cycle guards:** `RedundancyPair` uses decreasing boolean conjunction `*previous && current` from initial `true` ([`relation.rs#L5367-L5389`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/relation.rs#L5367-L5389)); `OrderedUnionInput::normalized` bypasses Salsa caching on cycles (`set_theoretic.rs:68-75`); `cyclic.rs` collapses growing generic aliases/protocols/TypedDicts via `TypeIdentity::Growing*` ([`cyclic.rs#L51-L125`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/cyclic.rs#L51-L125)).
- **Remaining Non-Termination / Precision Walls:** Multi-arm recursive `TypeOf` (`ty#3837`), nested decorated generic/context-manager cycles (`ty#4613–4615`), `ParamSpec` blowups (`ty#4899`), and `RecursiveType::recover` / `GenericIntersection::Recursive` interactions still sit near the convergence boundary, while aggressive fallback at iteration 16 can degrade valid loop/overload inference to `Unknown` (`ty#2871`).

### 3.4 Local Host Status & Concrete Value for `aletheia` / `audit-check` / `R4` Harnesses

- **Local host check (read-only, zero installs):** `ty` is **not installed** (`which ty` absent), `ruff` is **not installed**, while **`uv` / `uvx 0.13.9` IS installed** (meaning `uvx ty check` can be invoked ephemerally on demand if explicitly approved, without modifying system packages).
- **Concrete High-Value Integrations for `aletheia` (`50` typed `.py` files under `aletheia/` + `tests/`):**
  1. **Fast Pre-Flight Static Gate (`<100 ms`):** Running `ty check` on `aletheia/` and verification harnesses (`test_*.py`) catches dead/unreachable branches via type-driven reachability, `unsound-return`, `disjoint-cast`, `redundant-condition`, and `missing-type-argument` bugs before running expensive `mutate` or GPU passes.
  2. **R4 `-O`-Safe Assertion Pattern:** `ty_extensions.static_assert` explicitly documents raising `AssertionError` even under Python `-O` (`ty_extensions/__init__.pyi:32`), aligning with Aletheia's `R4` (`-I -O -B`, 0 bare `assert`s) discipline.
  3. **Property-Test Architecture Transfer:** Adopting `ty`'s `stable` vs. `flaky` QuickCheck algebraic-axiom split (`property_tests.rs`) for `aletheia`'s AST/rational/gate invariant test suites improves regression visibility without masking known open edge cases.
  4. **Honest Scope Boundary:** `ty` is a **gradual type checker**, not a security/exact-arithmetic oracle; it cannot replace `aletheia audit-check`'s exact-$\mathbb{Q}$ AST bans (`float`/non-allowlisted imports), `R4` 3-flag runtime parity, or Lean `#print axioms` verification.

---

## 4. Verified `SOP-23` Upstream Catch Hunt (STAGED ON DISK ONLY — NEVER POSTED)

Source-level inspection of `astral-sh/ruff@da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2` (and `astral-sh/ty/scripts/*`, where `build_ty_bolt.py`'s `zipfile.ZipFile.writestr` was tested live in Python and verified **sound** — preserving `ZIP_DEFLATED`, `0o100755` mode, and `testzip() is None`) yielded **2 verified, non-duplicate static catches** staged at `scratch/plans/UPSTREAM_DRAFTS/ASTRAL_TY_UPSTREAM_CANDIDATES.md`:

1. **`crates/ty_python_semantic/src/types/set_theoretic.rs#L1314-L1347` (`IntersectionType::recursive_type_normalized_impl`):** Calls raw `IntersectionType::new(db, positive, negative)` with `.unwrap_or(div)` when `nested == false`, bypassing `IntersectionBuilder` and violating BOTH `T & Divergent -> Divergent` (`builder.rs:2344-2361`, triggering `debug_assert_eq!(self.positive.len(), 1, "`Divergent` should be alone")` at `builder.rs:2643`) AND `T & ~Divergent -> negated_divergent` (`builder.rs:2647-2651`, placing `Divergent` directly into `negative`).
2. **`crates/ty_python_semantic/src/types.rs#L4195-L4198` (`Type::TypeForm` in `Type::normalize_recursive`):** Ignores `nested` and unconditionally propagates `None` instead of preserving `TypeForm[Divergent]` when `nested == false` (unlike immediate neighbors `Type::TypeIs`/`Type::TypeGuard` at `types.rs:2445-2463`, `Type::SlotDescriptor` at `types.rs:4151-4161`, and `KnownInstanceType::Annotated` at `known_instance.rs:424-434`), collapsing top-level `TypeForm[...Divergent...]` to bare `Divergent` and directly feeding Catch 1 inside intersections.

Both catches are tagged `static_source_verified` (`uncompiled_source`) and require local `cargo test -p ty_python_semantic` reproduction before any upstream filing.
