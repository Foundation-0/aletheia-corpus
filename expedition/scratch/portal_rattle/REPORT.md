# P708 / LPI-138 — Portal Report: `anthropics/rattle`

Generated: 2026-12-18. Portal root: https://github.com/anthropics/rattle
Artifacts: `repo/` (full clone), `link_dag.json`, `sop19_interpose.json`, `build.log`.

---

## 1. Repo Metadata, Branches, PRs, Issues, Author Graph (SOP-9 / SOP-10)

**Metadata (via `gh repo view`, 2026-12-18):**
- Created `2026-12-17T15:10:54Z`; updated `2026-12-18T18:28:39Z`; default branch `main` (the **only** branch).
- Stars: **3,016**; forks: **112**; license **Apache-2.0**; primary language **Rust**; description empty.
- Commit history: **exactly one commit** — `3237c149` "Initial release" by **Sujay Jayakar** (`antsujay`). Single-author release dump; the `contributors` API returns only `antsujay: 1`.

**Author graph (SOP-10):** `antsujay`'s public repos are `antsujay/jemacs` (0 stars, empty description) and a fork `antsujay/tokio` (1 star). No prior formal-verification portfolio is visible publicly; the repo itself is the entire public record. Community PR authors (`vincentkoc`, `meiiie`, `YourWisemaker`, `eugenebokhan`, `bond15`) appear only in the first 24 hours of issue/PR traffic.

**Branches:** `main` only.

**PRs (9 total, all within 24h of release):** OPEN — #27 "No Thanks" (bond15:version2), #25 antt index core declarations (meiiie), #23 pattern-binder grouping fix, #22 bare-CR-in-comments fix, #21 float spelling in `concat!`, #17 product-sign argument lookup (all vincentkoc), #3 arm64 bootstrap for macOS/iOS (eugenebokhan). CLOSED — #14, #12 (YourWisemaker, docs/primer fixes).

**Issues (~15 open):** genuine technical reports — #9 "Concurrency bugs in host.c", #18 `rattle/logic/floats` project file misses char/string extensions (354 modules fail `antt check`), #19 no `.gitattributes` so CRLF checkouts can't check, #20 `antt help NAME` exits 0, #13 reproducible-builds question, #11 similar-project claim (`dawalama/axiom-lang`); plus noise/spam — #28 "hey fellow nerds", #29, #15 (account-ban complaint), #26 (unrelated ML framework pitch), #10/#16 meta. Issue #30 "It's way too slow… 100x faster" and #31 "Agent-written proofs need harnesses that don't compact context" are the most strategically relevant.

**Nested link DAG (SOP-18, from `link_dag.json`, depth 2, 27 nodes / 12 edges):** root connects to — `RedPRL/cooltt` (inspired-by, AnTT), `AeneasVerif/aeneas` (used to verify AnTT's slow kernel layer by translation to Lean; proof unpublished), `verus-lang/verus` (soundness-record comparison point), `leanprover/lean4` + `elan` (hosts x86-model Lean half and unpublished consistency proofs), `leanprover-community/mathlib4` (AnTT checks a translation of nearly all of Mathlib in ~6 min/16 cores, preliminary), plus comparison points (`digama0/lean4lean`, `AndrasKovacs/smalltt`, `agda-core`, `nanoda_lib`, `grh-lean`), theory papers (Cartesian cubical TT; Gratzer et al. controlled unfolding, doi 10.1017/S0960129525100327), ecosystem depth-2 nodes (aesop, batteries, lean4export), tools (bazelisk — **not present on this machine**, rustup; AnTT pins nightly-2026-08-15), and blogs (Lean verified-kernels announcement, Lean kernel soundness postmortem, Isabelle broken-proofs, arena.lean-lang.org). Companion tools inside root: `rattle/tools/format`, `rattle/tools/tracer`, `antt/crates/antt-lsp`, `antt/tools/agda2antt`, `x86-model/x86-run`, `x86-model/x86-demo`.

---

## 2. Build Status (honest)

- `build.log` (346 B) shows **only three "Compiling" lines** — `antt-tactics`, `antt-elab`, `antt-cli` — i.e., an `antt` Cargo build **was in progress when the log was captured; there is no completion line and no test output**. No `cargo test` result exists anywhere in the artifacts.
- `rattle/build/rattle` **does not exist** — the Rattle compiler has **not** been built (it requires Bazelisk, which is not installed, plus 4–6 hours and 32 GiB RAM per `rattle/README.md`).
- `antt/target/release/` exists but a fresh `cargo build` attempt in this session stalled on rustup syncing the pinned `nightly-2026-08-15` toolchain and was killed at the 25 s timeout. **Verdict: no successful build or test run is evidenced in these artifacts.** Do not claim otherwise.
- Approximate source volume (whole clone, includes `third_party`): Rust ~1.28M lines, Rattle (`.rt`) ~120k lines, Lean ~108k lines, AnTT (`.antt`) ~14.6k lines.

---

## 3. Deep Technical Walkthrough

### 3.1 `rattle/` — verified Rust dialect (Bazel-built, self-hosting)
- **Contracts:** functions declare `requires`/`ensures` written in **AnTT**. The compiler turns each function into proof obligations, discharges routine ones from the borrow checker, and leaves the rest to tactics or handwritten proofs (`docs/BY_HAND.md`).
- **Verified `unsafe`:** unsafe blocks are verified along with everything else; a verified program without foreign code has **no undefined behavior**.
- **Rust dialect:** supports a Rust dialect (edition-like); ordinary Rust without contracts still gets memory-safety proofs, often with no manual proof effort (`tests/dialect/`).
- **Verified backend:** proofs are about **MIR**; the backend's refinement theorem (`compiler/backend/refinement/README.md`) carries them down to the executable **for programs without foreign code**. The front end (source→MIR) is proven memory-safe apart from its AnTT calls but is **trusted for correctness**.
- **Self-hosting bootstrap:** compiler is written in Rattle. Stage 1: Cargo builds AnTT (trusting its production Rust implementation). Stage 2: AnTT runs a small Rattle compiler **written in AnTT** (reference front end + simple verified backend) to compile the real compiler. Stage 3: self-host, ending with **two O3 builds that must match byte-for-byte**. The final `rattle` executable is **not verified** (statically links AnTT, built without checking proofs); backend proofs are **rechecked with AnTT alone** (`bootstrap/recheck/`).
- **Limits (stated by the repo):** x86-64 Linux only, AVX2 required; language and stdlib incomplete; a verified program can still abort on stack/heap exhaustion and the backend theorem **allows stack overflow at any call**; `docs/THREAT_MODEL.md` enumerates the trusted base and known holes. `rattle build --unproved` skips all proofs with **no guarantees**.
- Compiler submodules: `syntax, resolve, elaborate, typeck, traits, borrowck, mir, lower, encoding, backend, proving, engine, interpreter, cli, driver, limits, lemmas, known, pool, body, base, antt, antt-facade, test-harness`.

### 3.2 `antt/` — proof assistant (Cargo, Rust, ~20 crates)
- **Theory:** predicative **Cartesian cubical type theory** (Cambridge MSCS paper); inspired by (Cubical) Agda and `cooltt`. Indexed and **higher inductive types**, **univalence with computational content**; classical axioms (LEM) opt-in per project.
- **Tactics as terms:** `rw`, `simp`, `omega` (linear arithmetic), `grind` are **terms** in a bidirectional checker — **no mutable goal state** (explicit contrast with Lean). Opacity via **controlled unfolding** (Gratzer et al.), positioned against Lean's `opaque`/`@[irreducible]`.
- **Scale:** parallel, declaration-level cached checking that accounts for callee unfolding; definitions opaque by default. Claim: checks a translation of nearly all of **Mathlib in ~6 min on 16 cores** (preliminary).
- **Small kernel:** minimal kernel rechecks every elaborator term. **Two-kernel design:** production Rust kernel + a slow "proved" rule layer verified by translation to Lean via **Aeneas** (proof itself unpublished). Positioned against Lean's newly-shipped verified kernels and independent recheckers (arena.lean-lang.org).
- **Embedding:** packaged as a Rust library; hosts can add modules/syntax/tactics as plugins. Hosts must build with `overflow-checks = true` or wrapping arithmetic can yield proofs of `⊥`.
- **Honest soundness record** (`docs/soundness-record.md`, `soundness-ledger.md`): a long ledger of found-and-fixed bugs — kernel admissions from text (incl. 32-bit counter wrap proving a false statement), **21 false statements from cache bugs**, elaborator misreads, race conditions over warm caches — with open items still listed. This is a genuine postmortem genre document, not marketing.
- Crates: `antt-core, antt-terms, antt-values, antt-elab, antt-tactics, antt-refiner, antt-native, antt-export, antt-cli, antt-lsp, antt-ide, antt-matches, antt-meter, …` (20 total). Tooling: `agda2antt` translator, mathlib translation pipeline (`antt/mathlib`).
- **README banner: "Research preview. Not maintained and not accepting contributions."**

### 3.3 `x86-model/` — formal x86-64 semantics (Lean 4 + AnTT dual formalization)
- **Dual implementation:** machine model in both **Lean** (`x86/lean`) and **AnTT** (`x86/antt`): decoder, encoder, instructions, memory ordering, paging, interrupts, virtual machines. `x86-user`: Linux processes on top. Specializations for chip families observed to **deviate from Intel/AMD manuals**; `x86/docs/COVERAGE.md` lists what is left out.
- **Runner:** `x86-run` executes real binaries on the executable interpretation of the semantics (needs x86-64 Linux, C compiler, Linux ≥ 6.7); **not a security sandbox**. Examples run real software on the model: nginx (3 min), Linux boot + shell (5 min), OpenJDK (11 min), gcc ray tracer (14 min), Doom (15 min), Linux-in-VM (15 min), CPython+NumPy (17 min), **Lean proving a theorem about x86-model itself (50 min)**.
- **Verified compiler demo:** `x86-demo` — small verified compiler for an expression language with an **end-to-end proof** that the compiled binary, as a Linux process under the model, prints the expression's value.
- **Validation honesty:** "heavy red-teaming by Claude" + fuzz testing on real hardware — real-hardware conformance is **tested, not proved**; `x86/docs/CLAIM.md` and `x86-user/docs/CLAIM.md` state the exact claims and assumptions.

### 3.4 `skills/` — agent-facing documentation
- `skills/rattle/SKILL.md` (+ `references/`): the prove-and-iterate loop for `.rt` files — write spec/contracts, run `bazel run //PACKAGE:NAME.dev`, copy goal text verbatim, give every loop an invariant first, expect ~20 runs; **forbids** weakening contracts, strengthening `requires`, or adding `proved = False`/`unproved`/`axioms` to get a pass.
- `skills/antt/SKILL.md`: AnTT workflow — `antt check [--allow-holes]`, `antt info`, `antt type`, `antt nf`, `antt fmt`; exit codes 0/1/2/3; cache is trusted so use `--no-cache` + `antt print --standalone` for auditing others' text; worked examples of HITs (`Bag` with `swap` path constructor), induction-as-recursion, `elim`.

---

## 4. Law 5 Stage A→B Bare-Operator Extraction & SOP-19 Interposition (7 pillars)

`sop19_interpose.json` (schema `aletheia.turn0_interpose.v1`, guard: *TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION*): **2 of 7 pillars hit**.

| Pillar | Hit | Score | Matched primitives (terms) | Required action |
|---|---|---|---|---|
| Architecture & Silicon (HoloSphere/SiliKernels/HoloEmit/SiliSense) | yes | 3 | `fast_transform_fourier_hadamard` ("kernel"); `hardware_memory_sparsity` ("cache", "paging") | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION |
| Verification, Governance & Swarm (Aletheia, CS-01..28) | yes | 2 | `eval_governance_efficiency` ("audit", "cache") | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION |
| Bio & Connectome (S102 MaleCNS) | no | 0 | — | CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE |
| Historical & Foundational (Bayt al-Hikma) | no | 0 | — | CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE |
| Optimization & Quantization (SiliQuant/Weft) | no | 0 | — | CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE |
| Physical & Manufacturing (OptiFab) | no | 0 | — | CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE |
| Pure Math & Formal Proofs (math0/quotient-lp) | no | 0 | — | CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE |

**Stage A→B honest reading:** the matched terms are **lexical, not operational**. "kernel" matches because AnTT has a proof *kernel* while HoloSphere has GPU *kernels*; "cache"/"paging" match because both rattle's x86-model and our silicon tracks discuss caches and paging; "audit"/"cache" match Aletheia's audit-cache governance vocabulary against AnTT's declaration-level check cache. **No exact operator transfer has been verified** — every hit carries `required_action: AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION`, i.e., Stage B (bare-operator extraction) is still owed for both hit pillars. RAG hits (8 tracks, all gate_status `EXACT_OPERATOR_VERIFIED`) are our own archive's Lean 4.36.0 formalizations (S72b saddle-point, S209, S226, S30 SiliQuant tomography, S80, S42, S201, S71) — they confirm our archive's verification vocabulary, not a rattle operator transfer.

---

## 5. SOP-27 Future-Back Inversion & Recursive "Why?" Peeling

- **Future-back:** *If* agent-authored verified systems code becomes the default, *then* the bottleneck is proof engineering throughput, not proof theory. Rattle+AnTT is a bet that contracts-in-a-cubical-TT plus a self-hosting compiler can carry agent-written proofs at scale (issue #31 — "agent-written proofs need harnesses that don't compact context" — is the author's own tell).
- **Why chain:** Why care? → Our pillars emit safety-critical-adjacent kernel code (HoloEmit PTX/AVX-512, SiliKernels). Why does that matter? → Because a wrong kernel silently corrupts quantization math (SiliQuant rate-distortion claims). Why does rattle address it? → It proves memory safety *and* functional contracts down to the binary via MIR-level proofs + backend refinement. Why not just use it? → Because it is x86-64-only, hours-to-build, research-preview, and its own README disclaims maintenance.
- **Bedrock stop (honest):** every layer bottoms out in a trusted base. Rattle trusts its front end and ships an **unverified** final executable; AnTT trusts its production Rust kernel (the Lean-verified slow layer's proof is unpublished); x86-model's hardware conformance is **tested, not proved**; the bootstrap's byte-identical O3 self-build is a consistency check, not a correctness proof. **Recursion terminates at: "the trusted computing base shrinks but never reaches zero."** That is the bedrock; no further "why" produces a different answer.

---

## 6. Concrete Verification Synergies vs Honest Non-Fits

### Synergies — 3 falsifiable experiments (with kill gates)

1. **AnTT as an independent second-opinion rechecker for Aletheia `audit-check`/`leanchecker` (R4).**
   Take one of our existing Lean 4.36.0 formalizations (e.g., track S72b two-level saddle-point for block-Hadamard quantization), translate it through the `antt/mathlib` pipeline (or `agda2antt` for an Agda intermediate), and recheck with `antt check --no-cache`.
   **Kill gate:** stop if (a) the translation drops >5% of declarations, or (b) AnTT check time exceeds 2× the Lean 4.36.0 check time on the same 16-core budget, or (c) any declaration checks in Lean but is refused in AnTT without a identified theory gap (e.g., a Lean-specific axiom). Success criterion: bit-for-bit agreement of the theorem statement's normal form (`antt print --standalone`) across both checkers.

2. **x86-model as an execution oracle for HoloEmit/SiliKernels host-side AVX-512 code.**
   Compile one small SiliKernel host wrapper (the AVX-512 `[16,11,4]` lane code from track S126, **not** the sm_86 PTX) and run it under `x86-run`, diffing outputs against native execution.
   **Kill gate:** stop if (a) any instruction used is listed in `x86/docs/COVERAGE.md` as uncovered, or (b) slowdown exceeds ~1000× making the oracle impractical, or (c) any output divergence appears that is not traceable to a documented chip-family deviation. Note up front: **PTX/sm_86 is out of scope** — the model is x86-64 only.

3. **Rattle contracts on one SiliQuant/Weft quantization kernel (FWHT_256).**
   Port the finite-N `FWHT_256` butterfly (track S164/S156b) to `.rt` with `requires`/`ensures` in AnTT stating the exact transform identity, and drive the proof loop per `skills/rattle/SKILL.md`.
   **Kill gate:** stop if (a) the Rattle compiler cannot be built on this machine (Bazelisk absent; 4–6 h / 32 GiB requirement) within one session, or (b) after 20 proof iterations (the skill's own expectation) open goals remain that require weakening the contract — per the skill, that is a failure, not a pass. Success criterion: `bazel build` exits 0 with the transform-identity `ensures` intact.

### Honest non-fits

- **sm_86 PTX / GPU kernels (HoloEmit, SiliSphere):** x86-model formalizes **x86-64** only. No GPU ISA semantics exist here. Non-fit, full stop.
- **S102 MaleCNS connectome, Bayt al-Hikma corpora, OptiFab physical simulation:** zero operational overlap; SOP-19 correctly scored them 0.
- **SiliQuant/Weft optimization *search*:** rattle verifies given code+contracts; it does not optimize or search quantization configurations. Verification ≠ optimization.
- **Upstream contribution:** AnTT README states **"Not maintained and not accepting contributions."** SOP-23 opportunities are logged below but no PR will be opened.

---

## 7. Upstream Contribution Opportunities (SOP-23 — logged only, NO PR opened)

1. **Issue #9** — "Concurrency bugs in host.c" (`x86-run` host): a concrete, reproducible-sounding concurrency report; a careful reproduction + minimal test case would be genuinely useful.
2. **Issue #18** — `rattle/logic/floats` project file misses char/string extensions, so `antt check` fails on 354 modules: a one-line project-file fix; high value-to-effort ratio.
3. **Issue #19 / #20** — missing `.gitattributes` (CRLF checkouts break checking) and `antt help NAME` exiting 0: trivial hygiene fixes.
4. **PRs #21–#25, #17, #23** (vincentkoc/meiiie) — open community fixes awaiting review; the highest-leverage "contribution" is reviewing/merging these, not adding new ones.
5. **Issue #30** — performance ("100× faster"): AnTT's declaration-level cache is the relevant lever; a benchmark harness comparing cold/warm check times would serve both sides.

**Caveat:** the README's "not accepting contributions" banner means all of the above should be treated as *logged observations*, not action items. No PR, issue, or comment has been opened by this portal.

---

## 8. Verdict

`anthropics/rattle` is a genuine, technically deep, single-commit research release (3,016 stars in ~27 h) coupling a self-hosting verified Rust dialect (MIR-level proofs, backend refinement, AnTT-rechecked bootstrap) with a Cartesian cubical TT proof assistant (small kernel, tactics-as-terms, controlled unfolding, Mathlib-scale checking claims) and a dual Lean/AnTT formal x86-64 model that boots Linux and runs Doom. Its soundness ledger is unusually honest. **But:** nothing is built or tested in our artifacts, the Rattle compiler needs Bazel+4–6 h, AnTT disclaims maintenance, the hardware model is tested-not-proved, and the SOP-19 "hits" on our pillars are lexical coincidences awaiting Stage-B exact-operator audit. Treat it as a **reference architecture and potential second-opinion rechecker**, not as a drop-in upgrade for any of our seven pillars.
