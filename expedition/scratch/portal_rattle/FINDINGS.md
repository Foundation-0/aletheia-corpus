# P708 / LPI-138 — FINDINGS: `anthropics/rattle`

**Verdict:** Genuine, deep, single-commit research release (3,016 stars / 112 forks in ~27 h, Apache-2.0, Rust). A verified Rust dialect + cubical-TT proof assistant + formal x86-64 model. Treat as **reference architecture / potential second-opinion rechecker — NOT a drop-in upgrade** for any of our 7 pillars. Nothing is built or tested in our artifacts; SOP-19 "hits" are lexical, awaiting Stage-B exact-operator audit.

**Verbatim repo facts (gh, 2026-12-18):** created 2026-12-17T15:10:54Z; branch `main` only; **one commit** `3237c149` "Initial release" by Sujay Jayakar (`antsujay`, sole contributor; public repos: `jemacs` 0★, `tokio` fork 1★). 9 PRs (7 open: #27/#25/#23/#22/#21/#17/#3; 2 closed: #14/#12). ~15 open issues; genuine: #9 host.c concurrency, #18 floats project file (354 modules fail), #19 CRLF/.gitattributes, #20 help exit code, #30 "100× faster", #31 agent-proof harnesses; rest spam/meta. AnTT README: **"Research preview. Not maintained and not accepting contributions."**

**Build status (honest):** `build.log` = 3 "Compiling" lines only (antt-tactics/elab/cli) — build **in progress, never completed**; no `cargo test` output exists. `rattle/build/rattle` **absent** (needs Bazelisk — not installed — + 4–6 h / 32 GiB). `antt/target/release/` has only `libantt_core.rlib`, **no `antt` binary**. Fresh `cargo build` stalled on rustup nightly-2026-08-15 sync, killed at 25 s. Source volume (incl. third_party): Rust ~1.28M, `.rt` ~120k, Lean ~108k, `.antt` ~14.6k lines.

**Core primitives:**
- `rattle/`: `requires`/`ensures` contracts in AnTT; borrow-checker-discharged obligations; verified `unsafe`; proofs about **MIR** + backend **refinement theorem** to binary (no foreign code); front end trusted; self-hosting bootstrap (AnTT-written mini-compiler → real compiler → two byte-identical O3 builds); final executable **unverified**, backend proofs rechecked by AnTT alone; x86-64 Linux+AVX2 only; stack overflow still allowed.
- `antt/`: predicative **Cartesian cubical TT**; HITs + computational univalence; tactics-as-**terms** (`rw`/`simp`/`omega`), no mutable goal state; controlled unfolding; parallel declaration-level cache; claims Mathlib translation in ~6 min/16 cores (preliminary); small kernel + slow layer verified via Aeneas→Lean (proof unpublished); honest soundness ledger (21 cache-caused false statements, kernel counter-wrap ⊥, open items).
- `x86-model/`: dual **Lean+AnTT** x86-64 semantics (decoder/paging/interrupts/VMs, chip-deviation specializations, COVERAGE.md gaps); `x86-run` executes real binaries (boots Linux 5 min, Doom 15 min, CPython 17 min, Lean 50 min); `x86-demo` verified compiler with end-to-end proof; hardware conformance **tested, not proved** (CLAIM.md).
- `skills/`: agent SKILL.md loops for `.rt`/`.antt`; forbids contract-weakening/`proved = False` passes.

**SOP-19 interposition:** 2/7 pillars hit — architecture_silicon (score 3: "kernel", "cache", "paging") and verification_swarm (score 2: "audit", "cache"). Both are **lexical coincidences** (proof kernel ≠ GPU kernel); required action on both: AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION. 5 pillars (bio/S102, Bayt al-Hikma, SiliQuant/Weft, OptiFab, math0) score 0 — correct non-hits. RAG: 8 of our own tracks at EXACT_OPERATOR_VERIFIED (Lean 4.36.0 formalizations).

**Top synergies:** (1) AnTT `--no-cache` recheck as independent second opinion for Aletheia `audit-check`/`leanchecker` R4; (2) `x86-run` as execution oracle for HoloEmit **AVX-512 host** code; (3) Rattle contracts on one FWHT_256 SiliQuant kernel.
**Honest non-fits:** sm_86 PTX/GPU (x86-64 only model); S102/Bayt/OptiFab (zero overlap); verification ≠ quantization search; upstream contributions disclaimed by README.

**Top 3 falsifiable next experiments (kill gates):**
1. Translate track-S72b Lean formalization via `antt/mathlib` → `antt check --no-cache`. KILL if >5% declarations dropped, or >2× Lean check time, or unexplained refusal.
2. Run one S126 AVX-512 host wrapper under `x86-run`, diff vs native. KILL if any instruction in COVERAGE.md gaps, >1000× slowdown, or undocumented divergence. (PTX excluded a priori.)
3. Port FWHT_256 to `.rt` with transform-identity `ensures`. KILL if compiler unbuildable this session, or goals remain after 20 iterations without contract weakening (which the skill forbids).

**SOP-27 bedrock stop:** TCB shrinks but never reaches zero — rattle trusts its front end + ships unverified binary; AnTT trusts production Rust kernel; x86-model is tested-not-proved. Recursion terminates there.

**SOP-23 upstream opportunities (logged only, NO PR opened):** issue #9 repro, #18 one-line project-file fix, #19/#20 hygiene, review of open PRs #17/#21–#25, #30 benchmark harness.

**SHA-256:**
- REPORT.md: `55e76394aa8c4d2cd03db4f2e212fdd634e96b4718ad3f9978b1dd096975e65c`
- sop19_interpose.json: `34f0c33c0cb2b79a677b5fb2bf40f1b353d7bec3fcfe43c3f9fd394c2edf75eb`
- link_dag.json: `f90c5eb4beb4154a8c2f9487c72d8d7e46656b9b45003af9225b2f1500c21dee`
