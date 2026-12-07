# Portal Family P435 Excavation & Independent CPU Verification: Verified Machine Code, Lean-Faster-Than-Rust, Anti-Cryptoslop, Verina/Aqueduct & `lemma` Delta

- **Portal Family ID:** `P435` (`8` public portals + `12` depth-1/2 linked GitHub repos + `5` arXiv anchors)
- **Protocol Compliance:** `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22` (`U-1..U-5`), `SOP-23`; **STRICT CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, License Check First, Zero CAPTCHA Bypass**
- **Independent Verifier:** `$HOME/Projects/expedition/scratch/verify_fv_codegen_cluster.py` (`sha256:b83808cdecdc8bfa337c95a28bf3cb5acb9737e5f02aae982194fb34934baaaa`) — **`3x -I` bit-exact PASS** (`-I -B`, `-I -O -B`, `-I -B -W error`, stdout `sha256:f6010e007e5b863ffc4407783d864dd7f283eb88b6631d5659086b00d0a7b9f5`, canonical `payload_sha256:f4971d1358b30c363beb48938afeea87d453800cff0c0f2ec12c209b9d22683a`, `0` bare `assert`s, `10/10` domain-valid `R5` negative controls, live Pure-`Init` Lean `4.36.0` kernel replay)
- **Raw Extracts Directory:** `$HOME/Projects/expedition/scratch/fv_codegen_raw/` (`0` quarantined files)

---

## 1. Executive Synthesis & Novelty Ledger (`N0`/`N1`/`N2`)

All `8` portals converge on a single late-2026 systems paradigm — **proof-unlocked agentic optimization** — and expose the exact trust-boundary failures ("verification slop") that separate toy formal demos from production-grade machine-code verification:

1. **The "Lean Is Faster Than Rust" Reality Check (`N1` — Empirical Disambiguation):**
   - `kim-em/lean-zip` (`P2`) beats `miniz_oxide` on DEFLATE compression (`4.57s` vs `5.77s` at L6, `+30%`, `2.0x` at L9) **not** because Lean's RC runtime beats Rust/LLVM, but because (a) the `inflate_deflateRaw` round-trip proof unlocked autonomous AI hill-climbing and (b) `c/` contains **`496` LOC of unverified `@[extern]` C FFI** (`bytearray_wide_ffi.c`, `copy_within_ffi.c`, `extend_within_ffi.c`, `inflate_fast_ffi.c`) required to dodge Lean 4's **FBIP RC aliasing copy cliff** (`copySlice(src=a, dest=a)` inserts a protective `inc`, breaking `lean_is_exclusive` and causing an exact **`513/2 = 256.5x`** byte-copy blowup over `512` `16B` steps!).
   - Confirmed independently by `Aqueduct` (`P7`, `arXiv:2610.30188`: `92` proved native-Lean rewrites average **`0.235x`** of original C/C++/Go/Rust speed due to heap boxing + RC) AND `rust-djinn` (`P5`: `787 MiB/s` safe Rust `djinn-gzip`, `0 unsafe`, `0 C FFI`, `2.78x` faster than `lean-zip`'s `283 MiB/s` inflate and `1.20x` faster than hand-tuned C `libdeflate`'s `657 MiB/s`!).
   - **Operational Ruling for Our Stack:** Use Lean `4.36.0` as the **logical proof kernel & verified IR/code emitter** (`holoemit`, `pyca/verified-garbage`), never as an unverified runtime host for hot numerical inner loops.
2. **Six-Class Anti-Cryptoslop & Anti-Vacuity Attack Taxonomy (`N1` — Actionable Upgrades for `aletheia` & `HALO` Flagship #1):**
   - Excavating `pyca/verified-garbage` (`P6`), `mrosenberg/cryptoslop` (`P3`), `rust-djinn` (`P5`), `aqueduct.verina.io` (`P7`), and `Fortuna-laboratories/lemma` Issue #14 (`P8`) surfaces **six distinct failure modes** that slip past pure syntactic AST checks:
     - **`S1` Contradictory Arithmetic Hypotheses (`Ex Falso` Vacuity):** Live real-world catch in `pyca/verified-garbage` PR #6306 (`whole_mid` required `len < 512 /\ 1409 <= len` — proved vacuously until caught by an `omega` hypothesis-consistency checker!).
     - **`S2` Underspecified / Ambiguous Relational Specs:** `rust-djinn`'s `sort_broken` (missing permutation allows `[0,0,...]`) and `Aqueduct`'s cited LZO length-only fuzz spec & `39.5%` buggy LLM GPU kernels (`arXiv:2608.12700`), defeated by Djinn's formal **Unambiguity Constraint** ($\forall x, y_1, y_2.\; R(x,y_1) \wedge R(x,y_2) \implies y_1 = y_2$).
     - **`S3` Lean 4.36 `module`-Boundary Compiler-Override & Spec-Origin Smuggling:** `pyca/verified-garbage/lean/VerifiedGarbage/TCB/Audit.lean` enforces kernel-level `#assert_no_compiler_overrides` (`@[implemented_by]`, `@[extern]`, `@[export]`, `@[csimp]`, `@[init]`), `#assert_spec_origin`, `#assert_spec_apis` via persistent module audit records, plus `wychelean/AxiomCheck.lean`'s `NO AUDIT SURFACE` empty-module guard & unused-axiom audit.
     - **`S4` Autoformalization Drift & Structural-vs-Behavioral Spec Coupling:** `16.4%` miniF2F / `38.5%` ProofNet human errors, `9.8%` graduate autoformalization (`P7`), `arXiv:2610.08144` Navier–Stokes mismatch, and `kopis-rs`'s mandatory refactor from internal-struct theorems to public API behavioral theorems inside a human-locked `ForHumans/` directory (plus negative/mauled-input KATs).
     - **`S5` Front-End Lifter / Preprocessor TCB Divergence (`lemma` Issue #14 Delta Smoking Gun!):** Live `Fortuna-laboratories/lemma` Issue #14 confirms **5 Critical/High CUDA-lifter false positives** passing Bend `LEMMA_STRICT=1` yet producing silently wrong outputs on NVIDIA A100 NVRTC (`#pragma unroll /*` comment parity bypass; `uint -> int` signed wraparound & C `(-1) % 4 == -1` vs IR `3`; un-restored `frame.deltas` inside `branch()` causing `max_abs_divergence = 48.0` on a 9-line vanilla kernel; double side-effecting `__device__` calls on `_Split`; 4x `float4` pointer-offset duplication) plus a 6th `ResidentIndex` missing GPU bound check.
     - **`S6` Hardware Timing Side-Channels & Untyped Capability Tokens:** LLVM emits non-DOIT AVX2 instructions in `selkie`, `graviola`, and `libcrux` (`P3`); Rust crates never enable `DOITM`/`PSTATE.DIT`; and `verified-garbage` Issue #4656 catches `dit::public(Why::PublicKey)` passing file-family linting inside secret-scalar `x25519::exchange`, requiring Lean-spec-generated phantom capability types (`DitOn<'_>` vs `Dit<'_>`).
3. **Fiat-Crypto 2-Limb Carry-Chain Generalization for `DetReduce-Core` (`N1` — Exact Verified Bridge):**
   - `percisely.xyz/fiat-crypto` (`P4`, `1.48–3.42x` Rust over Fiat-Crypto C on Zen 4) + `mit-plv/fiat-crypto` limb-bound proofs map directly onto `silikernels`/`DetReduce-Core`'s `int64` `Q_safe = 62 - ceil(log2 N) - e_max`. Extending `DetReduce-Core` from 1-limb `int64` (`Q_safe = 28` at `N=2^20, |x|=2^13`) to a **Fiat-Crypto 2-limb 127-bit signed accumulator (`(hi: s64, lo: u64)` = PTX `add.cc.u64` + `addc.s64`)** recovers **all `24` lost fractional bits** (`Q = 52`, worst-case `86 < 127` bits) with **exact `0`-bit permutation & Split-K invariance**, proved constructively in Pure-`Init` Lean `4.36.0` (`[propext]` only, `0` `Classical.choice`!).

---

## 2. Complete 8-Portal Matrix & `Fortuna-laboratories/lemma` P419→P435 Delta (`SOP-9/10/18`)

| # | Portal / Primary Anchor | Toolchain & Verification Architecture | Headline Quantitative Claims | Primary TCB Gap / Anti-Slop Catch | Novelty Tag |
|---|---|---|---|---|---|
| **P1** | `tacitresearch.com/blog/proved-faster-machine-code/` (`2026-12-04`, YC) | **Binary-level Arm64 equivalence in Lean** (extended from DeepMind Signal model): $\forall s.\; s \Downarrow_O t_1 \Rightarrow \exists t_2.\; s \Downarrow_R t_2 \wedge t_1 \approx t_2$ via matching-point simulation (`entry`/`call`/`return`/`loop-head`) + speculative runtime fallback + Lean-proved CT checker + binary byte-patch loader. | **`1.33x` avg** whole-program on Graviton4 (`unzip` `1.61x`, `ICU` `1.28x`, `libsignal` `1.13x`); **`1.04–1.34x`** on 10 `s2n-bignum` routines (`1.05–1.06x` over AWS `_alt` on 5/10); schoolbook > Karatsuba on Graviton4; 43→5 insns CRC32x loop. | Single-threaded user-mode Arm64 only; no inter-procedural inlining; no vectorized read-ahead; signal red-zone rule argued not proved; CT checker excludes vector instructions & speculative execution. | `N0` (external anchor) / `N1` (bridge to `holoemit`) |
| **P2** | `kim-em.github.io/blog/2026-7-24-why-lean-is-faster-than-rust/` + `kim-em/lean-zip` (`Apache-2.0`, 161★, Lean `v4.35.0-rc2`) | **Native Lean 4 DEFLATE** with round-trip theorem `inflate (deflateRaw data level) maxOutputSize = .ok data`, autonomously hill-climbed by Claude/Codex agents. | Silesia 212 MB L6: **`4.57s` vs `5.77s` `miniz_oxide`** (`+30%`, smaller output `68,054,183` vs `68,112,144 B`); `+15%` & `-8.8%` size at fastest; **`2.0x`** at L9; inflate **`283 MiB/s`** (`1.45x` slower than `miniz_oxide`). | **`496` LOC unverified `@[extern]` C FFI** (`c/*.c`); higher RAM; `copy_within_ffi.c` exposes FBIP RC aliasing cliff (`src=dest=a` -> protective `inc` -> $O(n^2)$ copies!); open PR #2907 removing `bv_decide`. | `N1` (RC cliff exact model `513/2`) |
| **P3** | `mrosenberg.pub/blog/cryptoslop/` (`2026-10-20`) + `rozbb/kopis-rs` + `rozbb/wychelean` (`Apache-2.0 OR MIT`, Lean `v4.35.0`/`v4.36.0`) | **Kopis PQC KEM (`eprint 2026/2268`, C2SP PR #368):** Hand-written Markdown + Lean spec (`209` LoC) $\leftrightarrow$ LLM-optimized Rust (NTT + AVX2 + NEON) via **Aeneas**; human-locked `lean/ForHumans/` (`TopLevelTheorems*.lean`, `AxiomCheck.lean`); Valgrind taint + `ct-check/scan-instrs.py` DOIT/DIT allowlist. | Serial + AVX2 + NEON verified panic-free (`x ⦃ p ⦄`) behavioral theorems (`18` total / `9` unique across `k512/k768/k1024`); 20+ min GitHub CI proof replay; non-DOIT AVX2 insns exposed in `selkie`, `graviola`, `libcrux`. | **`~300` hand-modeled SIMD/crate axioms** (audit bottleneck); pretraining contamination on Saber KAT test; original KATs missed mauled ciphertexts; Rust crates never toggle `DOITM`/`PSTATE.DIT`. | `N0` (external anchor) / `N1` (anti-slop taxonomy) |
| **P4** | `percisely.xyz/fiat-crypto` + `mit-plv/fiat-crypto` (`Apache-2.0 OR BSD-1 OR MIT`, 855★) + `AeneasVerif/aeneas` (`Apache-2.0`, 1,345★) | **LLM-synthesized Rust proved against Fiat-Crypto spec via Aeneas in Rocq** (`Theorem inverse_correct`, `fe_eval` over 4×64-bit limbs, `513 <= fuel`, `0 <= fe_eval out < p`, `a*out ≡ 1 (mod p)`). | **`1.48–3.42x` speedup** over Fiat-Crypto C across **21 inversion interfaces** on AMD EPYC 9V74 (Zen 4) (`P-224/P-256/P-384/25519/secp256k1/SM2`, 32/64-bit limbs; **`1.53x`** on P-256 4×64-bit inverse; 61k inv / 20.5M mul trials). | Fuel-bounded termination (`513 <= fuel`); Rust/LLVM constant-timeness not proved inside Rocq/Aeneas; hosted code zip has no explicit SPDX on landing page (not unpacked — verified purely from Fiat-Crypto spec & Rocq theorem). | `N1` (`DetReduce` 2-limb isomorphism) |
| **P5** | `henniger.dev/post/djinn/` + `shenniger/rust-djinn` (`MIT`, 30★) + `arXiv:2609.23954` (*Djinnlang*) | **`djinn!` relational constraint macro embedded in Rust**; `cargo djinn implement/optimize` with **`jail.rs`** airlock, Lean/Aeneas OR Verus (`--backend verus`), and mandatory **Unambiguity Constraint** ($\forall x y_1 y_2, R(x,y_1)\wedge R(x,y_2)\Rightarrow y_1=y_2$) + LSP smoke-counterexample linter. | **`djinn-gzip` inflate `787 MiB/s`** (safe Rust, `0 unsafe`, `0 C FFI`, `277` spec LoC -> `845` Rust + `8,861` Lean LoC over 100 hill-climb rounds), beating `libdeflate` (`657`), `zune_inflate` (`652`), `zlib-rs` (`594`), `miniz_oxide` (`445`), `lean-zip` (`283`). | Footnote 9 admits custom (potentially buggy) Rust-constraint-to-Lean translator instead of Aeneas; benchmark is in-memory non-streaming with CRC-32 disabled; `#[weakly_specified]` escape requires human review. | `N0` (external anchor) / `N1` (`aletheia` unambiguity gate) |
| **P6** | `verified-garbage.dev/posts/announcing-verified-garbage/` (`2026-11-28`) + `pyca/verified-garbage` (`Apache-2.0 OR BSD`, 61★, Lean `v4.36.0`) | **Lean-embedded structured assembly + ISA models for 6 ISAs** (`x86`, `x86-64`, `ARMv7`, `ARM64`, `PPC64LE`, `RISCV64`) emitted as Rust naked functions + CPU feature dispatchers; full `pyca/cryptography` suite + `rustls-verified-garbage`; `TCB/Audit.lean` (`#assert_no_compiler_overrides`, `#assert_spec_origin`, `#assert_spec_apis`). | Competitive/faster vs OpenSSL `4.1.0` & AWS-LC `5.12.0` across ML-KEM, ML-DSA, ECDH, ECDSA, RSA, AES-128-GCM, ChaCha20Poly1305, SHA256, HMAC, rustls TLS 1.3 (Ryzen 9 9950X & M1 Max); `7,059+` repo PRs/issues in active flight. | **LLM-authored specs & ISA models** (Open Issue #4817 -> `wychelean`, #6766 -> Sail); **PR #6306 caught live `whole_mid` `len<512 /\ 1409<=len` vacuous proof!**; **Issue #4656 caught `Why::PublicKey` usable on secret `x25519::exchange`**; pretty-printer TCB golden-tested. | `N1` (4 concrete `aletheia` kernel gates) |
| **P7** | `aqueduct.verina.io/` (`2026-10-20`, UC Berkeley & AWS) + `arXiv:2610.30188` + `sunblaze-ucb/verina` (`Apache-2.0`, 93★) | **Agentic Verified Optimization** ($\min_{f',\pi} t_B(f')$ s.t. $\pi : f = f'$ in Lean 4, zero separate spec!) + **Aqueduct** multi-strategy differential-testing C/C++/Go/Rust→Lean migration controller. | Verina: **`156/189`** faster proved rewrites (**`1.85x` geomean**, `38` $>2\times$, up to `128,292x`, LIS `4,468x`). Aqueduct: `40` ProgramBench apps (`87.68%` hidden tests vs `68.17%`); 17 apps / `92` rewrites -> `47/51` scenarios faster (`1.864x` fn vs `1.120x` app; **`0.235x` vs native**, `15/92` faster than native, Cheat `20.36x` vs Go). | Differential-tested migration port is **not** proved equivalent to original C/Go/Rust (only $f' = f_{\text{migrated}}$ is proved); Amdahl I/O & native RC overhead (`0.235x`); exposes `16.4%` miniF2F / `38.5%` ProofNet spec errors & `39.5%` GPU kernel bugs (`2608.12700`). | `N0` (external anchor) / `N1` (Amdahl & contract-12 bridge) |
| **P8** | `github.com/Fortuna-laboratories/lemma` (`Apache-2.0`, **P419→P435 Delta!**) | **Python ML $\to$ LLM CUDA $\to$ Clang/Python lifter $\to$ De Bruijn DAG IR (`Kernel.bend`) $\to$ BendTT translation validation** over abstract commutative ring $\mathbb{R}$. | **P419 (`3addd82`) $\to$ P435 (`90040a6`) Delta:** `5 -> 44★`, `0 -> 4` forks, `26 -> 28` branches, `11 -> 13` PRs, `0 -> 2` open issues. PR #12 merged (`lemma spec|verify|prover|rules|guide` CLI); Open PR #13 fixes `8/11` `xfail` false negatives (pure Tier 1). | **SMOKING-GUN DELTA (Issue #14, `danialhasan`):** **5 live CUDA-lifter TCB false positives** passing Bend `LEMMA_STRICT=1` yet failing on A100 NVRTC (`max_abs_divergence` up to `48.0` & OOB reads) + 6th `ResidentIndex` unchecked GPU bound; **CI `Tier 1 Verifier` STILL failing** (`run #47394359642`); $\mathbb{R}$ vs FP32 hole remains open. | `N1` (confirmed P419 prediction + 5 exact reproducers) |

### 2.1 Detailed `Fortuna-laboratories/lemma` Delta Audit (`3addd82` [P419] $\to$ `90040a6` [P435])

1. **Merged PR #12 (`2026-12-04T18:25Z`, `+734/-52`, `13` files):** Exposes `lemma spec`, `lemma verify`, `lemma prover init|diff`, `lemma rules`, `lemma guide` so any coding agent can invoke Lemma's verifier directly without `pi`. Unifies verification through `verify.prove_text` and removes `agent_workspace._latency` from `pi` (closing a timing-measurement coupling).
2. **Open PR #13 (`danialhasan`, Tier 1 only):** Extends `lemma/autoprove.py` and `lemma/bend/Lemmas.bend` (`+132` lines) to resolve **`8/11`** `xfail(strict=True)` false negatives (`test_sums_and_maxima` `2/2`, `test_carried_prefix` `1/1`, `test_astra_cumsum` `5/8`: `call5, call6, call14, call16, call19`). Proves that the remaining `3/11` (`call9, call13, call23`) are **independent of current Tier-2 axioms** because `lemma/prove.py` omits quotient-composition `io(0n, io(0n, x, b), a) == io(0n, x, a * b)`.
3. **Open Issue #14 (`danialhasan`, Tier 2 TCB Soundness Audit — Live A100 NVRTC + Bend `2.0.40` `LEMMA_STRICT=1`):**
   - **Bug 1 (Critical — Total TCB Bypass, `lemma/clang.py:262-267`):** `without_compiler_hints` blanks entire `#pragma unroll /*` lines, deleting `/*` for `libclang` while NVRTC compiles the unmodified source — flipping comment parity so arbitrary GPU code runs under a benign proof (`[1.5..4.5]` proved vs `[0.0..0.0]` on A100).
   - **Bugs 2A/2B/2C (Critical — Unsigned/Signed Wraparound & Negative OOB, `lemma/kernels.py:647,1150,1906,2012-2014`):** Unchecked `uint > INT_MAX` wraps silently to negative `int`; C/CUDA signed modulo `(-1) % 4 == -1` causes an OOB read `x[-1]` while Bend's Euclidean IR proves in-bounds `x[3]`.
   - **Bug 3 (Critical — 9-Line Vanilla CUDA Frame Clobber, `lemma/kernels.py:1394-1432,1766-1782`):** `branch()` and `domain_loop()` fail to snapshot/restore enclosing reduction `frame.deltas` / `frame.adds` when `narrowed(v)` calls `substitute` — an `if (t < 1)` inside a sum loop rewrites earlier summands from `t` to `0`, proving `[10, 10, 10, 10]` while A100 outputs `[10, 26, 42, 58]` (`max_abs_divergence = 48.0`).
   - **Bug 4 (High — Double Side Effect on `_Split`, `lemma/kernels.py:1150,1176-1178,1741-1745`):** `branch()` and `loop()` omit `store()`'s `not self._calls_in(...)` guard before splitting, double-evaluating mutating `__device__` calls (proved `[2..16]` vs A100 `[1..8]`).
   - **Bug 5 (High — 4x `float4` Pointer-Offset Duplication, `lemma/clang.py:513-520`):** Splices pointer-offset AST into `.x/.y/.z/.w`, evaluating side-effecting `__device__` call 4 times (proved `15.0` vs A100 `6.0`).
   - **Bug 6 (Medium — Runtime TCB, `lemma/gpu.py:346-348,456`):** `GpuProgram.resident()` skips `_upload()` bound checks on `ResidentIndex` tensors, violating Bend's `lt_<idx>` axiom at runtime.
4. **Unfixed CI & Unmerged Goldmine Branches:** `Tier 1 Verifier` STILL failed on `23c5ca7` (`run #47394359642`), and new branch `codex/verified-python-frontend` joined `codex/verified-cuda-frontend` & `codex/verified-dense-block` (plus `kv-cache`, `qwen-inference`) still unmerged off `main`.

---

## 3. Complete Link DAG (`depth 0 -> 1 -> 2`, Cycle-Safe) & License-First Quarantine Table

```mermaid
flowchart LR
  P1["P1: Tacit Research (Arm64 Lean Equiv)"] --> R_S2N["awslabs/s2n-bignum (Apache-2.0/ISC/MIT-0)"]
  P1 --> A_AE["arXiv:2506.13131 AlphaEvolve & 2505.11480 SuperCoder"]
  P2["P2: kim-em (Lean > Rust)"] --> R_LZ["kim-em/lean-zip (Apache-2.0, 161★)"]
  P3["P3: mrosenberg (Cryptoslop)"] --> R_KOP["rozbb/kopis-rs (Apache-2.0/MIT)"]
  P3 --> R_WYC["rozbb/wychelean (Apache-2.0/MIT)"]
  P3 --> R_KSM["rozbb/kopis-rs-smallcode (Apache-2.0/MIT)"]
  P3 --> R_AEN["AeneasVerif/aeneas (Apache-2.0, 1345★)"]
  P3 --> R_S2N
  P3 --> Q_JADE["QUARANTINED: formosa-crypto/libjade (license: null)"]
  P4["P4: Percisely (Faster Fiat-Crypto)"] --> R_FC["mit-plv/fiat-crypto (Apache-2.0/BSD-1/MIT, 855★)"]
  P4 --> R_AEN
  P4 --> P3
  P4 --> P5["P5: henniger (rust-djinn)"]
  P5 --> R_DJ["shenniger/rust-djinn (MIT, 30★)"]
  P5 --> R_AEN
  P5 --> P2
  P5 --> A_DJ["arXiv:2609.23954 Djinnlang"]
  P6["P6: verified-garbage.dev"] --> R_VG["pyca/verified-garbage (Apache-2.0/BSD, 61★)"]
  R_VG -. "Issue #4817" .-> R_WYC
  P6 --> R_S2N
  P7["P7: aqueduct.verina.io"] --> R_VER["sunblaze-ucb/verina (Apache-2.0, 93★)"]
  P7 --> A_AQ["arXiv:2610.30188 Aqueduct"]
  P7 --> A_GPU["arXiv:2608.12700 12-Gate GPU Verifier"]
  P7 --> A_NS["arXiv:2610.08144 Navier-Stokes Autoformalization"]
  P7 --> R_AEN
  P8["P8: Fortuna-laboratories/lemma (Apache-2.0, 44★)"] --> B_VER["codex/verified-{cuda,python,dense-block}"]
```

### 3.1 License-First Verification Table (`12` Public GitHub Repositories)

| Repository | Visibility | GitHub API SPDX | Verified License File(s) | Stars | Quarantine Status |
|---|---|---|---|---:|---|
| `kim-em/lean-zip` | `PUBLIC` | `Apache-2.0` | `LICENSE` (`Apache-2.0`) | `161` | **CLEARED** |
| `rozbb/kopis-rs` | `PUBLIC` | `NOASSERTION` | `LICENSE-APACHE`, `LICENSE-MIT`, `LICENSE-3RD-PARTY.txt` (MIT) | `5` | **CLEARED (Dual MIT/Apache-2.0)** |
| `rozbb/wychelean` | `PUBLIC` | `NOASSERTION` | `LICENSE-APACHE`, `LICENSE-MIT` | `6` | **CLEARED (Dual MIT/Apache-2.0)** |
| `rozbb/kopis-rs-smallcode` | `PUBLIC` | `NOASSERTION` | `LICENSE-APACHE`, `LICENSE-MIT` | `0` | **CLEARED (Dual MIT/Apache-2.0)** |
| `shenniger/rust-djinn` | `PUBLIC` | `MIT` | `LICENSE.txt` (`MIT`) | `30` | **CLEARED** |
| `pyca/verified-garbage` | `PUBLIC` | `NOASSERTION` | `LICENSE`, `LICENSE.APACHE`, `LICENSE.BSD` (`Apache-2.0 OR BSD`) | `61` | **CLEARED (Dual Apache-2.0/BSD)** |
| `mit-plv/fiat-crypto` | `PUBLIC` | `NOASSERTION` | `LICENSE-APACHE`, `LICENSE-BSD-1`, `LICENSE-MIT` | `855` | **CLEARED (Tri Apache-2.0/BSD-1/MIT)** |
| `AeneasVerif/aeneas` | `PUBLIC` | `Apache-2.0` | `LICENSE` (`Apache-2.0`) | `1,345` | **CLEARED** |
| `awslabs/s2n-bignum` | `PUBLIC` | `NOASSERTION` | `LICENSE` (`Apache-2.0 OR ISC OR MIT-0`) | `250` | **CLEARED (Tri Apache-2.0/ISC/MIT-0)** |
| `sunblaze-ucb/verina` | `PUBLIC` | `Apache-2.0` | `LICENSE` (`Apache-2.0`) | `93` | **CLEARED** |
| `Fortuna-laboratories/lemma` | `PUBLIC` | `Apache-2.0` | `LICENSE` (`Apache-2.0`) | `44` | **CLEARED** |
| **`formosa-crypto/libjade`** | `PUBLIC` | **`null`** | *Not inspected (quarantined before read)* | `0` | **STRICT ZERO-COPY QUARANTINE (`0` local files)** |

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19` / `Law 5` / `SOP-16`)

Executed via `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Verified Machine Code Lean Faster Than Rust Cryptoslop Verina Lemma" --text "<domain-stripped primitives>" --json` (`schema: aletheia.turn0_interpose.v1`, `pillars_hit: 4/7`, `rag_available: True`, raw receipt saved to `fv_codegen_raw/interpose_p435.json`).

| Pillar (7-Pillar Matrix) | Interpose Status | Top Matched Archive Nodes / RAG Anchors | Law-5 Structural Verdict |
|---|---|---|---|
| **1. Silicon & Compilers (`silikernels` / `holoemit` / `SiliQwen-4`)** | **HIT** | `track-s126-holoemit-lean436-ptx-avx512`, `track-s101-bend2-ptx-loom-compiler-tomography`, `track-s186b-silqing-v2-1` (`ppr=4347/1e6`) | **ADMIT (Bridge A):** Exact operator commutation across verified ISA lowering (`holoemit` / `verified-garbage`), matching-point simulation (`Tacit`), and carry-bounded fixed-point accumulation (`Fiat-Crypto` $\leftrightarrow$ `DetReduce-Core` `Q_safe`). |
| **2. Formal Verification & Trust Core (`aletheia` / `HALO` / `math0`)** | **HIT** | `track-s168-aletheia-velocity-engine`, `track-s135-pcworm-lean-and-memory-audit` (`ppr=2447/1e6`), `track-s160-wave21-exact-operators` | **ADMIT (Bridge B):** Direct upgrade to `aletheia` Lean/anti-vacuity gates (`S1` `omega` hyp contradiction, `S2` Djinn unambiguity, `S3` kernel audit records, `S6` typed capabilities) and `HALO` Flagship #1 `Proof-Carrying Loom`. |
| **3. Exact Algebraic & Quantization Geometry (`siliquant` / `holosphere`)** | **HIT** | `track-s72b-two-level-saddle-point-lean4` (`ppr=8663/250000`), `track-s77-mellin-glu-wsp-quantization-tomography`, `Moissanite-Labs/holosphere` | **PARTIAL ADMIT (Bounded-Arithmetic Only):** Fiat-Crypto multi-limb range bounds transfer to `DetReduce-Core` `NVFP4`/`int64`/`int128` accumulation; cryptographic constant-time proofs do **not** replace quantization distortion metrics. |
| **4. Mathematical Optimization & Compilers (`point-charges` / `Farkas`)** | **HIT** | `track-s204-gemma4-farkas`, `track-s21h-point-charges-lean-compiler` | **PARTIAL ADMIT (LP/FM Feasibility):** Exact rational Fourier-Motzkin / Farkas infeasibility certificates directly mechanize `S1` arithmetic hypothesis contradiction checking (`Ax <= b` unsat $\iff \exists y \ge 0, y^\top A = 0, y^\top b < 0$!). |
| **5. Historical Heritage (`Foundation-0/bayt-al-hikma`, `SOP-16`)** | **RAG HIT** (`ppr=591/200000`, `rrf=4/41`) | `repo:Foundation-0/bayt-al-hikma` | **CONSTRUCTIVE OPERATOR LINEAGE ONLY (`Law 5` Guard):** Al-Kashi's exact multi-radix carry-propagation bounds (base-$60$ / mixed-radix limb arithmetic with explicit truncation intervals) and Al-Khwarizmi's canonical normal-form reductions share the exact *bounded-radix normal-form* primitive with Fiat-Crypto & `DetReduce` `Q_safe`. **Explicit Obstruction:** Historical manuscripts contain zero machine-checked type theory, GPU SIMT semantics, or timing side-channel models — zero anachronistic overclaim. |
| **6. Biological & Connectome (`S102` MaleCNS / `S20c`)** | **NO HIT (`0`)** | *None* | **`NO_FORCED_BRIDGE` (`DISJOINT_DOMAIN`):** Zero shared state, ISA, or formal semantics with Drosophila connectome or biosignal probes. |
| **7. Physical & Manufacturing (`OptiFab` / `aska-physical`)** | **NO HIT (`0`)** | `track-s99-optifab-5org-convergence` (meta-trust boundary only) | **`NO_FORCED_BRIDGE` (`LEXICAL_ONLY`):** Structural truss/HVAC mechanics do not share machine-code semantics (only generic `aletheia` audit receipts overlap). |

---

## 5. Exact-Operator Bridges Into Our Stack (`Laws 2, 2b, 3, 4, 5`)

### 5.1 Bridge A — `holoemit` + `silikernels` `DetReduce-Core` + `SiliQwen-4` PTX

1. **Fiat-Crypto Multi-Limb Carry-Chain $\to$ `DetReduce-Core` 2-Limb 127-Bit Signed Accumulator (`$HOME/Projects/expedition/scratch/probe_detreduce_gate0.py:213-225`):**
   - Today `DetReduce-Core` defeats `Detonator 3` (`Q=30, N=2^20, |x|=2^13 => 2^63` signed `int64` wraparound) via adaptive `Q_safe = 62 - ceil(log2 N) - e_max`. At `N=2^20, |x|=2^13`, `Q_safe` drops to `28`, sacrificing `24` bits of low-order fractional precision relative to `Q=52`!
   - Importing Fiat-Crypto's exact carry-chain limb invariant (`P4`) upgrades the reduction accumulator to a **2-limb signed 127-bit integer `(hi: int64, lo: uint64)`** (`val = hi * 2^64 + lo`, lowered to **2 PTX instructions**: `add.cc.u64` + `addc.s64`). At `N=2^20, |x|=2^13, Q=52`, worst-case magnitude is **`86` bits `<< 127` bits**, recovering **all `24` precision bits** while preserving **exact `0`-ULP Split-K & permutation associativity** (verified in Oracle A & proved in Pure-`Init` Lean `4.36.0` Oracle D with `[propext]` only!).
2. **Tacit Matching-Point Simulation + Speculative Runtime Fallback (`P1`) + `pyca/verified-garbage` Lean-Embedded Emitter (`P6`) $\to$ `holoemit` (`$HOME/Projects/holoemit/lean/HoloEmit/`):**
   - `holoemit` already proves `24` zero-spill Pure-`Init` theorems for `sm_86` PTX (`lop3`, `popc`, `A_16` SECDED, `0 B` spills) with `[propext, Quot.sound]`, sharing the **exact Lean-emitter architecture** of `pyca/verified-garbage` (and avoiding `lemma`'s catastrophic untrusted Clang/Python CUDA-lifter TCB!).
   - **Concrete Upgrades for `holoemit` / `SiliQwen-4` PTX:**
     - Add Tacit's **speculative-guard + slow-path fallback pattern** to `HoloEmit/IR.lean` & `EmitPTX.lean` (e.g., hold hot scale/pointer in PTX register, validate invariance off critical path, branch to fallback on anomaly) with matching-point loop-head simulation invariants.
     - Add `pyca/verified-garbage`'s **`#assert_no_compiler_overrides`** and **`#assert_spec_origin`** to `holoemit/lean/AxiomAudit.lean` so `holoemit-dump` (which compiles Lean to print PTX/AVX-512!) is kernel-guaranteed free of `@[implemented_by]`/`@[csimp]`/`@[extern]` divergence between proved IR semantics and emitted text!
     - Benchmark **plain schoolbook schedules against algebraic cleverness** on target `sm_86`/`sm_90`/`sm_100` hardware (mirroring Tacit's Graviton4 schoolbook > Karatsuba finding) and enforce `arXiv:2608.12700`'s **12 tolerance-free GPU kernel contract gates** on every `SiliQwen-4` / `silikernels` candidate.
   - **Explicit `Law 5` Obstruction:** Do **not** import Tacit's Arm64 model or `lemma`'s untrusted Clang/Python CUDA lifter directly into `holoemit`; Tacit is single-threaded user-mode Arm64 (no SIMT warp/shared-memory/barrier semantics), and `lemma` Issue #14 proves heuristic CUDA lifting has fatal comment-parity, wraparound, and frame-mutation soundness holes.
3. **Lean 4 FBIP Exclusivity Discipline (`P2` `lean-zip` + `P5` `rust-djinn` + `P7` `Aqueduct`):**
   - For any Lean-executed compiler/verifier pass (e.g. `holoemit-dump` or `aletheia` Lean tools), audit owned-vs-borrowed `ByteArray`/`Array` aliasing so self-operations never trigger protective `inc` (`rc: 1 -> 2`) and quadratic copy cliffs (`513/2` blowup). For production runtime kernels, follow `rust-djinn` (verify safe Rust via Aeneas/Verus) or `holoemit`/`verified-garbage` (emit verified PTX/ASM from Lean).

### 5.2 Bridge B — `aletheia` Anti-Vacuity / `cite-audit` + `HALO` Flagship #1 `Proof-Carrying Loom`

Comparing the 6-class slop taxonomy (`S1..S6`) directly against `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/{lean_r13b.py,audit_check.py,law2b_rescue_guard.py,sop12_guard.py}`, `math0` (`127/127 []`), `P433` (`(3:Nat)=3` syntactic ground-equality vacuity catch), and `HALO` Flagship #1 (`Proof-Carrying Loom`: `pure_init_purifier_v2.py`, `loom_gate_v2.py`, `oracle_lock_fs.py`):

| New Concrete Anti-Slop Gate | Source Portal Anchor | Exact Gap Closed in `aletheia` / `HALO` | Implementation Footprint & Target File |
|---|---|---|---|
| **G1. `LEAN4_HYP_CONTRADICTION` (Semantic `omega`/FM Hypothesis Consistency)** | `pyca/verified-garbage` PR #6306 (`whole_mid`: `len<512 /\ 1409<=len`) | `aletheia` `Law 2b` & `HALO` `_check_vacuous_proposition` catch syntactic tautologies (`True`, `P->P`, `(3:Nat)=3`, `x=x`) but **miss contradictory arithmetic preconditions** (`Ex Falso` vacuity)! | Run a Lean `4.36.0` meta-pass invoking `omega` on every theorem's hypotheses (incl. `private`) + exact rational FM/Farkas check in `aletheia/lean_r13b.py` & `loom_gate_v2.py`; require constructive `NonVacuity` witness `∃ args, Hyps args`. |
| **G2. `SPEC_UNAMBIGUITY` (Djinn Relational Determinism Obligation)** | `shenniger/rust-djinn` (`arXiv:2609.23954`, `sort_broken`) + `aqueduct` (`LZO` len-only) | `aletheia` & `HALO` check theorem well-formedness & single-decl purity, **not whether a relational spec pins down a unique output** (preventing reward-hack trivial implementations!). | Require $\forall x y_1 y_2, R(x,y_1) \wedge R(x,y_2) \to y_1 = y_2$ (or executable reference equality $f' = f$ per Aqueduct/Tacit) unless explicitly annotated `#[weakly_specified]` (which auto-flags human review!). |
| **G3. `LEAN4_KERNEL_AUDIT_RECORDS` (`#assert_no_compiler_overrides` + `#assert_spec_origin` + `NO_AUDIT_SURFACE`)** | `pyca/verified-garbage` `TCB/Audit.lean` + `rozbb/wychelean` `AxiomCheck.lean` | `aletheia/audit_check.py:956` scans `.lean` source text syntactically for `@[implemented_by/extern/csimp/init]`, **but does not check compiled Lean `Environment` audit records across `4.36` `module` boundaries, namespace-spoofed `Spec.*` declarations, empty audit surfaces, or unused audited axioms!** | Add a 60-LOC Lean `4.36.0` audit command executed in `--live-lean` (`aletheia/lean_r13b.py` + `holoemit/lean/AxiomAudit.lean` + `HALO` `baseten_sandbox_oracle_v2.py`) failing closed on `decls.isEmpty`, `Spec.*` outside `Spec/`, compiler overrides, or unexpected/unused axioms. |
| **G4. `FOR_HUMANS_SPEC_JAIL` + Behavioral API & Negative-Vector KATs** | `mrosenberg/cryptoslop` (`lean/ForHumans/`) + `rust-djinn` (`jail.rs`) | Prevents LLM agents from mutating specs/theorems during hill-climbing and prevents internal-struct theorem overfitting & pretraining-contaminated positive-only KATs. | Enforce `jail.rs`-style read-only spec/theorem airlock in `HALO` `oracle_lock_fs.py` (`ForHumans/` diff-lock in CI), require public API behavioral composition theorems, and mandate adversarial negative KATs (mauled inputs, NaN/Inf, OOB shapes). |
| **G5. `LIFTER_PARITY_FUZZ` + `CONTRACT_12_TOLERANCE_FREE`** | `lemma` Issue #14 (5 bugs) + `arXiv:2608.12700` (`39.5%` GPU failures) | Guards any future `holoemit` IR lifter or `HALO`/`silikernels` Triton/CUDA kernel gate against preprocessor comment-parity flips, `uint->int` wraparound, side-effect duplication, and loose-tolerance NaN/shape/FP16-acc cheating. | Ban regex comment/pragma blanking on TCB paths; integrate Shah & Shrestha's 12 tolerance-free adversarial gates into `silikernels` & `HALO` `opt-*` kernel benchmarks. |
| **G6. `TYPED_CAPABILITY_TOKEN` + `BINARY_ISA_ALLOWLIST`** | `verified-garbage` Issue #4656 (`DitOn` vs `Dit`) + `kopis-rs` `scan-instrs.py` | Prevents string/family-based lint bypasses (passing public token into secret op) and LLVM emitting forbidden/non-CT/spill instructions silently. | Generate phantom Rust/C++ capability types (`DitOn`, `DetAccumMode`) directly from verified Lean `Api` specs, backed by automated binary disassembly allowlists (`ptxas`/`cuobjdump`/`objdump` DOIT check). |

---

## 6. Independent `$0` CPU Verification Receipt (`verify_fv_codegen_cluster.py`)

Executed strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, pure Python 3 stdlib + live local Lean `4.36.0`) across all 3 isolated `-I` modes:

- **3× `-I` Bit-Exact Parity (`PASS`):**
  - `python3 -I -B verify_fv_codegen_cluster.py --test`: `f6010e007e5b863ffc4407783d864dd7f283eb88b6631d5659086b00d0a7b9f5`
  - `python3 -I -O -B verify_fv_codegen_cluster.py --test`: `f6010e007e5b863ffc4407783d864dd7f283eb88b6631d5659086b00d0a7b9f5`
  - `python3 -I -B -W error verify_fv_codegen_cluster.py --test`: `f6010e007e5b863ffc4407783d864dd7f283eb88b6631d5659086b00d0a7b9f5`
  - Canonical `payload_sha256`: `f4971d1358b30c363beb48938afeea87d453800cff0c0f2ec12c209b9d22683a`
- **Oracle Results Summary:**
  - **Oracle A (`Fiat-Crypto` & `DetReduce-Core`):** `32/32` P-256 4×64-bit modular inversions exact; `32/32` Curve25519 5×51-bit carry-chain multiplications & inversions exact (`max_intermediate_bits = 109 <= 112 < 128`); `Detonator 3` (`Q=30, N=2^20, |x|=2^13`) `int64` overflow reproduced; `Q_safe(2^20, 2^13) = 28`; **2-limb 127-bit signed accumulator** (`add.cc.u64 + addc.s64`) retains full `Q=52` (`86 < 127` bits, **`+24` precision bits recovered**) with `0`-bit drift across `6` Split-K configurations + `20` random permutations (`26/26` exact checks).
  - **Oracle B (6-Class Anti-Cryptoslop Suite):** Exact rational Fourier-Motzkin catches `whole_mid` (`len<=511 /\ len>=1409`) and 2-var contradiction (`x+y<=10 /\ x>=7 /\ y>=4`); exhaustive finite-domain Djinn unambiguity catches `sort_broken` (`input=[0] -> [0]` vs `[1]`) and `LZO` len-only while certifying complete `sort` across all `40` domain inputs; reproduces `lemma` Issue #14 Bug 3 exact GPU-vs-lifted divergence (`48`: `[10,26,42,58]` vs `[10,10,10,10]`) and Bug 2C C-vs-IR modulo mismatch (`-1` vs `3`).
  - **Oracle C (`Lean 4` FBIP RC Aliasing Cliff):** Exact `2,101,248 B` aliased `copySlice` vs `8,192 B` exclusive `copyWithin` over `512` steps of `16 B` = exact rational **`513/2` (`256.5x`)** copy blowup.
  - **Oracle D (Live Pure-`Init` Lean `4.36.0` Kernel Replay, `0` Mathlib, `0` `sorry`, `0` `Classical.choice`, `0` `bv_decide`):**
    - `detreduce_qsafe_nonoverflow`: **`[]`** (zero axioms!)
    - `two_limb_u64_carry_exact`: **`[propext]`** (zero `Classical.choice`! Live catch during verification: `Nat.div_add_mod` introduced `Classical.choice`, eliminated by modeling hardware carry bit directly!)
    - `whole_mid_hyp_contradiction`: **`[propext, Quot.sound]`** (live kernel `omega` contradiction catch!)
    - `djinn_max_unambiguous`: **`[propext, Quot.sound]`** (live kernel Djinn unambiguity proof!)
  - **Oracle E & `R5` Negative Controls:** `12/12` public repos audited (`11` permissive/dual, `1` `license: null` quarantined `formosa-crypto/libjade` with `0` local files); `lemma` delta verified (`5->44★`, `26->28` branches, `11->13` PRs); **`10/10` domain-valid `R5` negative controls** caught with exact named error codes.

---

## 7. Recursive Forward Unlocks (`SOP-22` `U-1..U-5`, $\mathbb{Q}$ Smith `EV/cost`)

| Unlock | Class | Concrete Technical Target | Stage-1 Kill Gate (`$0` CPU) | Exact $\mathbb{Q}$ Smith Priority (`EV/cost`) |
|---|---|---|---|---|
| **U-1** | Compositional (`holoemit` $\otimes$ `Fiat-Crypto` $\otimes$ `DetReduce`) | Add verified 2-limb 127-bit signed fixed-point reduction (`add.cc.u64` + `addc.s64`) to `holoemit/lean/HoloEmit/EmitPTX.lean` (`+24` fractional bits at `N=2^20`, `0 B` spills, `0` `Classical.choice`). | **KILL** if `ptxas -arch=sm_86 -v` reports `> 0 B` spill or any non-associative bit drift across 20 permutations. | `9/2` (`EV=9, cost=2` — **Rank #1**) |
| **U-2** | Parameter-Free (`aletheia` $\otimes$ `verified-garbage` $\otimes$ `wychelean`) | Ship Gates `G1` (`omega` hyp-contradiction) + `G3` (`#assert_no_compiler_overrides`, `#assert_spec_origin`, `NO_AUDIT_SURFACE`) into `aletheia/lean_r13b.py` and `HALO` `loom_gate_v2.py` with zero tunable thresholds. | **KILL** if any clean `holoemit`/`math0` theorem triggers false positive OR if `whole_mid` / `@[csimp]` / spoofed `Spec.*` / empty module escapes. | `17/4` (`EV=17/2, cost=2` — **Rank #2**) |
| **U-3** | $N^*$ Crossover (`Tacit` $\otimes$ `SiliQwen-4` PTX) | Add matching-point simulation + register-hoisted speculative guard (`b.ne fallback`) to `holoemit` for `DetReduce`/quantized inner loops, crossing the `N^*` register-reload bottleneck where compiler aliasing heuristics stall. | **KILL** if speculative fast-path fails equivalence simulation OR delivers `< 1.10x` microkernel speedup vs `nvcc -O3` on `sm_86`. | `7/3` (`EV=7, cost=3` — **Rank #3**) |
| **U-4** | Dual `LOCK × KEY` + `SOP-16` (`Djinn` $\otimes$ `aletheia` $\otimes$ `bayt-al-hikma`) | Pair `LOCK` (`SPEC_UNAMBIGUITY` relation determinism + `ForHumans/` airlock) with `KEY` (Al-Kashi exact multi-radix interval/limb normal forms) for verified `exact-ℚ` arithmetic synthesis in `HALO` RLVR. | **KILL** if unambiguous relational spec permits `>= 2` distinct outputs on any finite test witness or degrades `HALO` RLVR `pass@4`. | `5/2` (`EV=15/2, cost=3` — **Rank #4**) |
| **U-5** | Depth-2 (`Aqueduct` + `2608.12700` $\otimes$ `silikernels`) | Combine Aqueduct's executable-reference equivalence framing ($f' = f$) with Shah & Shrestha's 12 tolerance-free GPU kernel gates + `verified-garbage` typed capability tokens (`DetMode`/`DitOn`) into a zero-reward-hack `silikernels` hill-climbing harness. | **KILL** if any of `12` adversarial GPU kernel mutants (NaN-swallow, FP16-acc, shape-overfit, OOB, non-determinism) passes admission. | `8/3` (`EV=8, cost=3` — **Rank #5**) |

---

## 8. Upstream PR & Contribution Opportunities (`SOP-23` — Permissive Repos Only)

*(Strictly excludes quarantined `formosa-crypto/libjade`; zero unprompted upstream pushes — staged for explicit human sign-off per `SOP-12`.)*

| Target Repo (License) | Concrete PR Opportunity | Impact & Readiness |
|---|---|---|
| **`Fortuna-laboratories/lemma`** (`Apache-2.0`) | **PR-1 (CI Unblock):** Fix `.github/workflows/tier1-verifier.yml` (`run #47394359642` failure) by installing cached `elan` + `leanprover/lean4:v4.34.0` for BendTT `--verdict` tests.<br>**PR-2 (Issue #14 Bug 1 & Bug 3 Fix):** Fix `lemma/clang.py:262-267` `#pragma unroll /*` comment-parity blanking (preserve comment delimiters!) and snapshot/restore `frame.deltas`/`frame.adds` in `branch()`/`domain_loop()`.<br>**PR-3 (Unblock PR #13's Last 3 Kernels):** Add Tier-2 quotient-composition axiom `io(0n, io(0n, x, b), a) == io(0n, x, a * b)` in `lemma/prove.py` to turn `8/11 -> 11/11` `xfail` tests green! | **Critical / Immediate** (verified exact reproducers & fixes ready) |
| **`pyca/verified-garbage`** (`Apache-2.0 OR BSD`) | **PR-4 (Issue #4656 Typed Capability Tokens):** Implement Option (b) in `TCB/Rust.lean` emitting `DitOn<'_>` vs `Dit<'_>` directly from `Spec/` secret annotations so `Why::PublicKey` cannot compile on `x25519::exchange`.<br>**PR-5 (PR #6306 Review/Extension):** Extend `omega` hypothesis-contradiction checker with non-empty witness export (`NonVacuity`) and `aletheia`-style `0`-override checks. | **High** (maintainer explicitly endorsed Option b in Issue #4656!) |
| **`kim-em/lean-zip`** (`Apache-2.0`) | **PR-6 (Axiom Hygiene / PR #2907 Follow-up):** Eliminate remaining `bv_decide` `_native.bv_decide.ax_*` axioms across `Zip/Native/*` using pure-kernel `BitVec` reflection (matching `holoemit`'s 0-`bv_decide` `lop3` proofs!) + add explicit `AxiomCheck.lean` & `@[extern]` inventory gate. | **High** (directly aligned with open PR #2907 & #2903) |
| **`shenniger/rust-djinn`** (`MIT`) | **PR-7 (Footnote-9 TCB Closure):** Add CI `AxiomCheck` + `#assert_no_compiler_overrides` + `omega` hypothesis-vacuity gate inside `cargo-djinn/src/verify.rs` (preventing contradictory `#[requires(...)]` from vacuously passing both implementation & unambiguity obligations!). | **High** (closes a subtle vacuity loophole in Djinn's unambiguity check: if `requires` is UNSAT, `∀ x y1 y2, req x → ...` passes vacuously!) |
| **`rozbb/wychelean`** (`Apache-2.0 OR MIT`) | **PR-8 (Cross-Ecosystem Spec Standard):** Contribute Pure-`Init` (zero-`Classical.choice`) executable cryptographic/coding specs + PR #6306 hypothesis-consistency CI gate to strengthen `wychelean` as the shared TCB for `verified-garbage` (Issue #4817) & `kopis-rs`. | **Medium-High** (ecosystem multiplier across P3 & P6) |
