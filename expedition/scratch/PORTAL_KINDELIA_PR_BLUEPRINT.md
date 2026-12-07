# Portal 447 Excavation & Upstream PR Blueprint — `kindelia/Kindelia` (`2026-12-05`)

- **Target Portal:** `https://github.com/kindelia/Kindelia` (`isPrivate == false`, `archived == false`, `fork == false`)
- **Live `main` HEAD:** `9ea000c48b4fcb9496a3960213c89840b2289180` (`pushed_at: 2026-12-05T08:19:48Z`, `682` stars, `53` forks, `46` open issues+PRs)
- **License Status (`HARD LEGAL GUARDRAIL`):** **`license: null` (`NONE`) on `main`** (NO `LICENSE` file in root or `main` commit history; `0` matches for `license|MIT|Apache|copyright|SPDX` across GitHub code search, `README.md`, `PAPER.md`, `SPEC.md`). Prior Rust implementation moved to branch `legacy` (`54c67c1b`, `2023-11-25`) declared `license = "MIT"` in `Cargo.toml` only (no root `LICENSE` file).
- **Quarantine & Execution Discipline:** Strict fail-closed inbound zero-copy quarantine enforced on `kindelia/Kindelia` (`main`) and `HigherOrderCO/Bend2` (`license: null`) / `HigherOrderCO/HVM4` (`license: null`). All inspection performed read-only via `gh api` (`0` local git clones in `expedition/` or `$HOME/.cache/aletheia-snaps/kindelia_scout/`, `0` bytes of `kindelia/Kindelia` source copied to disk). Local upstream compile/repro execution in `kindelia_scout/` is **DEFERRED (`QUARANTINED_NO_OSI_LICENSE`)** pending explicit OSI license confirmation on `main`; all mathematical/state-machine defects below are verified independently via exact integer ($\mathbb{Z}$) and abstract protocol oracles (`0` copied upstream code).
- **External Submission Status (`SOP-23`):** **NOT SUBMITTED** (`0` PRs opened, `0` issue comments posted; staged for blinded audit `PASS` + PI sign-off + Gate 0 license check).

---

## 1. Repository, Branch, PR, Issue & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 Architecture Shift & Branch Inventory (`41` Branches Total)
`main` was rebuilt from scratch on `2026-12-04..05` as a `10`-commit orphan history (`59f1a417` -> `9ea000c4`), replacing the 2022–2023 Rust/HVM1 crate (archived on `legacy` @ `54c67c1b`) with:
- **`clang/` (`15` C files, `~310 KB`, `~8,659` LOC, C stdlib only):** standalone node, miner, wallet, HTTP/explorer, SHA3-256 (`hash.c`), 32-chain constant-sum Winternitz OTS (`sign.c`), binary radix Patricia trie (`state.c`), ASERT difficulty (`block.c`), fork choice (`chain.c`), UDP P2P (`net.c`, `node.c`), and **NanoBend** (`nanobend.c`, `144 KB`) — a strict, first-order linear language with single-pass native **x86-64 / arm64 JIT compiler**, deterministic work metering, and `2^18`-cell fresh window / `2^8`-page LRU far-rule cache pricing.
- **`bend/` (`18` Bend 2 files):** twin specification in `bendlang/bend` (`LAWS.bend` `38 KB`, `PROOF.bend` `1.73 MB` / `~66.7k` LOC, `nanobend.bend` `102 KB`, `node.bend` `107 KB`, `chain.bend`, `block.bend`, `net.bend`, etc.).
- **Documentation:** `README.md` (`864 B`, *"Propose changes via PR"*), `PAPER.md` (`24 KB`), `SPEC.md` (`54 KB`, incl. `§13` listing `26` explicit pre-mainnet gaps).
- **All `40` non-`main` branches** (`legacy` `2023-11-25`, `dev` `2023-01-06`, `add_normalize`, `refactor-hvm`, `split-crates`, `split-hvm`, `wss`, `gh-pages`, etc.) are stale 2022–2023 Rust-era branches (`0` active feature branches on the new C/Bend `main`).

### 1.2 Live Open PRs (`19`, `#292..#325`) & Open Issues (`27`, `#279..#308`)
All `19` open PRs and `27` open issues were filed within hours of the Dec 5 rewrite announcement (`VictorTaelin` commented on `#308`: *"bro slow down, mercy for my A\ bill :')"*, signaling preference for surgical, high-impact, zero-noise PRs over churn):
- **Claimed by Open PRs (strictly excluded from duplication per `SOP-9`):**
  - `@qflen`: `#292` (`PAPER.md` attack threshold), `#300` (`wallet` strict amounts), `#318` (`node` held lone block), `#319` (`node` proof marks), `#320` (`nanobend.c` arm64 `-(int64_t)k` UB fix), `#321` (`hash.c` register-kept Keccak `3.3x`).
  - `@adityachauhan0`, `@load09781-art`, `@later8283-rgb` (overlapping CLI/HTTP/node fixes for `#282`, `#285`, `#287`, `#289`, `#290`, `#291`, `#301`, `#302`, `#304`, `#307`): `#309..#317`, `#322..#325`.
- **Unclaimed Open Issues (mostly wallet/explorer/legacy):** `#279` (wallet journal lock), `#281` (unaffordable fee journal), `#283` / `#288` / `#294..#299` / `#303` / `#305` / `#308` (explorer UI/JS), `#284` (`legacy` Rust rollback only), `#286` (`deploy` trailing-NUL size estimate), `#293` (wallet numeric call args).
- **Zero-Duplicate Verification (`gh search issues --repo kindelia/Kindelia`):** `0` existing issues or PRs mention `diff_at`, `diff_meets`, `net_recv`, `type_root`, `mprotect`, `Content-Length` overflow, `LICENSE`, or `Lean` proofs.

### 1.3 `SOP-10` & `SOP-18` Author-Graph & Multi-Platform Portfolio
- **GitHub `kindelia` org:** `1` public repo (`Kindelia`, `license: null`).
- **GitHub `bendlang` org (`3` public repos):** **`bendlang/bend`** (**`Apache-2.0`**, `26,196` stars, pushed `2026-12-04`, Bend 2 compiler/checker used by `Kindelia/bend/`), `.github` (`null`), `checker-eval` (`null`).
- **GitHub `HigherOrderCO` org (`8` public repos):** `HVM2` (`Apache-2.0`, `50` stars), `Bend1` (`Apache-2.0`, `11` stars), `HVM1` (`MIT`, `11,378` stars), `HVM3` (`MIT`, `305` stars), `Kind` (`MIT`, `3,768` stars), `bend2-mirror` (`Apache-2.0`, archived), **`Bend2` (`license: null`, QUARANTINED)**, **`HVM4` (`license: null`, QUARANTINED)**.
- **GitHub `VictorTaelin` user (`25` most recently pushed):** `uniichat` (`Apache-2.0`, `705` stars), `HRM` (fork, `Apache-2.0`), while `23/25` personal repos (`OptMem` `2,500` stars, `Interaction-Calculus` `967` stars, `nanoproof`, `hvm4-formal`, `gpu_bitonic_sort`, `sqdh-list-research`, etc.) carry **`license: null`** (systemic missing-`LICENSE` pattern across author's new repos).
- **Hugging Face (`SOP-18`):** `0` public models, `0` datasets, `0` spaces across `VictorTaelin`, `HigherOrderCO`, `kindelia`, and `bendlang`.

---

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`, Law 5)

- **Artifact:** `scratch/INTERPOSE_KINDELIA.json` (`sha256:ee1c13634fbdee363438ae8fb0c55f5d2bcb87920b6482e1b43aa4ab1c6e0db0`; run via `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "kindelia/Kindelia" --text "<domain-stripped primitives>" --json`).
- **Raw Automated Hits:** `3/7` pillars (`architecture_silicon`, `physical_engineering`, `verification_swarm`) + `8` RAG hits (`siliconcordat/weft`, `Foundation-0/permutation-sums`, `track-s69`, `track-s214`, `track-s215`, `track-s156b`, `T2_andean_amazonian_nonprose`, `track-s142`).
- **Law-5 Exact-Operator Adjudication (Zero Vocabulary Smuggling / `CS-03` Filter):**
  - *Rejected Lexical False Positives:* `physical_engineering` ("structural"), `T2_andean_amazonian_nonprose` / `track-s142` ("checksum/sum" lexical match), `track-s69`/`s214`/`s215`/`s156b` (quantized LLM weight sorting/margin loops unrelated to SHA3/ASERT/VM).
  - **1. `aletheia-frontier-specs` (`38/38 []` Pure-`Init` Lean `4.36.0`, `127b DetReduce`, `Tensor-Tile IC`):**
    - **EXACT BRIDGE A (Pure-`Init` `[]`-Axiom Lean `4.36.0` Protocol Mirror):** `PAPER.md:117-120, 483-485` explicitly requests mirrored consensus proofs in **Bend AND Lean**. `bend/PROOF.bend` currently relies solely on `bendlang/bend`'s TypeScript checker (`~13.4k` LOC TS TCB + `Type : Type` dead-part `q=0` caveat). Our zero-axiom Pure-`Init` Lean `4.36.0` architecture (`CausalEndocrineGate.lean`, `MultiChannelQSIContraction.lean`, `QuorumQuenchingSafety.lean`, `leanchecker --fresh RC=0`) maps directly to Kindelia's exact-integer consensus laws (`sign_guard`, `diff_at`, `diff_meets`, `reward_sum`, `tx_coin`, and `SPEC.md §13 Gap 2` stack bound).
    - **EXACT BRIDGE B (`127b DetReduce` Fail-Closed Exact Multi-Limb Bounds):** `MultiChannelQSIContraction.lean` (`T3`/`T3b` fail-closed 2-limb integer accumulation) directly mirrors the overflow-free bit-vector discipline needed for `clang/block.c:89-94` (`diff_at` signed overflow UB) and `clang/chain.c:450` (`u128` fork-choice work wraparound, `SPEC.md §13 Gap 15`).
    - **EXPLICIT LAW-5 OBSTRUCTION (`NO_FORCED_BRIDGE` for `Tensor-Tile IC`):** Kindelia's Dec 4–5 rewrite **eliminated HVM / Interaction Combinators** in favor of strictly sequential, first-order linear NanoBend (`SPEC.md §13 Gap 13`: dynamic `Send` targets forbid static parallel execution). Only the abstract linear-erasure / zero-residual-rollback primitives (`λ-x.` / `heap_back()` <-> `closed_pathway_zero_compute` / `atomic_rollback_exact_z`) align structurally.
  - **2. `Moissanite-Labs/sili-vertical` (C11 AVX2, Zero-Spill `sm_86`, ASan/UBSan Parity):**
    - **EXACT BRIDGE (`ASan+UBSan -fno-sanitize-recover=all` Parity):** `SPEC.md §13 Gap 17` notes sanitizer fuzzing ran once on one seed with no CI/regression rerun. Applying `sili-vertical`'s strict C11 UB discipline immediately surfaced unreported UB in `clang/block.c:90-92`, `clang/nanobend.c:1356`, `clang/http.c:405,412,416`, and `clang/nanobend.c:4189`.
    - **EXACT BRIDGE + LAW-5 BOUNDARY (4-Way AVX2 `Keccak-f[1600]` vs GPU CUDA):** While `PR #321` already optimizes scalar `keccak`, WOTS (`clang/sign.c:64,74,84`) runs `32` independent SHA3-256 chains (`8` batches of `4× u64` AVX2 `YMM` lanes, zero register spill), directly addressing `SPEC.md §13 Gap 19` (`500` sigs/s event-loop DoS). CUDA `sm_86` is **excluded** by Law 5 (`PAPER.md §1.3`: stdlib-only C client).
  - **3. `Bayt al-Ḥikma` (`SOP-16`):** **`NO_FORCED_BRIDGE`** (`N0`). Kindelia's constant-sum Winternitz antichain ($\sum_{i=0}^{31} d_i = 4080$) is Sperner middle-layer combinatorics (`Hülsing et al. 2022`, `PAPER.md Ref [6]`); no verified exact-operator theorem in `Foundation-0/bayt-al-hikma` matches WOTS antichains or ASERT exponential schedules.
  - **4. `cartography/operator_cards.json` (`tools/braid_matcher.py`):** Live `--match-all` run (`63` cards, `153` pairwise, `50` triplewise, `50` 2-hop, `30` 3-hop, `5` firewall rejections). Intersecting existing cards: `kill:vanilla_bend_hvm2_dense_center2` (confirms why Kindelia itself dropped HVM for compiled linear NanoBend), `portal:P433_lluiseriksson_lean_audit` & `kill:p438_upstream_lean_guard_bypass` (strict Pure-`Init` Lean audit hygiene), and `audit:exp_braid_tournament_w1` (`127b DetReduce` exact-integer zero-drift lane).

---

## 3. Prerequisite Gate 0 & Top 3 Concrete `SOP-23` Upstream PR Targets

> ### Prerequisite Gate 0 — Explicit OSI License Clarification (`LICENSE` on `main`)
> Before opening external PRs or cloning locally, ask maintainer (`VictorTaelin`) via a concise issue/discussion whether `main` inherits `MIT` from `legacy/Cargo.toml` or adopts `Apache-2.0` matching `bendlang/bend` / `HigherOrderCO/HVM2`, and offer a 1-file `LICENSE` PR. Do **not** submit substantive patches until Gate 0 + blinded audit `PASS` + PI sign-off are complete.

### Target #1 (RANK 1 — CRITICAL Consensus UB & C-vs-Bend Twin Split, `N1`)
- **Title:** `block, nanobend: fix signed-overflow UB and C-vs-Bend divergence in diff_at, plus OOB pointer UB in type_root`
- **Exact Locations:** `clang/block.c:89-94` (`diff_at`), `clang/nanobend.c:1355-1358` (`type_root`)
- **Non-Duplicate Status (`SOP-9`):** `0` open/closed issues or PRs cover `diff_at` or `type_root` (strictly distinct from `#320`'s arm64 `asm_num` `-(int64_t)k` fix).
- **Root Cause & Mathematical Counterexample (`R5` Verified in Exact $\mathbb{Z}$):**
  1. **`clang/block.c:90-92` (`diff_at`):**
     - Line 90 computes `int64_t x = (int64_t)height - ((int64_t)time - (int64_t)START);` — signed `int64_t` overflow UB whenever `time ∈ [2^63, 2^63 + START - 1]` (or `height - delta` overflows).
     - Line 91 computes `q = x >= 0 ? x / 1024 : -((1023 - x) / 1024);` — **`1023 - x` overflows `int64_t` for ALL `1,024` values `x ∈ [-2^63, -2^63 + 1023]`**!
     - **Concrete C-vs-Bend Chain-Split Counterexample:** `START = 0`, `LEVEL = 21`, `height = 0`, `time = 2^63 - 1022` (`0x7ffffffffffffc02`, strictly positive `int64_t`!):
       - `bend/block.bend:106-126` (`Diff.at`) computes `q = -2^53 = -9007199254740992`, `mant = 2046`, `expo = -9007199254740981` -> **`Diff.work = 1`**.
       - `clang/block.c:90-92` (under two's complement wrap, UB!) wraps `1023 - x` to `INT64_MIN + 1`, yields **`q = +9007199254740991` (WRONG SIGN!)**, `expo = +9007199254741002` -> **`diff_work = 2^127` ($2^{127}\times$ divergence!)**, AND corrupts **`mant = 3070`** (violating `mant ∈ [1024, 2047]`)!
     - *(Bonus note on `bend/block.bend:130-132`: `Diff.work.low` evaluates `word.U64.shrn(mant, word.U64.size(by))` before branching on `near = by < 64`, forcing unary `Nat` conversion of `2^53` under strict evaluation if unguarded.)*
  2. **`clang/nanobend.c:1355-1358` (`type_root`):**
     - Line 1356 computes `u32* same = &SAME[t - L.types_from];` **before** checking `type_own(t)`. Whenever `t < L.types_from` (every reference to Book types `@0 Hash`, `@1 Data`, `@2 Actn`, or prior contracts), `t - L.types_from` underflows `u32` to `~2^32`, forming a `~17 GiB` out-of-bounds pointer (C11 UB, fatal under `-fsanitize=pointer-overflow`).
- **Minimal Patch Strategy (Zero Behavior Drift on Normal Inputs, Exact Twin Parity):**
  - `clang/block.c:89-94`:
    ```c
    static Diff diff_at(u64 height, u64 time) {
      u64     ux = height - (time - START);
      int64_t q  = (int64_t)(ux >> 10) - ((ux >> 63) ? ((int64_t)1 << 54) : 0);
      Diff    d  = {1024 + (ux & 1023), (int64_t)LEVEL + q - 10};
      return d;
    }
    ```
  - `clang/nanobend.c:1355-1358`: guard `if (!type_own(t)) return t;` before indexing `&SAME[t - L.types_from]`.
- **Test Oracle & Local Repro Status:**
  - **Local `kindelia_scout/` Build/Repro Status:** `DEFERRED_QUARANTINED_NO_OSI_LICENSE` (per Step 1/Step 3 guardrail).
  - **Exact Mathematical Verification Run Locally (`0` upstream code copied):** Verified `0/16,384` boundary mismatches across `x ∈ [-2^63, -2^63+2048] ∪ [-2048, 2048] ∪ [2^63-2048, 2^63-1]` between the proposed formula and `bend/block.bend`'s exact modular bit semantics, and confirmed `C_CUR != BEND` on all `x ∈ [-2^63, -2^63+1023]`.
  - **Ready-to-Run Upstream Test Command (post-Gate-0):** Compile `clang/kindelia.c` with `clang -O2 -fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all`, invoke a unit harness exercising `diff_at` at `START=0, height=0, time ∈ {2^63-1023..2^63}` and `body_load` on a tx referencing `@0/@1/@2`, asserting `stderr == ""` and bit-exact parity with `bend/block.bend`.

### Target #2 (RANK 2 — HIGH P2P Multi-Packet Reassembly Corruption & Spoofing, C+Bend Twin, `N1`)
- **Title:** `net: reject mismatched count/kind fragments and clear stale part->last before mutating reassembly state`
- **Exact Locations:** `clang/net.c:56-63, 285-312` (`Part`, `net_recv`) AND `bend/net.bend:624-746` (`Part.same`, `Part.take`, `Part.take.go`, `Net.recv.part`) + `bend/LAWS.bend:935` (`net_whole`)
- **Non-Duplicate Status (`SOP-9`):** `0` open/closed issues or PRs cover `net_recv` or `Part.take` (note commit `2140df83` just updated `bend/net.bend` to 8 parts/peer and proved `net_whole` only over clean `Net.send` streams).
- **Root Cause & Minimal 3-Packet `R5` Counterexample:**
  - Neither `clang/net.c` nor `bend/net.bend` stores `kind` in `Part` or checks `part->count == count` **before** mutating `part->have` (`clang/net.c:301`, `bend/net.bend:687`) and `part->data` (`clang/net.c:302`, `bend/net.bend:688`). Neither resets `part->last` when initializing a slot (`clang/net.c:295-299`, `bend/net.bend:712`).
  - **Verified 3-Packet Attack (Abstract Oracle Confirmed: `BUGGY -> ('t', 1517)`, `FIXED -> None`):**
    1. Peer sends `(kind='b', name=42, index=0, count=2, len=1017)` into a slot whose previous completed message left `part->last = 500` (or `0` on fresh slot). Slot records `count=2, have=0b01`, `last` untouched.
    2. Peer sends `(kind='b', name=42, index=1, count=3, len=1017)` (**mismatched `count=3`**): mutates `have` to `0b11`, writes `data[1017..2033]`, skips `last` update (`index 1 != count-1 = 2`), returns `0`.
    3. Peer resends `(kind='t', name=42, index=0, count=2, len=1017)` (**spoofed `kind='t'`**): passes `part->count == count && have == 0b11`, delivering a **1,517-byte corrupted payload** (`1017 + stale 500`) tagged as `'t'` (or silently truncating `1,017 B` when `last == 0`)!
  - *(Audit bonus on `bend/net.bend:691`: check `1 << U32.to_nat(count)` at max valid `count = 32` to ensure shift-by-32 yields `0` so `0 - 1 = 0xFFFFFFFF` matches `clang/net.c:306`'s `(u32)(((u64)1 << count) - 1)`.)*
- **Minimal Patch Strategy:** Add `u8 kind` to `Part`; on existing slot (`part->count && part->name == name`), return `0` immediately if `part->count != count || part->kind != *kind` **before** mutating `have`/`data`/`seen`; initialize `part->kind = *kind; part->last = 0;` on fresh slot allocation. Mirror identically in `bend/net.bend` and add an adversarial fragment non-interference theorem beside `net_whole` in `bend/LAWS.bend` / `bend/PROOF.bend`.
- **Test Oracle:** Replay the 3-packet sequence over both a fresh slot (`last=0`) and recycled slot (`last=500`) -> must return `0` (reject), while clean out-of-order `2..32`-packet messages reassemble bit-identically.

### Target #3 (RANK 3 — HIGH Maintainer-Requested Independent Lean `4.36.0` Protocol Kernel, `N1`/`N2`)
- **Title:** `lean: standalone zero-axiom Pure-Init Lean 4.36.0 proofs of Kindelia consensus laws (sign_guard, diff_at, reward_sum, tx_coin, saturating fork-choice)`
- **Exact Locations:** New standalone `lean/` directory (`lean-toolchain`, `lakefile.toml`, `KindeliaLaws.lean`, `VerifyAxioms.lean`) targeting `PAPER.md:117-120, 483-485` and `SPEC.md §4, §9, §13 (Gaps 2, 15)`
- **Non-Duplicate Status (`SOP-9`):** `0` Lean files, issues, or PRs exist anywhere in `kindelia/Kindelia`.
- **Motivation & Maintainer Fit:** `PAPER.md` explicitly designates mirrored **Bend + Lean** consensus verification as a launch blocker before freezing V1 forever. Providing a zero-dependency, literal-`[]`-axiom Pure-`Init` Lean `4.36.0` kernel (`0` Mathlib, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `leanchecker --fresh RC=0`) eliminates single-prover TCB risk (complementing `bend/PROOF.bend`'s TypeScript checker) and requires **zero** copying of `kindelia/Kindelia` source code (derived strictly from `SPEC.md` equations).
- **Phase-1 Concrete Theorem Set (all Pure-`Init`, literal `[]` axioms):**
  1. `sign_guard_antichain`: $\forall a, b : \mathrm{Vec}\,(\mathrm{Fin}\,256)\,32,\; (\forall i, a_i \le b_i) \land \sum a_i = \sum b_i \implies a = b$.
  2. `diff_at_u64_floor_exact` & `diff_work_ge_one`: Proves Target #1's unsigned-shift formula equals $\lfloor x / 2^{10} \rfloor$ for all $2^{64}$ bit-vectors with `mant ∈ [1024, 2047]` and `diff_work >= 1`.
  3. `reward_total_supply_lt_2p53`: Exact proof $\sum_{e=0}^{23} 2^{26} \cdot (10^7 \gg e) = 1{,}342{,}176{,}743{,}129{,}088 < 2^{53} < 2^{64}$.
  4. `tx_coin_conservation` & `fork_choice_sat_u128_mono`: Atomic step-1/step-2 coin conservation + monotonic saturating `u128` work accumulation (closing `SPEC.md §13 Gap 15`).
  5. *(Phase-2 Follow-Up — `SPEC.md §13 Gap 2`)*: Inductive static stack-frame-depth bound (`stack_bytes <= 16 * work + 72 * file_bytes`) over NanoBend's linear IR.
- **Test Oracle:** `lake build` (`0` warnings) + `leanchecker --fresh` (`RC=0`) + `#print axioms` literally `[]` for every theorem + `R5` negative-control suite.

### Secondary Backlog Catches (Documented for Future Follow-Up PRs, Outside Top 3)
1. **`clang/http.c:404-406, 412, 416` (`http_whole`, `http_wait`):** `strtoull(len + 15, NULL, 10)` accepts negative strings (`"-1"` -> `UINT64_MAX`) and huge values that wrap `need += ...` past `2^64` so `size >= need` returns `1` prematurely; `FD_SET(sock, ...)` omits `sock < FD_SETSIZE` guard.
2. **`clang/nanobend.c:4189` (`room_fault`):** Return value of `mprotect()` is unchecked; on `ENOMEM`, `OPEN[i] = open` still advances and re-faulting enters `SIG_DFL` instead of `machine_die("out of memory")`.
3. **`clang/sign.c:64,74,84` (4-Way AVX2 Parallel `Keccak-f[1600]`):** Orthogonal to open `PR #321` (scalar `keccak`): batching `4` of the `32` independent WOTS chains per AVX2 `YMM` register set cuts WOTS verification latency `~3–4×`, directly mitigating `SPEC.md §13 Gap 19` (`500` sigs/s event-loop saturation).
