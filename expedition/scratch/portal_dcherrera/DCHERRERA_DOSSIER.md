# DCHERRERA — Author-Graph Portal Dossier

- **Portal:** `github.com/dcherrera` (display name "Zero"; account created 2015-06-19; 29 followers; 37 public repos)
- **SOPs executed:** SOP-9 (author-graph excavation) + SOP-10 (repo inventory & H4 boundary) + SOP-18 (two-way contribution mapping) + SOP-19 (Turn-0 domain-stripped interposition)
- **Date:** 2026-12-15
- **Local snapshots inspected (no re-clone):** `~/.cache/aletheia-work/dcherrera_Foundry`, `~/.cache/aletheia-work/dcherrera_tensorswarm`
- **Interposition artifact:** `sop19_interpose.json` (this directory)

---

## 1. Profile

| Field | Value |
|---|---|
| login | `dcherrera` |
| name | Zero (copyright lines: "David (Corey) Herrera") |
| bio | "I built it not because I thought it would be hard, but because I thought it would be easy. -Al Gore inventor of the internet." |
| company / blog / location | none / none / none |
| public_repos | 37 (27 original + 10 forks) |
| followers | 29 |
| created / updated | 2015-06-19 / 2026-11-14 |

**Author signature:** pure-C11 systems programmer; zero-dependency philosophy ("no Python and no dependencies"); targets obsolete/odd hardware (Tesla K80 `sm_37`, Tenstorrent Blackhole p150a with own firmware/driver, Xteink X4 e-reader, UEFI bare-metal AI boot). Every major repo ships CLA + DCO + SPDX headers + CI content scan (`public-scan`). Licenses: AGPL-3.0(-or-later) on Foundry/tensorswarm/Pantheon/elimgui. Self-hosted mirror: `git.teamide.dev/David/...`. Distinctive discipline: **exactness claims are stated precisely** (bit-identical vs argmax-exact vs ~1e-6 drift; whole-file sha256 round-trip; exhaustive rounding enumeration).

## 2. Full public-repo inventory with strict H4 boundary

Rule: any repo touching ML/RL/tensors/quant/inference/weights/training ⇒ `H4_ML_NON_CLAUDE` (ZERO Claude involvement in any contribution). All others `H4_CLEAN`.

| # | Repo | Lang | ★ | Fork? | Last push | H4 tag |
|---|---|---|---|---|---|---|
| 1 | **Foundry** | C | 6 | no | 2026-12-16 | **H4_ML_NON_CLAUDE** (tensors/autograd/quant/training/LoRA) |
| 2 | **tensorswarm** | C | 9 | no | 2026-12-11 | **H4_ML_NON_CLAUDE** (model-weight distribution) |
| 3 | **Pantheon** | C | 3 | no | 2026-12-03 | **H4_ML_NON_CLAUDE** (LLM inference engine) |
| 4 | bootai | C | 22 | no | 2026-10-28 | **H4_ML_NON_CLAUDE** (bare-metal UEFI AI boot) |
| 5 | BootAI-TeamIDE-Pluggin | Vue | 3 | no | 2026-03-14 | **H4_ML_NON_CLAUDE** (LLM-endpoint chat plugin) |
| 6 | CrossLuaReader | C | 43 | no | 2026-11-14 | H4_CLEAN (e-reader runtime) |
| 7 | elimgui | C | 2 | no | 2026-12-10 | H4_CLEAN (C11 immediate-mode GUI, WASM/SDL3) |
| 8 | stainless | C | 3 | no | 2026-12-10 | H4_CLEAN (systems language) |
| 9 | Apple-Silicon-BTC-Solo-Miner | Python | 0 | no | 2025-12-30 | H4_CLEAN (BTC mining, Metal; not ML) |
| 10 | factory-slicer | C++ | 0 | no | 2025-10-25 | H4_CLEAN |
| 11 | StaticPortfolioGenerator | TS | 0 | no | 2026-07-07 | H4_CLEAN |
| 12 | tauri-plugin-automation | TS | 2 | no | 2026-02-05 | H4_CLEAN |
| 13 | teamide-hosting-starters | JS | 0 | no | 2026-01-10 | H4_CLEAN |
| 14 | Ninstall | Shell | 0 | no | 2026-02-04 | H4_CLEAN |
| 15 | MacHomeBase-Public | HTML | 0 | no | 2025-09-28 | H4_CLEAN |
| 16 | group-bluetooth-audio-public | HTML | 0 | no | 2026-05-14 | H4_CLEAN |
| 17 | gir | HTML | 0 | no | 2015-06-19 | H4_CLEAN |
| 18 | bubblewrap_stand | OpenSCAD | 0 | no | 2024-08-31 | H4_CLEAN |
| 19 | Humidifier_pipe_adapter | OpenSCAD | 0 | no | 2024-09-15 | H4_CLEAN |
| 20 | parametric-vent-cover | OpenSCAD | 0 | no | 2024-08-31 | H4_CLEAN |
| 21 | Parametric_straight_pipe_adapter | G-code | 0 | no | 2024-09-15 | H4_CLEAN |
| 22 | quail_egg_carton | OpenSCAD | 0 | no | 2024-08-31 | H4_CLEAN |
| 23 | Zettelkasten-slipbox-note-holder | G-code | 1 | no | 2024-09-13 | H4_CLEAN |
| 24 | Ultimaker-wind-turbine | OpenSCAD | 0 | no | 2018-07-01 | H4_CLEAN |
| 25 | Julian-Ilett-Adruino-PWM-SCC | C++ | 2 | no | 2018-05-08 | H4_CLEAN (solar charge ctrl) |
| 26 | Julian-Ilett-Arduino-MPPT-SCC | C++ | 1 | no | 2018-05-11 | H4_CLEAN |
| 27 | Julian-Ilett-PWM5-Firmware-version-1.3 | ASM | 4 | no | 2018-05-08 | H4_CLEAN |
| 28 | crosspoint-reader | — | 0 | **fork** | 2026-11-14 | H4_CLEAN (Xteink X4 firmware) |
| 29 | firmware | — | 0 | **fork** | 2025-10-22 | H4_CLEAN (Meshtastic) |
| 30 | FluidNC | — | 0 | **fork** | 2025-04-09 | H4_CLEAN (motion control) |
| 31 | JACLibc | C | 0 | **fork** | 2026-03-14 | H4_CLEAN (header-only libc) |
| 32 | OpenBuilds-CONTROL | — | 0 | **fork** | 2025-06-02 | H4_CLEAN |
| 33 | OrcaSlicer | — | 0 | **fork** | 2025-10-25 | H4_CLEAN |
| 34 | PolyDye | Python | 0 | **fork** | 2025-05-18 | H4_CLEAN (Marlin color-print mod) |
| 35 | swift-sdk | — | 0 | **fork** | 2026-04-17 | **H4_ML_NON_CLAUDE** (MCP = LLM tooling; conservative tag) |
| 36 | t3code | TS | 0 | **fork** | 2026-07-07 | H4_CLEAN (no ML evidence in metadata; low signal) |
| 37 | TorchHeightController | — | 0 | **fork** | 2021-03-01 | H4_CLEAN (plasma-torch height ctrl — NOT PyTorch) |

**H4 tally:** 6 × `H4_ML_NON_CLAUDE` (Foundry, tensorswarm, Pantheon, bootai, BootAI-TeamIDE-Pluggin, swift-sdk), 31 × `H4_CLEAN`. No Lean repos found. No math/physics theory repos; the math content is *inside* the ML/systems code (exact codecs, lattices, Merkle proofs, admission invariants).

## 3. Top-repo deep dives

### 3.1 Foundry (TOP_REPO_1) — H4_ML_NON_CLAUDE
- **What:** pure-C replacements for 11 core Python ML tools (tensor+autograd, optim, distributed, lora, tokenizer, data, safetensors, attention, quantization, eval, progress). CPU baseline; CUDA (`sm_37` Kepler up, PTX embedded, dlopen), Metal, Tenstorrent Blackhole (own firmware/kernels/userspace driver, no tt-metal linked). 504 tests / 30 suites passing (macOS arm64, 2026-11-23); PyTorch parity 80/83.
- **High-signal extensions:** `ingot/` lossless weight codec (below), `rwkvx/` RWKV-7 hybrid LM, `hdc/` binary hypervectors + Hamming search, `hybridmem/` disk-backed KV tier, `barswap/` K80 die time-multiplexing over one PCIe BAR, `pth/` zero-copy pickle reader, `potluck/` LoRA training pieces, `swarm/` Docker-Swarm CPU training. `dedup/` (MinHash/LSH) and `retrieval/` are **interface-only, unimplemented**.
- **Ingot codec (exactness core):** lossless, decode gives exact original (same sha256). BF16 safetensors ~10.5 bpw (v3 cross-tensor conditioning; v4 match-mode ≤8 partner refs; v5 fused 3-D expert tensors). GGUF Q8_0 ~7.9 bpw; **v7 quant-grid mode**: Q8_0 converted from NVFP4/MXFP8 releases coded as release low-bit values + one f32 scale per expert (Inkling-2-Mini: 4.75 bpw whole file, round-trip exact). **v6 fine-tune delta**: differing blocks coded as residuals against base codes rescaled to block scale (0.45–4.14 bpw measured). **IngotTT**: Bfp8_b tile 64 shared exponents → base byte + 2-bit offsets iff they fit (~99% tiles), else raw escape; ~4.3% off file. `ingotts/`: own Zstandard decoder written from RFC 8878. Integer rANS core; streaming decode with few-MB working set; exhaustive Q2_0 rounding check in `make test`.
- **Open PRs (3):** #49 `ingot: faster exact encoder (SME2 / blocked search, register sketch, side-by-side fit sums)` [branch `ingot-encoder-speed`]; #40 `tt: IngotTT on-card decode probe (P2)` [`ingottt-p2-probe`]; #27 `cuda tests: decode attention vs split plan bench (TP shape)` [`k80-decode-split-bench`].
- **Open issues:** 0.
- **Branches:** ~70 non-`main` (active fronts: `ingot-*` encoder/decoder speed + v4/v5 formats, `ingotts-*` zstd, `ingottt-*` on-card, `inkling-p150-*` codec/ISA, `qwen4-*` model bring-up, `tt-gdn-*` Gated DeltaNet precision, `cuda-*`, `sha256-x86-rounds`).
- **Contribution gate:** AGPL-3.0; CLA (broad copyright+patent license incl. sublicense/transfer; you keep copyright) signed via one commit to `.cla/signatures.md`; DCO `Signed-off-by` on every commit; SPDX + `@file` header on new files; CI `check-dco.sh` / `check-cla.sh` / `check-headers.sh` / unpublished `public-scan`.

### 3.2 tensorswarm (TOP_REPO_2) — H4_ML_NON_CLAUDE
- **What:** serverless P2P model-weight distribution. File identity = publisher's SHA-256 (e.g. HF LFS hash); BitTorrent v2 (BEP 52) Merkle piece verification as pieces arrive; Mainline DHT + LSD + PEX peer discovery; TCP + uTP; NAT holepunch (BEP 55); HTTP web seeds (peers-first policy with `--web-floor`); model manifests with licence shown **before** download; Ingot compressed form decoded to exact original; daemon + C/elimgui UI (WASM + SDL3).
- **Crypto/provenance:** publisher keys **Ed25519 + ML-DSA-65, both required** (hybrid classical+PQ conjunction); `tswarm:k/<key>/<name>` resolves newest signed release. Roadmap: Noise transport with hybrid X25519 + ML-KEM-768. Status **alpha**: no real-NAT gates yet, no transport encryption, no external security review, wire formats may change.
- **Protocol exactness (docs/protocol.md):** canonical torrent = sorted-key bencode info dict, fixed 4 MiB piece length, name = hex sha256 ⇒ deterministic infohash; BEP 52 root = SHA-256 Merkle over 16 KiB blocks, zero-hash padding to power of two, single-block file root = sha256; roots/infohashes cross-checked against libtorrent 2.1.3 (`test/host/test_libtorrent_roots.c`, `lt_check_export.sh`, `lt_check_magnet.sh` incl. 514-piece uncle-hash boundary); hash-request validation (length power of two ∈ [2,512], index multiple, uncle count `max(0, proof_layers − log2(length) + 1)`); daemon API token 0600, Host-pin (DNS-rebinding), CSRF refusal.
- **Open PRs:** 0. **Open issues:** 0.
- **Branches:** 27 non-`main` — phased history (`phase-1-transfer` … `phase-8-long-fuzz`, `phase-5-crypto`, `phase-6-daemon/ui`, `phase-7-peers-first`, `phase-8-privacy-modes`), plus `magnet-links`, `dht-state-path-test`.
- **Contribution gate:** AGPL-3.0-or-later; CLA + DCO; `CODING.md` security practices enforced per PR; `make fuzz` = ASan+UBSan fuzz targets for every parser. Deps: libc + `curl` command only; Ingot via pinned `third_party/foundry` submodule.

### 3.3 Pantheon (TOP_REPO_3) — H4_ML_NON_CLAUDE
- **What:** memory-aware pure-C11 LLM inference engine + OpenAI-compatible server for small hosts / old cards. Runs CPU, Metal, Tesla K80, Tenstorrent Blackhole. Headline: Qwen3.6-35B-A3B Q8_0 on 2×K80 in a 2-core/8 GB host: 33.5–38 tok/s single user at 6–26k ctx; 24.5 tok/s aggregate for 4 agents (2026-11-25).
- **Exactness claims (precisely stated):** with `QWEN35_FUSE=0x37`, `QWEN35_FLASH=0`, 2-die GPU forward logits **bit-identical** to CPU forward (every logit); default flash prefill is **argmax-exact, not bit-exact** (~1e-6 relative drift). In-tree gates `test_spec_qwen35`, `test_users_qwen35`, `test_prefix_cache_qwen35` check token-for-token identity.
- **Memory discipline:** ranked ladder WATCH (force Q4 KV) → TIGHT (halve concurrency, clamp prefill, evict cold KV) → CRITICAL (floor to 1 slot); host admission invariant `admitted + r ≤ MemAvailable − reserve` (default reserve 1536 MB) checked before every load and turn; typed `context_over_budget` / 503 `server_memory_constrained` refusals with real numbers — "nothing is truncated silently". Versioned portable session-state blobs (SSM + attention KV) stamped with model-identity tag validated on restore. `--reasoning-budget N` forces termination.
- **Open PRs:** 0. **Open issues:** 0. **Branches:** `main` only.
- Adjacent: **elimgui** (H4_CLEAN) has the only open issue in the top-5: **#11 "Docking bug"**; 17 non-main branches (charts/diagram widget fronts).

## 4. SOP-19 Turn-0 Domain-Stripped Interposition

Command: `python3 -I -B ~/Projects/expedition/tools/portal_ingest_interpose.py --title "Portal: GitHub dcherrera (Foundry + tensorswarm)" --text "<domain-stripped exact mathematical/systems primitives>" --json` → saved to `sop19_interpose.json`.

**Guard:** `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.
**Tool pillar hits: 3/7** — `optimization_quantization` (score 2, `convex_covering_packing` via lattice/quantization), `architecture_silicon` (score 1, `fast_transform_fourier_hadamard` via "kernel" — weak lexical hit), `pure_math_formal` (score 1, `formal_lean_certificate` via "certificate" — weak lexical hit). No hits: `bio_connectome`, `historical_heritage`, `physical_engineering`, `verification_swarm`.

### Law-5 exact-operator transfer / obstruction matrix (our 7 pillars; ZERO vocabulary smuggling)

| Pillar | Exact operator transfer (candidate → audit) | Obstruction / false-analogy guard |
|---|---|---|
| **SiliQuant / Weft** | **EXACT:** grid-membership predicate `c ∈ round(s·G)` for release grids G (NVFP4/MXFP8) under one group scale; integer residual delta map `c_t − round(c_b·s_t/s_b)` with exact reconstruction; exhaustive finite rounding enumeration (Q2_0) as rounding-mode certificate. Directly auditable against our lattice-quantization tracks (S77/S20b family). | f32 scale *search* is float arithmetic — no exact-rational guarantee on encoder decisions; transfer only the integer code layer + certificate, never claim the search is exact. |
| **HoloSphere / SiliKernels / HoloEmit / SiliSense** | **EXACT:** cross-backend operator-equivalence gate — GPU logits bit-identical to CPU under fixed deterministic flags, with argmax-exact ≠ bit-exact explicitly separated (~1e-6 drift bound); admission inequality `admitted + r ≤ M_avail − reserve` as a refuse-don't-corrupt invariant for HoloEmit budgets on 8 GiB VRAM. | Tool hit was lexical ("kernel"); Foundry has **no FWHT/Monarch/Fourier content** — do NOT claim transform equivalence. Bit-identity holds only under specific flag settings, not for flash prefill. |
| **math0 / quotient-lp / incentre / point-charges** | **EXACT:** canonical-serialization quotient map (bencode with sorted keys ⇒ bytes modulo key-order; SHA-256 is the class invariant); dyadic zero-padding completion of Merkle leaves to a power of two; truncated 20-byte hash prefixes as lookup keys (collision domain explicitly 2^160). | This quotient is *serialization equivalence*, NOT quotient-lp feasible-region quotients; no LP duality/Farkas, no incentre geometry, no potential theory anywhere — NO transfer to point-charges/incentre. |
| **S102** | NONE — no exact operator identified. | Domain mismatch (no connectome/bio content). Tool: no hit. |
| **OptiFab** | **EXACT (manual; tool missed):** fixed-rate escape code — 64 shared exponents → 1 base byte + 2-bit offsets iff `max−min ≤ 3`, else raw escape; worst-case size bounded, ~99% measured coverage; streaming decode with O(few-MB) working set + random-access reader = bounded-memory pipeline pattern. | Coverage is empirical (99%), not a theorem; escape rate is model-dependent — falsifiable per artifact, don't generalize. |
| **Aletheia** | **EXACT:** whole-file sha256 round-trip certificate `decode(encode(x)) == x` as negative-control discipline; exhaustive finite enumeration certificate (Q2_0) matching our finite kernel-checked core philosophy; spec-derived reimplementation (zstd decoder from RFC 8878 alone) as audit-from-spec pattern; libtorrent cross-validation = independent-oracle pattern. | No Lean/formal content; C float paths are not exact-rational; tool's `verification_swarm` pillar did not hit lexically — transfers above are manual exact-operator candidates, still requiring audit. |
| **Bayt al-Hikma** | **EXACT:** content-addressed P2P corpus distribution verified against publisher's own hash, piece-by-piece before write; licence-shown-before-download manifest gate; hybrid Ed25519 ∧ ML-DSA-65 release-record conjunction as provenance gate for dataset/model releases. | Alpha: no transport encryption, no external security review, wire formats unstable pre-release; peers see IPs (explicitly not anonymity). Do not build dependencies before first tagged release. |

## 5. Top-3 concrete, falsifiable TWO-WAY contributions (SOP-18)

### Contribution 1 — Ingot v7 grid certificate (SiliQuant ⇄ Foundry/ingot)
- **OUTBOUND (us → dcherrera):** PR to `Foundry/ingot/tests`: an exact-arithmetic (Python `Fraction`, CPU-only) reference oracle for v7 quant-grid recognition and v6 block-delta residuals. Falsifiable checks: (a) for every block the C encoder marks grid-qualified, the rational oracle confirms `c == round(g·s)` for some release-grid point g; (b) negative control — perturb one code off-grid ⇒ encoder must fall back to mode 3 and round-trip sha256 must still match; (c) tie/subnormal scale edge cases against the exhaustive Q2_0 rounding check. Clean under H4_ML_NON_CLAUDE (zero Claude); CLA+DCO required; AGPL compatible with a test-only contribution.
- **INBOUND (dcherrera → us):** the integer residual delta operator + whole-file sha256 round-trip certificate gives SiliQuant a **lossless fine-tune-delta storage format** for our quantized exports (measured 0.45–4.14 bpw on real tunes) and gives Aletheia packaging a concrete exactness gate (bit-exact rebuild, not "close enough").

### Contribution 2 — BEP 52 proof-count conformance certificate (Aletheia ⇄ tensorswarm)
- **OUTBOUND:** PR to `tensorswarm/test`: property-based conformance tests for the §4.2 hash-request validator — uncle count `max(0, proof_layers − log2(length) + 1)`, length power-of-two ∈ [2,512], index alignment, and the 514-piece boundary — cross-checked against libtorrent as independent oracle; plus bencode canonicalization edge cases (duplicate keys, leading zeros, key-sort stability) since the infohash is a *canonical-form* invariant. Falsifiable: any accepted request whose proof libtorrent rejects, or any canonical-form drift changing the infohash.
- **INBOUND:** canonical-serialization quotient + hybrid dual-signature (Ed25519 ∧ ML-DSA-65) release records transfer to Aletheia/Foundation-0 **release signing** and to Bayt al-Hikma **dataset-shard distribution** (verify-before-write, licence-before-download). Their `make fuzz` (ASan+UBSan per parser) is a packaging-hardening pattern we can adopt directly.

### Contribution 3 — Admission-invariant & bit-exactness gate audit (SiliKernels/HoloEmit ⇄ Pantheon)
- **OUTBOUND:** PR to `Pantheon`: a test that exercises the host-admission invariant under concurrent session creation — assert no allocation path bypasses `admitted + r ≤ MemAvailable − reserve` (falsifiable: exhibit one bypass or one silent truncation), and extend the `QWEN35_FUSE=0x37` token-identity gates with a logit-level bit-exactness assertion on the CPU reference (they already claim every-logit identity; make it a CI gate). Runs on our RTX 3080 Laptop (sm_86) — a *new* architecture data point vs their sm_37/TT/Metal matrix.
- **INBOUND:** the refuse-with-typed-numbers discipline (`context_over_budget`, 503 with real KV numbers) and the WATCH/TIGHT/CRITICAL ladder transfer to HoloEmit/SiliKernels resource budgeting on 8 GiB VRAM; the bit-identical-vs-argmax-exact distinction is exactly the cross-backend equivalence gate our kernel work needs (and our own claims must adopt the same precision of language).

## 6. Risks / engagement notes
- All three top repos are **AGPL-3.0** with a **broad CLA** (sublicense + transfer rights). Outbound PRs require CLA roster entry + DCO + SPDX headers; keep contributions test/certificate-shaped to minimize license entanglement. Inbound transfers above are **operators and patterns**, not code copies — clean.
- tensorswarm is pre-release alpha (wire formats unstable); Foundry moves fast (~70 branches, 3 open PRs) — rebase-check before any PR.
- `public-scan` CI rules are unpublished; fork PRs get maintainer-run scans — no internal names/paths in outbound text.
- H4: every contribution touching Foundry/tensorswarm/Pantheon/bootai/BootAI-plugin/swift-sdk is **H4_ML_NON_CLAUDE — ZERO Claude**.

## 7. Evidence manifest
- `gh api users/dcherrera` (profile); `gh api --paginate users/dcherrera/repos?per_page=100&type=owner` (37 repos, all `private == false`).
- `gh api repos/dcherrera/{Foundry,tensorswarm,Pantheon,elimgui,stainless}/{issues,pulls,branches}?state=open` (issues/PRs/branches as recorded above).
- Local reads (≤300-line slices): `dcherrera_Foundry/README.md` (full, 232L), `CONTRIBUTING.md` (L1–80/213), `ingot/README.md` (L1–150), `quantization/README.md` (L1–80/110); `dcherrera_tensorswarm/README.md` (full, ~150L), `docs/protocol.md` (L1–150/393); directory listings of `Foundry/{ingot,quantization}`, `tensorswarm/src`; `Pantheon/README.md` via `gh api repos/dcherrera/Pantheon/readme` (first 120 lines).
- SOP-19: `sop19_interpose.json` (full tool output, guard + 7-pillar matrix + archive nodes).
