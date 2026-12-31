# PORTAL DIGEST — `peachey2k2/kakko` (LPI-439)

**Excavation date:** 2026-12-31 (UTC) · **Mode:** read-only, public endpoints only · **Working dir:** `scratch/sprint_dec24/portal_lpi439_peachey2k2_kakko/`

## Executive Summary (top 15 lines)

1. **Repo:** `peachey2k2/kakko` @ commit `ae208e7841951a0369cce072087290b14848cdc4` (default branch `master`, the only branch; 4 commits total, created 2026-12-30).
2. **License verdict: OSI-approved MIT** (added in commit `d8ba339`). No NC / no-AI / TDM / restrictive clauses anywhere. Verbatim copy in `raw/LICENSE_COPY.txt`.
3. **Language/LOC:** Rust — 172 LOC `src/main.rs` + 133 LOC `build.rs` + 339 LOC `tests/conformance.rs` (~705 LOC total incl. README/Cargo.toml). Zero dependencies, `#![forbid(unsafe_code)]`.
4. **What kakko actually is:** NOT a C compiler. It is a satire/"joke" program that embeds a **prebuilt static `curl` binary** (downloaded at build time from `stunnel/static-curl` GitHub releases via `build.rs`) into its own executable, ignores **all** input files and flag semantics, and writes that embedded blob to the `-o` output path with mode 0755. README itself admits: *"If your input program is not `curl`, `kakko` will aggressively optimize it into `curl`."*
5. **The "O(1) compilation" claim is vacuously true:** the "zero-read frontend" never opens input files, so runtime is independent of input size — because no compilation happens.
6. **Linux copy-elision technique (the one real systems idea):** page-aligned embedded blob (`#[repr(C, align(4096))]`), then at runtime parses `/proc/self/maps` to locate the blob inside its own image and re-reads `/proc/self/exe` at the computed file offset so the kernel can share whole blocks (btrfs/XFS) instead of copying.
7. **Branches:** 1 (`master`). No non-default branches → no branch diffs (`raw/branch_diffs.txt`).
8. **Open PRs: 1** — #5 "feat: add a port to SQL" (branch `sql-port`, via fork `rathlinus`; a SQLite/recursive-CTE joke port; benchmarks itself at parity with the Rust version). PR #4 (`rathlinus/faster-copy`, kernel copy of output on Linux) is **merged** and is HEAD.
9. **Open issues: 4** — #8 "add kakko to nixpkgs", #3 "add **** level of optimization into curl", #6 "rewrite in blood", #7 a hostile Turkish message ("bak cucuk seni oldururm" ≈ "look, I'll kill your kid") — **moderation flag**.
10. **Stars/forks:** 48 stars, 1 fork, 5 open issues (incl. PR). Repo is ~1 day old.
11. **Interposition (SOP-19) pillar hits: 3/7, all score 1, ALL vocabulary coincidences — no exact-operator transfer under Law 5:**
    - `architecture_silicon` — matched only the term **"kernel"** (OS kernel block-sharing), not any FWHT/Monarch/HoloSphere operator.
    - `optimization_quantization` — matched only **"big-O"** (the vacuous O(1) claim), no quantization/covering/LP operator.
    - `pure_math_formal` — matched only **"big-O"** again, no matroid/curvature/formal-verification operator.
    - `bio_connectome`, `physical_engineering`, `verification_swarm`, `historical_heritage`: no hit.
12. **RAG archive hits surfaced** are generic compiler/verification portals (P196, P818 `anomalyco/blood`, P134 `lsernau/grh-lean`, P346, P063) — none share kakko's actual operator (fixed-artifact emission).
13. **Author graph (SOP-10):** 33 public repos; flagship is `relayouter` (279★, assembly HTTP server) and `0fetch` (30★, x86 asm); rest are Nix configs, Godot plugins, and forks. **No inference/kernel/quantization/compiler-sibling repos.** One flag: `sunbird` (fork) is a Discord "phoenix unlocker" tool — ToS-violating category, noted neutrally.
14. **Top falsifiable next audits (route per H4 — triage-level → fast tier; deep supply-chain → strong tier; exact H4 tier names not visible to this agent, assumed mapping):**
    - **A1 (supply-chain, strong tier):** `build.rs` downloads the embedded `curl` blob over HTTPS with **no checksum/signature pinning** — hash-verify the embedded blob against the official `stunnel/static-curl` release asset for 8.24.0; a silent blob substitution would be undetectable by the test suite (tests only check `curl --version` output).
    - **A2 (behavioral, fast tier):** run `kakko -O3 hello.c -o out` on a non-curl program and diff `out` against the embedded blob — confirms output is input-independent (expected: identical bytes).
    - **A3 (provenance, strong tier):** audit the third-party `stunnel/static-curl` musl binaries being embedded/redistributed under MIT — provenance and integrity of the actual payload.
15. **Verdict:** satire repo with one genuine (if minor) systems technique (self-image block-share copy elision). **No exact-operator overlap with any of the 7 pillars** — all interposition hits are Law-5 vocabulary coincidences. Low research value; moderate supply-chain hygiene value (A1).

---

## 1. SOP-9 — Repo Metadata, License, Branches, PRs, Issues

Raw captures: `raw/repo_meta.json`, `raw/branches.json`, `raw/open_prs.json`, `raw/open_issues.json`, `raw/LICENSE_COPY.txt`, `raw/branch_diffs.txt`. Clone: `./repo/` @ `ae208e7`.

| Field | Value |
|---|---|
| Description | "A blazingly fast C compiler, thousands of times faster than clang/gcc" |
| Language | Rust (primary); satirical self-description |
| Stars / forks | 48 / 1 |
| License | **MIT (OSI-approved, permissive)** — verdict: no restrictive/NC/no-AI/TDM clauses |
| Default branch | `master` (only branch; HEAD `ae208e7`) |
| Created / pushed | 2026-12-30T18:44:59Z / 2026-12-30T20:09:01Z |
| Homepage | none |

**Commits (master, 4 total):** `ae208e7` Merge PR #4 (rathlinus/faster-copy) ← `18100af` "feat: let the kernel copy the output on Linux" ← `d8ba339` "Add MIT License" ← `94ee03e` "init".

**Open PR #5** ("feat: add a port to SQL", head `sql-port` via fork `rathlinus`, stacked on merged #4): ports the joke to SQLite — "The compiler is a SQLite database with curl in a blob, and a recursive CTE parses the command line." Claims parity performance (22.80 ms vs 22.79 ms Rust master). Not merged; branch not present in this repo's branch list.

**Open issues:** #8 nixpkgs request; #3 "add **** level of optimization into curl"; #6 "rewrite in blood"; #7 hostile Turkish message (moderation flag, see line 9 above).

## 2. Deep Code & Architecture Inventory (T^0)

Full tree (8 files, no docs/ dir, no benchmarks/ dir, no kernels/):
```
.gitignore  Cargo.toml  Cargo.lock  LICENSE  README.md  build.rs  src/main.rs  tests/conformance.rs
```

### Code-vs-claims inventory

| Claim (README) | Code reality |
|---|---|
| "C compiler … O(1) compilation complexity" | **False as a compiler.** No parsing, no codegen. Input files are never opened ("Zero-read frontend: never wastes syscalls opening input files", `src/main.rs:156`). Output is a constant blob → O(1) is vacuous. |
| "Compiles all 169 .c files of curl in ~18 ms" | Technically true but meaningless: it writes the prebuilt curl binary regardless of inputs. The 169 input filenames are counted, never read. |
| "100% conformance: 6/6 integration tests" | Tests exist and are real (`tests/conformance.rs`, 6 tests) but test that the output *is curl* — they confirm the satire, not compilation. |
| "-O0, -O3, -Ofast produce bit-for-bit identical output" | True — trivially, because output never depends on flags. All flags are accepted and discarded (`src/main.rs:150-153`). |
| "Zero external crates, forbid(unsafe_code)" | True (`Cargo.toml` has no dependencies; `src/main.rs:1`). |
| "Pulls official static curl at compile time via build.rs" | True (`build.rs`): downloads `https://github.com/stunnel/static-curl/releases/download/{version}/{asset}` for 8 OS/arch combos, extracts with `tar` or python3 fallback, embeds via `include_bytes!`. **No checksum pinning** (see audit A1). `CURL_BIN` env var allows local override. |
| "Deterministic builds / standalone under `env -i PATH=\"\"`" | True for the kakko binary itself (embedded blob); tests verify. |
| Known limitation | README honestly states: *"If your input program is not curl, kakko will aggressively optimize it into curl."* |

### Exact mechanism (the actual implementation)

1. `build.rs` (133 LOC): picks release asset by `CARGO_CFG_TARGET_OS/ARCH`, downloads via `curl`→`wget`→`python3 urllib` fallback chain, extracts the `curl`/`curl.exe` member, caches, copies to `$OUT_DIR/curl.bin`.
2. `src/main.rs`: `static PRELOWERED_ELF: &PageAligned<[u8]> = &PageAligned(*include_bytes!(concat!(env!("OUT_DIR"), "/curl.bin")));` with `#[repr(C, align(4096))]`.
3. CLI loop: handles `-o`, `-h/--help`, `-v/-V/--version`, consumes values of 16 known flags, **silently discards every other `-flag`**, counts non-flag args as "input files" (never opens them). Errors only on: no input files, missing `-o` value, output write failure.
4. `emit()`: on Linux, `open_prelowered_elf()` parses `/proc/self/maps` to find the mapping containing the blob's address, computes the file offset, opens `/proc/self/exe`, seeks, and `std::io::copy`s the blob range (kernel block-share on btrfs/XFS); then writes any remainder and `chmod 0755`.
5. Tests (`tests/conformance.rs`, 339 LOC): CLI flags; compile-and-verify curl `--version`/`--help`/bad-flag; **live HTTP GET against a local TCP server** using the "compiled" output; `-O0` vs `-Ofast` byte-equality; empty-`PATH` execution; and a benchmark that downloads the real `curl-8.24.0.tar.xz`, builds it with `./configure && make -j`, and asserts kakko is >100× faster (it does no work).

### Bugs / edge cases / notes

- **Supply-chain:** no hash/signature verification of the downloaded blob in `build.rs` (audit A1).
- **Satire issues #6/#7** ("rewrite in blood", Turkish threat) indicate troll interactions; repo is actively moderated-by-ignoring.
- **PR #5 SQL port** is a genuine (joke) alternative implementation using SQLite recursive CTEs — worth a look only as satire, not research.
- No obvious memory-safety bugs (forbid(unsafe_code) holds); the `/proc/self/maps` parsing has `?`-based early returns that silently degrade to plain write on any parse failure (graceful fallback, fine).

## 3. Bare-Operator Extraction (SOP-19 Stage A → Stage B)

**Stage A (domain-stripped, as fed to the interposer):**
> A command-line tool that accepts arbitrary flags with no semantics, never opens or reads any input files, and writes a fixed pre-built binary artifact to a caller-specified output path then sets executable permission bits. The artifact is embedded into the tool's own executable at build time via compile-time byte inclusion, after an HTTPS download of a third-party prebuilt release. On Linux it locates the embedded byte range inside its own running image by parsing the process memory map and re-reading its own executable file at the computed offset, so the kernel shares whole blocks instead of copying. Claimed constant-time (big-O 1) behavior with respect to input size because input is never read; output bytes are identical regardless of any flag combination or input content.

**Stage B (canonical bare operators):**
1. `emit_fixed_blob(output_path)` — ignore stdin/argv-inputs; write constant byte string; `chmod 0755`.
2. `embed_at_build_time(third_party_artifact, https_download, no_checksum)` — compile-time byte inclusion of a downloaded binary.
3. `self_image_locate_and_copy()` — parse `/proc/self/maps` → compute file offset → read `/proc/self/exe` range → kernel block-share copy elision.
4. `accept_and_discard_all_flags()` — argv validation-free flag consumption.
5. Claimed complexity: O(1) in input size (vacuous; input never read).

## 4. SOP-10 — Author Public Repo Graph (`isPrivate==false`, 33 repos)

Raw: `raw/author_repos.json`. Highlights:

- **Systems/assembly flagship:** `relayouter` — "minimal, multi-process, super fast http server written in assembly" (**279★**); `0fetch` — tiny x86-asm fetch tool (30★).
- **C/C++ toys:** `world-machine-odin` (C), `vulkan-stuff` (C++), `linked-lists-vs-dynamic-arrays` (C, 4★), `raylib-voxel-game`, `ascii-puzzle-game`.
- **Nix ecosystem:** `nixpkgs-weekly`, `nixos` (dotfiles, 9★), `tack` (flake-like TOML pins), `godot-devshell`.
- **Games/plugins:** `break-nihility` + `break-nihility-bin` (incremental-game big-number plugins, GDScript), `oniki` (bullet-hell RPG), `etanks`, `GodotSTG`.
- **Forks:** `nushell`, `sunbird` (Discord "phoenix unlocker" — ToS-violating category, flagged neutrally), `tack`, `kickstart.nvim`, etc.
- **Relevance to our 7 pillars:** none. No inference, kernels, quantization, compilers (beyond the kakko satire), math, physics, or verification siblings. Author profile: assembly/systems tinkerer with satire humor. `kakko` fits the pattern of `relayouter`/`0fetch` (extreme-performance claims in esoteric languages) taken to absurdity.

## 5. SOP-18 — Nested-Link Excavation

Raw: `raw/outbound_links.txt`. All outbound URLs are curl infrastructure — **no papers, no arXiv, no blogs, no companion repos, no HF links**:

| Link | Class | Signal |
|---|---|---|
| `github.com/stunnel/static-curl/releases` (+ per-asset download URLs) | depth-1, **high** | Source of the embedded payload binary — the actual "compiler backend". Supply-chain audit target (A1/A3). |
| `curl.se/download.html`, `curl.se/download/curl-{version}.tar.xz` | depth-1, medium | Official curl source used by the benchmark test. |
| `curl.se/docs/install.html` | depth-1, low | Benchmark baseline instructions. |
| `http://127.0.0.1:{port}/` | local test | Live HTTP GET test server. |

Depth-1 DAG: `kakko → stunnel/static-curl (payload)` and `kakko → curl.se (source + docs)`. No further nested links of research signal.

## 6. SOP-19 — Turn-0 Interposition Results

Raw: `raw/interpose_kakko.json` (full JSON). Command run CPU-only, `python3 -I -B`, read-only against `cartography/epistemic_rag.sqlite`.

| Pillar | Hit | Score | Matched terms | Law 5 verdict |
|---|---|---|---|---|
| Architecture & Silicon (HoloSphere/SiliKernels/HoloEmit/SiliSense) | yes | 1 | `kernel` (OS kernel, from block-share copy) | **Vocabulary coincidence — NO exact-operator transfer.** No FWHT/Monarch/spectral/kernel-compute operator present. |
| Optimization & Quantization (SiliQuant/Weft) | yes | 1 | `big-o` (vacuous O(1) claim) | **Vocabulary coincidence — NO transfer.** No covering/quantization/LP/minimax operator. |
| Pure Math & Formal (math0/quotient-lp/incentre/point-charges) | yes | 1 | `big-o` | **Vocabulary coincidence — NO transfer.** No matroid/curvature/formal-certificate operator. |
| Bio & Connectome (S102 MaleCNS etc.) | no | 0 | — | N/A |
| Physical & Manufacturing (OptiFab etc.) | no | 0 | — | N/A |
| Verification & Governance (Aletheia/CS-*) | no | 0 | — | N/A |
| Historical & Foundational (Bayt al-Hikma) | no | 0 | — | N/A |

RAG archive hits (generic, none operator-matching): P196 (HDF CRITICAL EXPONENT audit), P818 (`anomalyco/blood` self-hosting compiler), P134 (`lsernau/grh-lean`), P346 (on-device micro-model fleet), P063 (real-hardware vs mocked-test gap). **Conclusion: kakko shares no exact operator with any active pillar. Law 5: all 3 hits rejected as transfer candidates.**

## 7. Suggested Ledger Snippets (for canon writer — NOT applied)

Per instructions, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` and `verification/AUDIT_LOG.md` were **not** touched. Suggested snippets:

```markdown
### LPI-439 portal: peachey2k2/kakko @ ae208e7841951a0369cce072087290b14848cdc4
- Type: satire/joke repo ("C compiler" that embeds prebuilt static curl and ignores all inputs). MIT license (OSI).
- SOP-9: 1 branch (master), 1 open PR (#5 SQL joke port, fork rathlinus), 4 open issues (#7 hostile Turkish message — moderation flag).
- SOP-10: 33 public repos; flagship relayouter (279★, asm http server); no pillar-relevant siblings.
- SOP-18: outbound links = curl.se + stunnel/static-curl only (payload supply chain).
- SOP-19 interposition: 3/7 pillar hits, ALL Law-5 vocabulary coincidences ("kernel"=OS kernel, "big-o"=vacuous O(1)); NO exact-operator transfer to any pillar.
- Follow-ups: A1 build.rs downloads embedded blob with NO checksum pinning (supply-chain audit, strong-tier route per H4); A2 input-independence confirmation run (fast tier); A3 stunnel/static-curl payload provenance audit (strong tier).
- Research value: low. Supply-chain hygiene value: moderate (A1).
```

## 8. Integrity Hashes

- SHA-256(`raw/interpose_kakko.json`): see `raw/interpose_kakko.json.sha256`
- SHA-256(`PORTAL_KAKKO_DIGEST.md`, content above this line): see final line of this file.

**SHA-256 raw/interpose_kakko.json:** `6cc777e75d7a3d8b03dd07dbdf4de4be05913c0bb81e05c464ff175041c883c3`
**SHA-256 PORTAL_KAKKO_DIGEST.md (all content above this line):** `73e3aca772ca99ff4334829e4cdf0d01ff409fca62a893cdcb310cd4a38492a1`
