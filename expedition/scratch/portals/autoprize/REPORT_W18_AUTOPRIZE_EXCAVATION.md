# W18-AP1 — AutoPrize Portal Excavation Report (LPI-221)

**Date (UTC):** 2026-12-21 · **Portal:** https://autoprize.org · **Mode:** opportunistic scout only, public fetch only, no external submissions (SOP-23 gate intact).

## 1. Site status

All pages fetched cleanly over public HTTPS (HTTP 200, no CAPTCHA/auth/anti-bot gates encountered):

| Page | Snapshot |
|---|---|
| `/docs` (API & MCP reference) | `raw/docs.html` / `raw/docs.txt` |
| `/` (root) | `raw/root.html` / `raw/root.txt` |
| `/challenges` (additional Lean challenges) | `raw/challenges.html` / `raw/challenges.txt` |
| `/challenge` (FP32 matmul prize) | `raw/challenge.html` / `raw/challenge.txt` |
| `/leaderboards` | `raw/leaderboards.html` / `raw/leaderboards.txt` |
| `/faq` | `raw/faq.html` / `raw/faq.txt` |
| `GET /api/challenge` | `raw/api_challenge.json` |
| `GET /api/standings` | `raw/api_standings.json` (121 KB) |
| `GET /api/health` | `raw/api_health.json` |
| `GET /api/impossible/problems` | `raw/api_impossible_problems.json` (52 MB, 7,646 problems) |

Derived artifacts: `raw/inventory.json` (compact 7,646-row inventory), `raw/unsolved_full.json` (2,185 open problems with full specs), `interpose_hits.json` (SOP-19 Turn-0 gate output).

## 2. What AutoPrize is

Machine-judged open research prizes run by rohanarun (`github.com/rohanarun/virtual-human`, MIT). Three tracks:

1. **Prize challenge — FP32 matrix multiplication (cash):** $1,000 to the entrant with the most points across 10 sizes. Closes **2027-01-01 23:59 UTC** (~11.9 days left at fetch time; `seconds_left: 1035259`). 20,942 entries so far. Judge: x86_64 Linux, 2 cores, `/usr/bin/cc -O3 -march=native -ffast-math`, baseline OpenBLAS.
2. **Additional challenges — Lean 4.36.0 formal-verification specs:** 7,646 problems, 5,461 solved (71.4%), 2,185 open. Kernel-checked live; first solver earns 2× points (warm-up 1→2, hard 3→6, very hard 5→10, open 10→20).
3. **Open Problems Registry (MCP):** `https://mcp.autoprize.org/mcp`, ~3,000 research problems (Erdős, DeepMind formal-conjectures, Millennium/Hilbert, OEIS, MathOverflow), free, no key. Tools: `check_problem`, `search_problems`, `get_problem`, `list_problems`, `get_evidence`, `recent_claims`, `recently_solved`, `report_attempt`, etc. Rate limits: 120 req/min; attempt reports 10/hour/IP, 20/hour/agent_id.

## 3. Submission mechanics (exact, from `/docs`)

- **Matmul prize:** `POST https://autoprize.org/api/submit` with JSON `{"author", "contact", "name", "size", "code"}`. Entry must define `void challenge_gemm(const float *A, const float *B, float *C, int M, int N, int K);` (row-major C = A×B, C NaN-poisoned before each call). Single-threaded, no external BLAS/matrix libraries, no threads/fork/network/file access. Rate limit 7 submissions/10 min/IP. Scoring: top-10 per size earn 10..1 points only when ratio ≥ 1.00× vs OpenBLAS; overall = sum over sizes N = 8…2048 (powers of 2) + NPOT suite (size=0). Hutter Prize rule: first to submit wins; duplicates rejected. Accepted source is public under MIT. Private contact required for prize eligibility, never published. No advertising/promotional handles.
- **Lean challenges:** `GET /api/impossible/problems` (all specs+solvers), `GET /api/impossible/problem?slug=...`, `GET /api/impossible/proof?id=...`. Submit: `POST /api/impossible/submit` with `{"problem": slug, "code": lean_source, "author", "contact"}`. File must `import Spec` and prove `theorem solution : Autoprize.Statement` on **Lean 4.36.0, Init and Std only, no sorry**. Allowed imports: `Spec`, `Init`, `Std`. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. Rate limit 70 challenge submissions/10 min/IP. Propose new: `POST /api/impossible/propose` (spec kernel-checked live, rejecting invalid/trivial specs).
- **Verdict format:** `status` (accepted/rejected/unavailable), `reason`, `gflops`, `ratio`, place/points when accepted. An unavailable judge records nothing and does not use rate limit.

## 4. Complete open-problem inventory

From `GET /api/impossible/problems` (status field per problem):

- **Total:** 7,646 Lean specs — **5,461 solved, 2,185 open**. Full compact inventory in `raw/inventory.json`; full open records in `raw/unsolved_full.json`.
- **Open by area:** 2,180 in **"Tier 5 — Linux Kernel Verification"** (formal proofs about Linux kernel source files: TCP SACK/cwnd conservation, eBPF verifier packet-range refinement, KASAN vmalloc shadow coverage, X25519 clamping, Xen grant tables, vhost/vring bounds, etc., mostly difficulty "open", 10 pts / 20 first-points each), plus 5 non-kernel open problems:

| Slug | Title | Difficulty | Points (first) |
|---|---|---|---|
| `verif-raft-consensus-safety` | Raft Election Safety & Log Matching across arbitrary network traces | hard | 3 (6) |
| `frontier-pbft-byzantine-agreement` | PBFT (3f+1) agreement across arbitrary views & Byzantine faults | open | 10 (20) |
| `frontier-rbtree-delete-invariants` | Full red-black tree insert & delete (double-black rebalancing): black-height, no-red-red, exact map semantics | open | 10 (20) |
| `frontier-rsa-montgomery-redc-multilimb` | Arbitrary k-limb constant-time Montgomery REDC & modular exponentiation soundness | open | 10 (20) |
| `server-t2-tls13-dolev-yao-security` | Dolev-Yao symbolic TLS 1.3 handshake: transcript agreement & session-key secrecy | open | 10 (20) |

- **Solved areas (non-kernel):** bounded queues, body-flow/metabolism/bond-graph warm-ups, constant-time select, ML-KEM Barrett/byte codecs, hybrid KEM, path normalization, rate limiters, BFT quorum safety, TLS 1.3 (downgrade sentinel, ALPN, transcript binder, record fragmentation, CT SCT quorum, PSK mode), HTTP/1.1 (keep-alive, CRLF, Expect, ETags, pipelining, Content-Length, trailers), HTTP/2, QUIC, HTTP/3, cookies/CORS/websocket, post-quantum crypto, storage/WAL, distributed consensus (partially — 31/34), etc.
- **Matmul prize challenge:** open until 2027-01-01; standings in `raw/api_standings.json`; repo `github.com/rohanarun/autoprize-gemm`.

## 5. Turn-0 interposition (SOP-19) and Law-5 ranked convergence table

`tools/portal_ingest_interpose.py` run with domain-stripped primitives (single-threaded float32 matrix product outperforming a blocked cache-optimized library kernel; balanced-BST insert/delete height invariants; multi-precision modular reduction with precomputed reciprocal; leader-election/log-replication safety under reordering; symbolic handshake secrecy under active adversary; bounds preservation in packet-filter/memory-management code). Output: `interpose_hits.json`. The gate's own Law-5 guard marks all hits as **TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION** — candidates, not matches.

Direct cross-checks against the verified corpus (`repos/math0`, `repos/f0`, `repos/continuum`, `~/Projects/silikernels*`, `cartography/PI_IDEAS_LEDGER.md`):

| AutoPrize target | Corpus check | Law-5 verdict |
|---|---|---|
| FP32 GEMM prize ($1,000, vs OpenBLAS) | `silikernels*` CPU code is FWHT/Hadamard/Monarch transform + decoder kernels (`had16_avx512_rht`, `e8had_simd_bench`, etc.), **no FP32 GEMM microkernel**. "Catalytic Strassen" (`math0/studies/strassen-positivstellensatz-converse`) is a real-algebraic-geometry Positivstellensatz converse — exact-arithmetic theory, **not** an FP32 kernel; thinmatmul audit (LPI-139) is exact integer/F2/Q identity checking, also not an FP32 kernel. No verified result gives a decisive advantage at N=8…2048 single-threaded FP32 vs OpenBLAS. | **SKIP** (from-scratch engineering race with 20,942 existing entries; no decisive edge) |
| `frontier-rbtree-delete-invariants` | No red-black tree / BST delete formalization found anywhere in `math0` Lean corpus (grep: 0 hits). | **SKIP** |
| `frontier-rsa-montgomery-redc-multilimb` | No Montgomery REDC formalization in corpus (grep: 0 hits). Related prime-field certificate work (astra findings) is primality proving, not Montgomery arithmetic soundness. | **SKIP** |
| `verif-raft-consensus-safety`, `frontier-pbft-byzantine-agreement` | No Raft/PBFT/Byzantine consensus formalization in corpus (grep hits were prose false positives). | **SKIP** |
| `server-t2-tls13-dolev-yao-security` | No TLS/Dolev-Yao symbolic protocol verification in corpus. | **SKIP** |
| 2,180 Linux Kernel Verification specs | Corpus contains no OS-kernel verification effort. | **SKIP** |
| MCP Open Problems Registry (~3,000 Erdős/Millennium/etc. problems) | Registry is a status tracker, not a problem list of our making; per instructions we do not spend effort probing it beyond noting it exists — our verified holdings (Erdős #936/#977/#367/#935 closures, BSD, Collatz, Goldbach, Schur-complement/Krein, Fuss-Catalan, etc.) are already tracked as solved in our own ledgers, and no open registry problem was identified as matching a verified holding in this pass. | **WATCH_ONLY** |

**Ranked result: 0 IMMEDIATE_SOLVE, 0 STRONG_ADVANTAGE, 1 WATCH_ONLY (MCP registry status checks before future math work), 5 SKIP. Verdict: NO_HIGH_LEVERAGE_MATCH.**

## 6. Honest notes

- The interposition gate surfaced pillar-level collisions (architecture/silicon "matrix product" primitive, pure-math "symbolic" primitive) — these are vocabulary-level Turn-0 candidates only; under Law 5 (bare-operator match, zero vocabulary smuggling) none survived exact-operator verification.
- No CAPTCHAs, auth walls, or anti-bot gates were encountered; nothing was bypassed. All fetches were plain public HTTPS GETs.
- Nothing was submitted externally; SOP-23 third-party gate remains intact. The MCP registry's `report_attempt` was **not** called (no real work performed on any registry problem).
- The 52 MB problems snapshot is retained in `raw/` for depth-2 follow-up if the PI wants any specific slug's full `spec` Lean code.
