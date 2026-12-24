# Wave 1 Fast Recon — LPI-145 / LPI-146 / LPI-147 (FULL REPORT)

**Date:** 2026-12-18 (UTC) · **Mode:** strictly read-only vs remote repos; no git repo modified, no PR submitted.
**Governing SOPs:** SOP-9, SOP-10, SOP-18, SOP-19, SOP-23.
**Artifacts in this dir:** `gemini_blog.html`, `gemini_blog_text.txt`, `gemini_blog_links.txt`, `sop19_gemini_proof.json`, `roam_code_README.md`, `cops_README.md`, `cops_repo/` (shallow read-only clone @ `8c3717b`).

---

## LPI-145 — Google Research: "Mathematical proof discovery with Gemini"

**URL:** https://research.google/blog/mathematical-proof-discovery-with-gemini (dated December 18, 2026; Aranyak Mehta for the Cogentic Team, Google Research).

### Key claims (8 result areas, all "verified by human experts or formally machine-checked end-to-end in Lean 4")

System: **Cogentic** — multi-agent orchestration around Gemini models (Gemini 4 Argon / Carbon / Neon). Team: Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, Di Wang.

| # | Area | Claimed advance |
|---|------|-----------------|
| 1 | Cohen–Lenstra heuristics (with Carlo Pagano) | First new exact case since 1971: average **5-torsion pinned to exactly 2**; second-moment bound for 3-torsion |
| 2 | Integer factoring & discrete log | First **proven** L_N[1/3] algorithm (matches NFS heuristic exponent; proven bound stuck at L_N[1/2] since 1992); first subexponential **deterministic** factoring L_N[3/4]; discrete log small-characteristic n^O(log n) → n^o(log n) (12-yr barrier) |
| 3 | Approximate Nash equilibrium | Polynomial-time **1/5-approximation** for two-player games (was 1/3, recently ~0.31; biggest improvement in ~20 years) |
| 4 | Fictitious play convergence | T^(−1/3) → T^(−Θ(1/√N)); exponentially many rounds as games grow (Karlin 1959; concurrent Abernethy–Lazarsfeld–Wibisono) |
| 5 | **Erdős–Hajnal conjecture for all paths** | P5 solved 2023; Gemini proved **P6** (verified by Junehyuk Jung & Joonkyung Lee), then **independently all P_k** plus spiders, birds, sawtooths, brooms, small trees — concurrent with **Tung H. Nguyen's** proof of all paths |
| 6 | Graph edge reconstruction (Harary 1964) | Broke Müller's 1977 Ω(n log n) density barrier (49 years) down to **1000n** linear edges |
| 7 | Log-rank conjecture | Broke √r barrier (Lovett O(√r log r) 2014/16; Sudakov–Tomon O(√r) 2023) → **r^(1/2−ε)** |
| 8 | Polynomial sample compression for VC classes | O(d²·2^d) → **O(d² log² d)** (Floyd–Warmuth 1995 conjecture, polynomial version; with Warmuth & Moran) |

Stated practices: Lean 4 formal verification wherever possible; human-readable exposition; explicit credit for concurrent human work.

### Every outbound link of interest (SOP-18)

- **Cogentic paper:** https://arxiv.org/abs/2609.40324
- **Project website:** https://sites.google.com/view/cogentic
- **google-deepmind/superhuman** (repo): `FutureMath/Erdos-Hajnal/Erdos_Hajnal.pdf`, `cohen_lenstra/average_5_torsion.pdf`, `cohen_lenstra/second_moment_3_torsion.pdf`
- **google-research/google-research `cogentic_research_papers/`** (7 PDFs): `bimatrix_nash_equilibrium`, `deterministic_factoring_l34`, `discrete_logarithm`, `edge_reconstruction`, `fictitious_play_convergence`, `integer_factorization`, `logrank_conjecture`
- arXiv result papers: `2610.05317`, `2610.08768`, `2610.24887`, `2611.25011` (plus background refs `1306.1877`, `1306.4244`, `1503.06960`, `2204.11525`, `2311.18524`, `2312.15333`)

### Convergence with our ecosystem

- **Erdős problems:** direct — Erdős–Hajnal for all paths (result #5) sits in the same problem family as our `Foundation-0/math0` Erdős PR wave (e.g. math0#172 Nesetril–Hajnal strong colourings) and Google's own `google-deepmind/superhuman/FutureMath/Erdos-Hajnal/`. No direct mention of `lsernau/abc-lean` or `Foundation-0/math0`.
- **Lean 4 machine-checked proofs end-to-end** — same verification posture as our pure-`Init` Lean 4.36.0 certificate track (S21h/S192).
- **Multi-agent orchestration for proof discovery (Cogentic)** is architecturally adjacent to Aletheia's swarm; the SOP-19 interposition scored **4/7 pillars hit** (pure_math_formal score 4 via `formal_lean_certificate`, `asymptotic_complexity_constructivity`, `spectral_inertia_duality`; historical_heritage, physical_engineering, verification_swarm score 1). Output: `sop19_gemini_proof.json` (schema `aletheia.turn0_interpose.v1`).
- Note: result #2 (proven L_N[1/3] factoring) directly overlaps `1337isnot1337/integer-factoring` (see LPI-146B).

---

## LPI-146A — `Cranot/roam-code`

**Metadata (gh api, read-only):** Python · **Apache-2.0** · 518★ / 51 forks · created 2026-02-09 · pushed 2026-12-18 · latest release **v14.4.0** (2026-12-18) · 14 open PRs (mostly dependabot bumps) · branches: `main`, `work/first-use`, `fix/import-probe-unknown`, 6 dependabot branches.

**Exact capabilities:** "Local codebase intelligence CLI + MCP server for AI coding agents": SQLite code graph, **28 languages** (tree-sitter / tree-sitter-language-pack), **288 CLI commands**, **259 MCP tools** (17 in default `core` preset), change-safety gates, audit evidence, zero API keys, local-first. Python ≥3.11; deps: `click>=8`, `tree-sitter>=0.23` (+ language pack), optional `fastmcp>=2,<4` for the MCP server. Install footprint: pip package `roam-code` on PyPI; local SQLite index (default `~/.roam/`). Docs: roam-code.com/docs; language coverage in `docs/language-support.md` (Lean support **not confirmed** — tree-sitter-language-pack coverage should be checked before relying on it for `.lean` files).

**Author `Cranot` public repos (SOP-10):** roam-code plus a large set of awesome-lists, `agi-in-md` (146★, "cognitive prisms"), `agentskb-mcp` (9★), `a-evolve`, terminal-bench leaderboard logs, etc. Nothing math/Lean-specific.

**Aletheia weaving assessment:** Strong candidate to replace slow `rg` sweeps for **symbol navigation / impact analysis** inside Aletheia-owned codebases (SOP-20 context-budget symbol queries: callers, definitions, change impact) and as an **MCP server** for agent sessions. License Apache-2.0 = clean. Caveats: Python-only tooling target ( Lean graph queries would need tree-sitter lean grammar verification), SQLite index build cost per repo, and 259 MCP tools is heavy footprint — a scoped `core` preset (17 tools) is the sane integration path.

---

## LPI-146B — `1337isnot1337/cops`

**Metadata:** Python · **license: null — NO LICENSE FILE in repo (quarantined per SOP-23 ground rules: issues-only / license-clarification, 0 copied code)** · 38★ / 4 forks · created 2026-12-03 · pushed 2026-12-18 · latest release **v0.15.0** · 3 open issues, 1 open PR (#15).

**What cops does (source read, shallow clone @ `8c3717b`, ~11.2k LoC Python in `src/`):**
"Compact OPerationS" — **137 one-token shell commands** for coding agents (git, GitHub, SSH, files, JSON, Linux). Numbered command IDs (add 500 for JSON output, e.g. `529`), token-efficient output (file path once per match block, counts + one example), **AST-based Python symbol reads** (commands 27/28/29 via `cops_symbol.py`: read function bodies by name, list declarations, git-revision diffs of single definitions), compact pytest reporter (`cops_pytest_agent`, pytest11 entry point), agent mail (IDs 170–178), token-usage comparison (`56 before.jsonl :: after.jsonl`), checked-patch preparation (`52`), native C17 formatters + portable Python ZIP. Claimed: 67.4% fewer tokens on prepared patches (cached-input driven).

**Author `1337isnot1337` (= Cinna Davis) other public repos (SOP-10) — major convergence:**
- **`solved-conjectures`** (Lean, **268★**, "math drop, curated by OpenAI Codex and Cinna Davis", pushed 2026-12-18) — **we hold a PI-approved standing authorization (2026-12-13) to act on maintainer directives there** (see UPSTREAM_PR_QUEUE.md ground rule 2; our PRs #2577, #2599 shipped).
- `alpoge-lean-deobfuscated` (Lean, annotated Alpöge–Anonymous–Claude abc proofs)
- `integer-factoring` (deterministic factoring bounds — **overlaps LPI-145 result #2**)
- `erdos-99`, `collatz`, `conway-99`, `quasi-riemann`, `matrix-mult-bounds`, `3-SAT`, `verifier` (Lean proof reruns with Comparator + nanoda), `riemann-hypothesis-minimal` (37★), `riemann-hypothesis-solved`, `alpoge-rh-replay`, `sextics`, `open-math-agents`, `scientific-correctness`, `mcp_agent_mail_rust`.
- New since last sweep: heavy Lean/math activity across all of these in the last week.

**Open PRs/issues on cops:** PR #15 "Find indexed C and C++ definitions even when the name has callers"; issue #16 "Benchmark: cops raised total tokens on 4 coding agents"; issue #10 "Notes from trying cops with Claude Code"; branches `improve/indexed-native-symbols`, `perf/workloads`, `bench/frame-tomlkit`.

**(a) Weaving into Aletheia:** cops' one-token command layer + compact pytest + token accounting maps directly onto our multi-CLI pipeline and SOP-20 context-budget control; `cops_symbol` AST reads complement our symbol navigation. **BUT license is `null` → quarantine: local evaluation only, license-clarification issue first, zero copied code into Aletheia.**
**(b) Contributions back to cops:** (1) **Lean support is the concrete missing feature** — commands 27/28/29 are Python-AST-only; indexed symbol navigation over `.lean` files (declarations, theorem bodies, `#print axioms` context) is a natural extension we could propose ( Lean/Aletheia-derived improvement); (2) compact test reporter currently pytest-only — a `lake build`/leanchecker quiet-mode variant is the Lean-side counterpart; (3) issue #16 token-regression benchmark data could be reproduced with our R4 harness. Any contribution gated on license clarification first.

---

## LPI-147 — Upstream Contribution Audit

### `google-deepmind/formal-conjectures`
- Apache-2.0 · Lean **v4.34.1** + mathlib v4.34.1 (lakefile.toml; NOTE: we build Lean 4.36.0 — toolchain compat check required) · **Google CLA required** · CONTRIBUTING: formalize open conjectures from Milestones / AMS-label issues / unassigned "new conjecture" issues; statement-only formalisations welcome; AlphaProof-assisted accuracy review.
- **Collision check:** our only PR is **#10780** (OEIS/54767, OPEN, ahrazzle) — zero other ahrazzle/Foundation-0 PRs. No collisions for new, different-file PRs.
- Queue leads already logged: `erdos_561` exact theorem (settled by rleshner/erdos-561; 0 Lean PR yet), `OpenQuantumProblems/23.lean` literal `sorry` lemmas, `Arxiv/2607.27197/MaxwellConjecture.lean` (our point-charges n=6 counterexample), `Wikipedia/BorsukConjecture.lean` (incentre-lattices#121 unlinked).

### `facebookresearch/atlas-lean`
- **License NOASSERTION** (Apache-2.0 + **No-ML-training rider**) → **permanent QUARANTINE** per queue policy (ideas-only inspection, 0 copied lines). Lean **v4.36.0**, mathlib + CSLib + Physlib v4.36.0; Meta CLA required (`guard` check); agent-driven workflow via AGENTS.md; dependency-graph pages in `graph/`.
- **Collision check:** zero ahrazzle PRs. **`atlas-lean#41883`** (" Prove deterministic augmented singular-value rejection, independent Gaussian Hadamard tails, and exact-point multiplicative-noise linearization") is **CLOSED**, authored by `akiezun` — the Hadamard Gaussian-tail space is already claimed; avoid duplicate PRs there.

### Top 6 upstream PR candidates (verified/near-ready, collision-checked)

| # | Candidate | Source of verification | Target repo | Status / gate |
|---|-----------|------------------------|-------------|----------------|
| 1 | **OEIS A357583 Kurkov recursion row polynomials (Bell-number case + general integer sequences)** — Lean proof already in math0 `Frontier/OEIS/A357583.lean` (`#math0_settles`, standard axioms only) | math0 `results/oeis-a357583/` | `google-deepmind/formal-conjectures` (OEIS-link pattern proven by #10780) | READY_TO_STAGE; Google CLA + v4.34.1 compat check |
| 2 | **Erdős #616 & #644 machine-checked regime closures + exact obstructions** (Lean 4.36.0 + dual exact oracles) | math0 PR #188 (OPEN) | `google-deepmind/formal-conjectures` statement/solution sync | READY_TO_STAGE |
| 3 | **All-r Fuss–Catalan quasimodular Lagrange–Burgers hierarchy (A355350/A355360)** | math0 `results/oeis-all-r-fuss-catalan-quasimodular/` + commits `b4ae088`/`d012f2d` | `google-deepmind/formal-conjectures` OEIS link | READY_TO_STAGE |
| 4 | **Weierstrass–Eisenstein all-primes p² cusp congruence + exponential identity** | math0 commit `98cc62a` | `google-deepmind/formal-conjectures` | READY_TO_STAGE |
| 5 | **Černý n=8 max 34 + trifference bounds (F≤190/81+3(5/6)^n, T(5..7)=10,13,16)** | queue row (results/cerny-two-positions, research/cerny-conjecture) | `google-deepmind/formal-conjectures` | **NEEDS_VERIFICATION first** |
| 6 | **Strassen positivstellensatz converse** (math0 PR #106 merged) / **Delsarte–Schur echelon** (`echelon-delsarte-schur-lean4`) | math0 merged PRs | `facebookresearch/atlas-lean` — **BLOCKED by license quarantine**; fallback: formal-conjectures | HOLD (atlas) |

Also queued from prior cycles: `erdos_561` exact theorem, `OpenQuantumProblems/23.lean` sorries, MaxwellConjecture n=6, BorsukConjecture linking — all formal-conjectures targets. Upcoming `lsernau/abc-lean` (Apache-2.0, active) Erdős corollaries remain a follow-on wave.

---

*Read-only recon complete. No remote repo modified; no PR opened. All `gh api` calls were GETs; the cops clone is a disposable shallow copy under scratch.*
