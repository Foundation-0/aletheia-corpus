# EXEC SUMMARY — Wave 1 Recon LPI-145/146/147 (2026-12-18, read-only, 0 PRs opened)

## LPI-145 — Google Research "Mathematical proof discovery with Gemini" (Dec 18, 2026, Cogentic team)
- Cogentic multi-agent system on Gemini 4 models; all results human-verified or **machine-checked end-to-end in Lean 4**.
- 8 results: Cohen–Lenstra 5-torsion avg = exactly 2 (first exact case since 1971); **proven** L_N[1/3] factoring + deterministic L_N[3/4]; poly-time **1/5-approx Nash**; fictitious play T^(−Θ(1/√N)); **Erdős–Hajnal for all paths P_k** (+spiders/birds/brooms; concurrent Tung H. Nguyen); edge reconstruction 1000n ( broke Müller 1977 barrier); log-rank r^(1/2−ε); sample compression O(d² log² d).
- Outbound links (SOP-18): Cogentic paper **arXiv:2609.40324**; site sites.google.com/view/cogentic; **google-deepmind/superhuman** (`FutureMath/Erdos-Hajnal/Erdos_Hajnal.pdf`, cohen_lenstra PDFs); google-research `cogentic_research_papers/` (7 PDFs); arXiv 2610.05317 / 2610.08768 / 2610.24887 / 2611.25011.
- Convergence: Erdős–Hajnal overlaps our math0 Erdős wave + Google's own FutureMath; Lean-4-checking posture matches our pure-Init 4.36.0 track; proven factoring overlaps `1337isnot1337/integer-factoring`. No direct mention of abc-lean/math0.
- SOP-19 interpose done → `sop19_gemini_proof.json` (4/7 pillars hit, pure_math_formal score 4).

## LPI-146A — Cranot/roam-code
- Python ≥3.11, **Apache-2.0**, 518★, v14.4.0 (Dec 18). Local code-graph CLI + MCP: SQLite index, 28 languages (tree-sitter), 288 CLI cmds, 259 MCP tools, zero API keys.
- Weaving: replaces slow `rg` sweeps for SOP-20 symbol/impact navigation; MCP `core` preset (17 tools) is the sane integration. License clean. Lean support unconfirmed — verify tree-sitter lean grammar before relying on it for `.lean`.

## LPI-146B — 1337isnot1337/cops (= Cinna Davis)
- Python, **NO LICENSE FILE (license: null → QUARANTINED: evaluate locally, license-clarification issue first, 0 copied code)**. v0.15.0, 38★.
- What it is: 137 one-token shell commands for agents; AST-based Python symbol reads (cmds 27/28/29); compact pytest reporter; token accounting (67.4% savings claim); agent mail; ~11.2k LoC in `src/` (read via shallow clone `cops_repo/`).
- Author's other public repos (SOP-10) — big convergence: **solved-conjectures** (Lean, 268★ — we hold PI standing authorization 2026-12-13 for maintainer-directed work there; our #2577/#2599 shipped), alpoge-lean-deobfuscated, integer-factoring, erdos-99, collatz, conway-99, verifier, riemann-hypothesis-minimal, open-math-agents.
- Weave (a): token-efficient command layer for Aletheia multi-CLI pipeline — gated on license.Contribute back (b): **Lean symbol navigation for cmds 27/28/29 (currently Python-AST-only)** + `lake build` quiet-mode counterpart to compact pytest; issue #16 token regression reproducible with our R4 harness.

## LPI-147 — Upstream audit
- **formal-conjectures**: Apache-2.0, Google CLA, Lean **v4.34.1** (we use 4.36.0 — compat check needed). Only our PR: #10780 (OEIS/54767, OPEN). Zero collisions.
- **atlas-lean**: license **NOASSERTION (Apache-2.0 + No-ML-training rider) → permanent quarantine**; Lean v4.36.0, Meta CLA. Zero ahrazzle PRs. **#41883 (Gaussian Hadamard tails) already CLOSED by akiezun — avoid that space.**

### Top 6 PR candidates (collision-checked)
1. OEIS A357583 Kurkov/Bell row polynomials (Lean proof in math0) → formal-conjectures (pattern of #10780) — READY.
2. Erdős #616 & #644 regime closures (math0#188) → formal-conjectures sync — READY.
3. All-r Fuss–Catalan quasimodular A355350/A355360 → formal-conjectures OEIS link — READY.
4. Weierstrass–Eisenstein all-primes p² cusp congruence (math0 @98cc62a) → formal-conjectures — READY.
5. Černý n=8 max 34 + trifference bounds → formal-conjectures — NEEDS_VERIFICATION first.
6. Strassen positivstellensatz converse / Delsarte–Schur echelon → atlas-lean BLOCKED (quarantine); fallback formal-conjectures.

Full details: `FULL_RECON_LPI145_147.md`. Artifacts: `sop19_gemini_proof.json`, `gemini_blog_*`, `cops_repo/`, READMEs.
