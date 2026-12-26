# Nested Portals Summary — recon 2026-12-18 (SOP-10/SOP-18, read-only; repo/ untouched)

## 1. MIT portal: https://math.mit.edu/~drew/alpoge-anon-claude/ (HTTP 200, fetched 2026-12-18T21:57Z)
- "Verification of the Alpöge et al. Lean proofs": independent checks by Andrew Sutherland (MIT); page last updated 2026-12-16 16:08 UTC. All checks finished.
- Source: 41 statements announced by Levent Alpöge 2026-12-07; 14 tarballs received 2026-12-12; readable edition on GitHub. Lean v4.34.1 + Mathlib d13f23b7; 15 projects; 100,327 modules / 14,579,190 lines; all 41 statements proved by 59 theorems in 56 proof files; 62 further theorems (60 standalone); 11 "bridges" files relating statements to Formal Conjectures.
- Verification: 8 checks per target (448 checks) + 50 whole-closure replays, all pass, only Lean's 3 standard axioms; 12 edits in 13 files (proofs only, no statements changed) so independent checkers get through.
- Changed vs Dec 14: RFC 3161 timestamp sets 20261215T190939Z, 20261216T082607Z, 20261216T164410Z (Digicert + Sectigo); GitHub repo created 2026-12-16T13:55Z, last push 2026-12-16T17:28Z (commit 91ea0fd9, final names). NO new ABC/Vojta/Mordell/unified release today (Dec 18) — latest activity anywhere is Dec 16.
- Key URLs: statements https://alpo.ge/statements_only.tar.gz (69,913 B; 41 .lean files, downloaded); paper https://alpo.ge/remark.pdf (245,114 B, downloaded); repo https://github.com/AndrewVSutherland/alpoge-anon-claude ; pages …/timestamps/index.html, …/edits.html, …/projects/01…15 (torsion/Lang-Silverman/Shafarevich → Zilber–Pink).
- Local copies in alpoge_site/: index.html, timestamps.html, edits.html, statements_only.tar.gz, remark.pdf, timestamps_README_*.txt.

## 2. Sibling: https://github.com/lsernau/grh-lean
- "A short Lean 4 proof of the Generalized Riemann Hypothesis" (RH + GRH for Dirichlet L-functions). Created/pushed 2026-11-25, single commit 72fead102f; 1,364 stars; 14 open issues, 1 open PR (#14 CI).
- Two Lake projects: grh/ readable ~300,000 lines (src/Lib 495 + src/New 306 files), grh-compact/ ~76,000 lines; five theorems incl. riemannHypothesis; axioms propext, Classical.choice, Quot.sound only.
- Toolchain Lean v4.35.0, Mathlib 56a00585. Based on Levent Alpöge's proof (https://alpo.ge/remark.pdf). Status: machine-checked only; no mathematician review; no paper.
- Noteworthy issues: #8 "A singular commit?", #5 "Someone posted your thesis version on the Internet.", #7 security review blocked at inventory, #9 "decisive premise is a zero statistic (Z → E → Landau)".

## 3. https://github.com/lsernau/abc-lean (created TODAY 2026-12-18T20:50Z; single commit 6b1a33c1 "Initial release" 20:35Z)
- "A Lean 4 proof of the ABC conjecture and several related conjectures" (Luke Sernau): readable rewriting of the same Alpöge et al. release verified at the MIT portal; standard Mathlib statement forms, one tree, 3 standard axioms only.
- Toolchain Lean v4.36.0, Mathlib fc4f59e5; 39 files in src/Theorems (Abc, AbcNumberField, Riemann, Vojta, BombieriLang, Mordell, Szpiro, ZilberPink, …) plus Statements.lean, Challenge.lean, comparator.json.
- Exact relationship: all three portals derive from one source — the Alpöge et al. Lean release (announced Dec 7, tarballed Dec 12). grh-lean (Nov 25) is the earlier readable rewrite of Alpöge's GRH proof (remark.pdf); abc-lean (today) is the readable rewrite of the full 41-statement release, and its ATTRIBUTION.md says its Mellin/Laplace outline followed grh-lean's proof plus Montgomery–Vaughan Lemma 15.1 — so grh-lean is abc-lean's direct predecessor.

## 4. GitHub search (2 queries, 2026-12-18; no rate-limit issues)
- owner:lsernau → exactly 2 repos: grh-lean and abc-lean; no other siblings or forks.
- "abc-lean in:name" → lsernau/abc-lean plus unrelated older ABC repos (ghostofpokemon/lean-abc-true-almost-always, conao3/lean-abcbound etc.); no forks of the Alpöge release found.
