# Summary — Paper Compilation V1

- Deliverables in `paper_abc_peel/`: `PAPER_DRAFT_V1.md`, `PAPER_OUTLINE_AND_CLAIM_MATRIX.md`, `paper.tex`, this summary.
- Draft word count: 4,083 words (target 3,500–5,500). Sections: Abstract, 1 Intro, 2 DAG audit + trust taxonomy, 3 Four-Arrow Spine, 4 Full-Norm Interface + Brownian–Gram, 5 abc Tightening + Optimality Wall, 6 Arithmetic Unlocks, 7 Cross-Domain Verdicts, 8 Open Horizon, Appendix A Ledger.
- Claim counts by provenance tag (37 total, identical in draft Appendix A, claim matrix §3 and `paper.tex` ledger):
  - [Verified Lean 4]: 16 (V1–V16)
  - [Conditional Lean 4]: 4 (C1–C4; C1 = `at70` under `Few p`, `p > 1800`)
  - [Analytic Derivation]: 9 (A1–A9; incl. Eq. (A), Gram/Dirichlet, Legendre duality, stages 74/72, syzygy criterion, Eq. (G))
  - [Verified Obstruction]: 8 (O1–O8)
- Axiom list for all compiled rows: `[propext, Classical.choice, Quot.sound]`, zero `sorry`.
- Open slots awaiting Strikes 1–5 (all still compiling; no receipts landed at write time):
  1. Strike 1 — Erdős large-prime `#977` / Eq. (G): rows A7; stays [A] until receipt.
  2. Strike 2 — `at70` unconditional attempt: row C1; stays [C] until receipt.
  3. Strike 3 — `sparse_overlap` / `four_uniform` / `factorial_three_high`: row A8; stays [A].
  4. Strike 4 — Brownian–Gram Dirichlet-energy Lean proof + Gaussian GHZ/SSA peel: rows A1–A2; stays [A].
  5. Strike 5 — Meta-Primitives / Puzzle-Artwork synthesis: §8 reflective slot; no formal claim attached.
- Update rule: on each receipt, retag the row, refresh counts here and in Appendix A, replace the §8 slot note.
- LaTeX cleanliness: `paper.tex` (amsart, microtype, booktabs/longtable ledger, theorem/proposition/remark/conjecture environments) passed static checks — balanced environments and braces, no stray underscores in text mode (`\rep` uses `\detokenize`), no accent-command clashes, `Erd\H{o}s` escaped, `\scriptsize` p-column ledger with path-prefix convention to prevent overflow. No TeX engine is installed on this machine, so a full `pdflatex` compile was NOT run; please compile once locally to confirm.
- Hygiene: no internal tracking identifiers and no host paths appear in any deliverable; all references are relative (`repo/src/...`, `astra_unlocks/...`).
