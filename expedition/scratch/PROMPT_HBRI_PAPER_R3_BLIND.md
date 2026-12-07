You are performing an independent read-only pre-publication diff review of a staged manuscript update before public release.

Inspect every file in your current working directory using `read_file`:
1. `diff_a03a612b_to_77c519cb.patch` (full commit diff under review)
2. `SHA256SUMS` (sorted SHA-256 manifest of the repository)
3. `paper/references.bib`
4. `paper/main.tex`
5. `PAPER.md`

Verify strictly and adversarially against the files you read:
- **Bibliography and citation integrity:**
  - Confirm `wu2026rsinfer` (`arXiv:2612.05815v1`) uses the exact title *RSInfer: Re-architecting LLM Serving Engines for Fast, Safe, and Accountable Self-Improvement* consistently in `paper/references.bib` and `PAPER.md`.
  - Confirm `cheng2026platoskey` uses *Plato's Key* without invented subtitles in `paper/references.bib` and `PAPER.md`.
  - Confirm `ladybug2026` (`https://blog.ladybugmem.ai/post/ladybug-memory/`, *Graph Based Continuous Learning*, `Ladybug Team`) and `latentpedia2026` (`https://latentpedia.org/`, *Latentpedia — Open Knowledge in Latent Space*, `Ladybug Memory`) are cleanly separated without conflated URLs, invented author names, or broken citations across `paper/references.bib`, `paper/main.tex`, and `PAPER.md`.
  - Confirm 1-to-1 parity between all `\citep`/`\citet` keys in `paper/main.tex` and entries in `paper/references.bib` (zero missing keys, zero unused keys, balanced braces), and confirm every entry in `PAPER.md` References is cited in the `PAPER.md` body.
- **LaTeX formatting:**
  - Confirm `tab:exactq_sep` in `paper/main.tex` is cleanly wrapped in `\resizebox{\linewidth}{!}{...}` with matching braces, `%` line endings, and `\end{tabular}%\n}\n\end{table}`.
- **Scope and manifest integrity:**
  - Confirm the patch modifies ONLY `PAPER.md`, `paper/main.tex`, `paper/references.bib`, and `SHA256SUMS` (zero edits to any code, proofs, benchmarks, or Lean/Python sources).
  - Confirm `SHA256SUMS` lists all 17 non-manifest files cleanly in sorted order with valid 64-hex digests and updates only the digests of the 3 edited text files.
  - Confirm zero host paths, secrets, internal IDs, or copy-paste errors were introduced.

Report ONLY findings directly verified in the files you read:
1. `P0: <N> | P1: <N> | P2: <N>`
2. `Verdict: CLEAR_FOR_PUBLIC_RELEASE` or `FIX_REQUIRED`
3. Brief line-referenced check table covering each item above and any remaining observations.
