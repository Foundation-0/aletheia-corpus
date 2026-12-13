# Wave-3 Manuscript Assembly Receipt (`sleep_paper`)

- **Scope:** Folded live Part-2 smooth `WT-NREM` results (`Moissanite-Labs/siliquant#165`, `bfbb008b`, `sha256:d6df13bd9136`) and two new `N0` citations (`arXiv:2612.01389` GHA, `bioRxiv:10.64898/2026.10.11.757684` Bazhenov REM E/I pruning, `sha256:300966621d3f`) into the living AlphaXiv manuscript alongside `bi0#4`, the 4-layer theory, `siliquant#164`, `math0#102`, and the 7 comparative non-mammalian sleep operators:
  - Gibbs ringing eliminated (`global_max_abs <= 1.4219` across `10/10` configs vs. `2.2969`); AM--GM bound `<= 0.8173 <= 1.001`;
  - BF16 `wt_safe_1` (`1e-2, 0.75`) clears `<= 0.05` (`KLD 0.04752`, `-42.41%` vs. uniform, `-68.93%` vs. rand-SPD), with honest `null_unif_aggr` (`0.694 < 0.946`) caveat;
  - 4-bit RTN reverses Part-1 failure (`0.47453 -> 0.45929`, `-3.21%`; `6/16 -> 5/16` prompt caveat); 3-bit RTN `-34.90%` (`PPL 467.26 -> 137.77`); bit-width law $a^*(b) \propto 4^{-b}$ confirmed live (`5.0x` shift `1e-2 -> 5e-2`);
  - `P1c`/`P2`/`P3`, MoE scale-up, and Lean Families 5–8 marked `[Pending live experiment]` / `[Planned/Pending]`.
- **Deliverables & SHA-256:**
  - `PAPER_DRAFT.tex`: `461f82045f36c852234151425107bc00f78f980bcab618e77fc3684fb5ee9717`
  - `PAPER_DRAFT.md`: `1bc68b98ac16015e26f39ded36b91942ea85ef5dca34448437c84d87c9990170`
  - `REFERENCES.bib`: `f44578d4d16a494ff9e65317c42367a21fa303b5c78938ea443d0f590051e321`
  - `EVIDENCE_LEDGER.md`: `601360f622ffa81188874c68224a0e557110780327503387ff4742b5f19c8587`
- **Checks (`rg` & Structural):** `62/62` `\cite` keys resolved (`0` missing/unused), `15` labels / `8` refs (`0` missing), balanced LaTeX envs; `RG_EXIT=1` (`0` internal IDs, `0` local host paths, `0` AI/CLI/auditor names, `0` secrets).
