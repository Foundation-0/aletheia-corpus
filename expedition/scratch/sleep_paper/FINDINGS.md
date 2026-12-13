# Wave-5 Manuscript Assembly Receipt (`sleep_paper`)

- **Scope:** Folded `Moissanite-Labs/siliquant#168` (`52c913d98b29`, `sha256:b6814fe62ae9`, `238/238` mutants killed) cached-Cholesky `Nanbeige4.3-3B` Part-2b results into the living AlphaXiv manuscript:
  - `P2a` `VERIFIED`: `REM(eps*=0.30, k=64)` lowers BF16 PPL `31.7334 -> 31.2269`, `KLD 0.02225 <= 0.05`, `9/16`, `DreamAmp -9.58%`, `AdvAmp -10.71%` (beating both rank-64 nulls);
  - `P2b` `VERIFIED`: `eps 1.0 -> 2.5` triggers an `11.01x` KLD cliff (`0.1391 -> 1.5312`), PPL `31.03 -> 92.88`, `AdvAmp -46.1% -> +363.5%` sign-flip;
  - `P1c` `FALSIFIED` (Layer-2 unification proof): `WT-NREM` ahead of `PC-WSC+DRQ` loses at 4b (`0.2011` vs `0.1945`) & 3b (`1.6641` vs `1.1570`) by double-counting $(H+aI)$; emergent `rem_only(0.30) + 4b PC-WSC+DRQ` composes cleanly (`+0.00281` KLD, `DreamAmp -10.0%`, `AdvAmp -3.6%`);
  - `torpor_freeze` `PARTIAL` (3b `2.2396` vs `3.9491`; 4b BF16 RMSNorm absorbs `2%` scalar `0.0305` vs `0.0503`, active wins 4b RTN `0.4583` vs `0.4748`), `P3_braid` `FALSIFIED`, `zero_drift` `VERIFIED`; `Qwen4-35B-A3B` H200 tagged `[In progress]`.
- **Deliverables & SHA-256:**
  - `PAPER_DRAFT.tex`: `faca3da4cb4c77bbc8b39f70de09c3df81b4fb2e974372e4c51484f127b92596`
  - `PAPER_DRAFT.md`: `9d351a81076511c3059400c4cc205679276ebd8f76c1ce9f7d31090cb5bedca3`
  - `REFERENCES.bib`: `ad120d58b10efbd27beb8e061d48d655ace94a4748bbc3e06d8db1056ba86714`
  - `EVIDENCE_LEDGER.md`: `78a567bfbc1e0fb3b845f1879eb6f4793f77f69397edb508ef7151f933791c4d`
- **Toolchain & Hygiene (`rg`):** `command -v pdflatex tectonic latexmk xelatex lualatex` = none installed locally (verified structurally: `64/64` `\cite`, `17/17` labels, `10/10` refs, balanced envs); `RG_EXIT=1` (`0` internal IDs, `0` local host paths, `0` AI/CLI/auditor names, `0` secrets).
