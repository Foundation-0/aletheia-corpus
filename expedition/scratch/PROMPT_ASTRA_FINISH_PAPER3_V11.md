Finish compiling and finalizing AlphaXiv Paper #3 (`v1.1`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/`.

Context:
- The complete v1.0 blinded audit is already written at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md` (`B1`–`B4` + `N1`–`N6`).
- Partial v1.1 work and exact scripts are staged in `/var/tmp/fcq_v11.N0KConPe/` (check all files there first so zero work is redone!).

Strict Rules:
- Zero AI/model/vendor/CLI names or internal tracking IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`) or `[REDACTED_SECRET:unix_home_path]` host paths anywhere in `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, or `paper.pdf`.
- Author: `Ahraz Arifuddin`. Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` discipline (crisp, direct mathematical prose, British spelling consistent with the manuscript, zero hype/fluff).
- Resolve EVERY SINGLE blocking finding (`B1`, `B2`, `B3`, `B4`) and minor finding (`N1`, `N2`, `N3`, `N4`, `N5`, `N6`) from `BLIND_AUDIT_ALPHAXIV_ALLR_FCQ_V1.md`:
  - `B1`: State Theorems 6.1/6.2, abstract, and metadata accurately for the recursively defined $L_m = [w^m]\log H$ uniformly for all $p \ge 5$, and scope the explicit classical Bernoulli–Eisenstein identification $L_m = B_{2m}E_{2m}/(2m(2m)!)$ strictly to $1 \le m \le 10$ (weight $\le 20$).
  - `B2`: State the cusp valuation gap after division by $p$ as $\ge 2$ (not "exactly 2"), and explicitly exhibit the exact $p=23$ witness distinguishing depth splitting $(-1, 2)$ (gap $3$) vs derivative splitting $(-1, 1)$ (gap $2$).
  - `B3`: Separate the uniform derivative splitting from the explicit depth-splitting deduction and specify coefficientwise lattice divisibility cleanly.
  - `B4`: Define the special seed independently via $\Phi(t e^{-t/2}H(t^2))=e^t$ (unit branch), separate the formal flow from the proposed bivariate evaluation, and state the exact ladder hypotheses cleanly.
  - `N1`–`N6`: Fix weight-zero projection wording, slice/root hypotheses, §8 16-placeholder / 107-audited-declarations accounting, Raney 1960 citation (`94(3), 441–451`), Jacobi 1829 book entry, Andrews–Rose year + DOI, valuation macro subscript rendering, running title / witness table width (no overfull clipping!), $k=21$ explanation, and `METADATA.json` (sync abstract + MSC `11F33` instead of `11B39`).
- Write the updated `paper.tex`, `paper.md`, `references.bib`, and `METADATA.json` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/`.
- Compile `paper.pdf` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/` via `tectonic` (`tectonic -X compile paper.tex` or `tectonic paper.tex`, saving log to `tectonic.log`). Verify `exit 0`, zero unresolved references (`??=0`, `[?]=0`), page count, and inspect `pdftotext` for layout/clipping sanity.
- Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.tex` and `paper.md` (`PASS`, 0 leaks/paths).
- Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/paper3_v11_repair_receipt.txt` with: status, `B1..B4` + `N1..N6` checklist, `paper.pdf` byte size + SHA-256 + page count, `tectonic` exit code + `??`/`[?]` counts, and `aletheia audit-check` result.
