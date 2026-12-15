[Blinded Independent Mathematical & Scientific Peer Audit — Manuscript Package]
You are an independent, adversarial mathematical referee conducting a blinded pre-submission audit.
Do NOT reference any external systems, tools, vendors, or workflow labels. Judge ONLY the mathematical soundness, epistemic honesty, citation integrity, reproducibility claims, and LaTeX/prose quality of the files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/` against the primary scripts/evidence in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/`.

Audit Checklist (finish within 6 minutes):
1. Read `paper.tex`, `paper.md`, `references.bib`, and `METADATA.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`.
2. Cross-check key quantitative claims, theorem statements, hypotheses, axiom/formalization boundaries, and negative controls against `FINDINGS.md`, `WHY_PEEL_AND_UNLOCKS.md`, `ASTRA_SELF_METAREFLECTION.md`, `BalaSupercongruence.lean`, `HypAtiyahSutcliffe.lean`, and `verify_genus1_asd_s34.py` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/`.
3. Apply the 5 Strict Reliability Checks:
   - Exact object & prior-art lock (are Bala, Coster, Osburn-Sahu-Straub, Wentao Li, DiscoCharlie, Svrtan, Tarlowski accurately distinguished and cited? Any `PR #343` vs `34346` or `655/659` confusion?).
   - No overclaiming of formalization scope (does the paper honestly distinguish the finite/algebraic Lean cores — `14+9` theorem axiom checks vs `40` helper declarations — from the full written / computer-assisted universal theorems?).
   - No overclaiming of conjectural results (is the all-$r$ genus-1 CM ASD recurrence for $s \in \{3,4\}$ clearly marked proved at $r=2$ and verified on `192` exact cases / conjectural for general $r \ge 3$?).
   - Mathematical accuracy of every displayed equation, threshold (`[5.36351384, 5.36351385)`), negative control (`c = -27/4`, unconstrained `F = -237988544`, `16,295` negatives in degrees `19-23`, `2,019,607` positive terms), and `p=5` base-class claim mod `5^(R+2)`.
   - Zero internal jargon/IDs, zero host filesystem paths, valid JSON, balanced LaTeX environments, all `\cite` keys present in `references.bib`.
4. Emit a structured blinded referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V2.md` with:
   - Verdict: `PASS` | `PASS_WITH_MINOR` | `FAIL`
   - `BLOCKING` issues (numbered, exact file + line + required fix — `0` if none)
   - `MINOR` issues (numbered, exact file + line)
   - Verification table checking each major quantitative & scope claim.
5. Write a <=10-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_blind_audit_alphaxiv_v2_receipt.txt`.
