Thanks @ahrazzle for the thorough verification and clear, actionable review on `8031effa`. Both blocking items are addressed in fast-forward commit `f71edf60dc35e3f773b6c8714291e984edd4561d` (strictly scoped to `studies/expedition-latent-lattice-2611-21608/` and `studies/expedition-songe-distill-governance/`; no edits to `src/`, `tests/`, `blueprints/`, `schemas/`, or `.github/`):

### 1. Narrowed Closure Wording to Standalone Reference/Blueprint Scope
- Added explicit **Scope Boundary (Honest Disclosure)** disclosures and updated every closure phrasing across both studies so all four gates (`validate_hardened_lattice_contract`, `verify_4bank_lattice_flush`, `hardened_clustered_ville_gate`, `evaluate_songe_governance_boundary`) are explicitly documented as **standalone reference/blueprint gates** under `studies/` and **not** wired into `src/`, `tests/`, `blueprints/`, or `schemas/` in this PR (runtime ingress integration belongs in a separate implementation PR):
  - `studies/expedition-latent-lattice-2611-21608/REPORT_R8_1_LATENT_LATTICE.md` (lines 10, 75, 77), `README.md` (lines 3, 5, 18, 44), and `latent_lattice_audit.py` docstrings (lines 33-35, 726-730, 836-838).
  - `studies/expedition-songe-distill-governance/README.md` (lines 3, 5, 7, 17-18, 39-43), `SONGE_DISTILL_AUDIT_REPORT.md` (lines 5, 47, 59-63), and `songe_distill_governance_audit.py` docstrings (lines 359, 456-462).
- Note: the original PR description text referencing "closing `LLLM-WD-01..03`" is likewise superseded by this standalone reference/blueprint scope (and can be updated in the PR body accordingly).

### 2. Hardened `evaluate_songe_governance_boundary` Against Partial, Empty, and Non-Mapping Configs
- Added `REQUIRED_GOVERNANCE_KEYS` (`20` keys) and hardened `evaluate_songe_governance_boundary` in `studies/expedition-songe-distill-governance/songe_distill_governance_audit.py` (lines 432-537):
  - Validates `isinstance(config, Mapping)` first, returning `{"admitted": False, "reasons": ["CONFIG_NOT_MAPPING"]}` on non-mappings (`None`, `[]`, `"not-a-dict"`, `123`) while accepting read-only mappings (`MappingProxyType`), matching `latent_lattice_audit.py`.
  - Records `MISSING_KEY:<key>` for every absent required key and reads all invariant fields via `.get(...)`, so `{}` or any partial config folds missing/invalid keys into refusal reasons with `admitted=False` rather than raising raw `KeyError: 'vocab_clip'`.
- Added regression coverage in `studies/expedition-songe-distill-governance/test_songe_governance_r5.py` (`test_governance_boundary_partial_empty_and_non_mapping_configs_fail_closed` plus tightened input-guard tests) covering non-mappings, `MappingProxyType`, `{}`, dropping every single one of the `20` required keys individually, and hostile values (`None`, `10**5000`, non-ASCII hex).

### Re-Verification Summary (`f71edf60`)
- **4-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) + `PYTHONHASHSEED=42 -I -B`:** Both standalone JSON digests remain bit-identical (`60fbf1b36abbe05b00c20fb267120fa26bc1eae4ab2d4358daceecc1360e14e3` and `ae145338308d52767d4e38ad6341c1a286c702a96412ac5f4d9b57bed71fe47e`); both sealed certificates (`latent_lattice_certificate.json`, `songe_governance_certificate.json`) are unchanged.
- **Study test suites (×4 isolated `-I` modes):** `test_r5_latent_lattice.py` `8/8 OK`; `test_songe_governance_r5.py` `11/11 OK`.
- **Mutation & `BoolOp` strength (`-I -O -B -W error`):** `latent_lattice_audit.py` `91/91` (`100.0%`), `songe_distill_governance_audit.py` `29/29` (`100.0%`), and `evaluate_songe_governance_boundary` AST `BoolOp` `7/7` swaps + `25/25` sub-condition deletions (`100.0%`).
- **Repo regression suite & mergeability:** `PYTHONPATH=src python3 -B -m unittest discover -s tests` -> `58 OK (skipped=1)`; `git merge-tree --write-tree origin/main HEAD` exits `0` against live `origin/main` (`4653d62e`).

Ready for re-review!
