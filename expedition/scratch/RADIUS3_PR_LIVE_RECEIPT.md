# Live Upstream PR Receipt — `79jke/radius-three-parity#1`

- **PR URL:** `https://github.com/79jke/radius-three-parity/pull/1`
- **State / Mergeable:** `OPEN` / `MERGEABLE`
- **Base / Head:** `79jke/radius-three-parity:main` <- `ahrazzle:fix/kernel-alternating-and-fourth-rule`
- **Head Commit SHA (`headRefOid`):** `8c2661929b5494a979aa2356872c4c956c1ad80b`
- **PR Title:** `Kernel-check Alternating.lean and formalize the fourth bond-toggle rule (erase21) with four-rule switching`
- **Upstream Repo Metadata:** `isPrivate: false`, `licenseInfo: MIT`, `0` prior open PRs

## Pre-Submit Verification & Audits
- **R1 Report (`verification/reports/AUDIT_RADIUS3_PR_R1_DEC05.md`):** `sha256:385ece13e1923737c4096f91636c6d03a095a308d9c2fe744171980a5932dbe9` (`FAIL` `0|1|9` — Lean code `0 P0 | 0 P1`, prose `P1-1` only)
- **R2 Report (`verification/reports/AUDIT_RADIUS3_PR_R2_DEC05.md`):** `sha256:fe771df359911d5a44938e1874487b008d81751608a363205445e1271fcd1fd0` (`PASS` `0|0|2`)
  - Initial R2: `hermes` `deepseek/deepseek-v4.1-flash-1017` (`213.3s`, **`PASS`** `0|0|2`) + `claude` `claude-sonnet-5-5` (`84.1s`, **`PASS`** `0|0|4`)
  - Final R2b byte-exact confirmation: `hermes` `deepseek/deepseek-v4.1-flash-1017` (`92.0s`, **`PASS`** `0|0|0`) + `claude` `claude-sonnet-5-5` (`53.7s`, **`PASS`** `0|0|2`)
- **R2 Verbatim Critiques (`scratch/BLIND_AUDIT_RADIUS3_PR_R2_CRITIQUES.md`):** `sha256:f86b9e879c6229cddc058cfd273256912da3b62faeed8a59c376106cb8bde826`
- **Final PR Draft (`scratch/PR_DRAFT_RADIUS3_PARITY.md`):** `sha256:1cc9cf3c3f941ab8546ceeeff565ad08ce2a0cf82aea9eac9d7b9d2c96bb71a0` (`aletheia audit-check PASS`)
- **Final Posted PR Body (`scratch/PR_BODY_RADIUS3_FINAL.md`):** `sha256:4abbd14cfd22955b1ffdd016f164d6057e83ae5d259f45a8feb491a36aa907eb` (`aletheia audit-check PASS`, `6,685 B`, `42 L`)
- **Host Lean `v4.19.0` Re-Check (`8c266192`):** `lake build` `RC=0`; `-DwarningAsError=true` `RC=0` (`0` warnings) on `Alternating.lean`, `FourRuleSwitching.lean`, `Theorem.lean`; `19`-decl `#print axioms` exact.
- **Snapshot Cleanup:** `SNAP_GONE=1` (`$HOME/.cache/aletheia-snaps/radius3_pr_r2_audit/` deleted and verified absent).
