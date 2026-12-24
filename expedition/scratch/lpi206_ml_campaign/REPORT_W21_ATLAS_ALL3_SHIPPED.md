# W21 Atlas abc bundle: all 3 PRs shipped (2026-12-21)

Canonical library/MathlibExt/NumberTheory/AbcConjecture.lean SHA-256:
8437b3c1c25fba48bb61b992f40c80d213b93d7bf818f6c93634df735f7e5d45
(cmp and sha256sum identical in atlas-clean-59229, atlas-wt-59231, atlas-clean-59233;
chan2023powerful.bib and granville2002abc.bib identical between 59229 and 59231)

| PR | Branch | Pushed head | mergeable |
|---|---|---|---|
| 59229 | feat/erdos-936-977-364-from-abc | 9dff85177324333f053a5d6bfbb38f106fe51df1 | MERGEABLE |
| 59231 | feat/erdos-367-935-393-from-abc | 9c788a52fd7412759cfaff009ebee6473899b43f | MERGEABLE |
| 59233 | feat/fermat-catalan-beal-from-abc | a6117e4dea1ec26ad131fdac0f52a7030bb585e9 | MERGEABLE |

All three are OPEN on facebookresearch/atlas-lean, pushed to the ahrazzle fork with explicit
--force-with-lease (old remote heads c91688eb47, c2b547eb572, 7082116683).

## Checks
- 59229: scripts/check.sh preflight ran to completion, rc=0 (log /tmp/preflight_59229.log, 4m32s).
- 59231, 59233: AbcConjecture.lean synced, git diff touched only the 3-line docstring,
  lake build MathlibExt.NumberTheory.AbcConjecture rc=0, git diff --check clean, commit amended
  with Ahraz Arifuddin as author and committer.
- verify_apros_gate.py --dupes on the 4 FINAL_*.md files: rc=0, 0 failure(s), 0 warning(s).
- Em dash and CLA grep on the 4 payload files: zero matches.

## Comments posted
- 59229: https://github.com/facebookresearch/atlas-lean/pull/59229#issuecomment-7905683697
- 59231: https://github.com/facebookresearch/atlas-lean/pull/59231#issuecomment-7905684798
- 59233: none (the head push only syncs the docstring trim)

## Notes
- 59231 has 4 commits above main, not 1; the amend went into the tip commit (Credit sources...).
- 59231 title was changed to the DRAFT_ATLAS_59231_REPLY.md title.
- scripts/check.sh preflight was run only on 59229. The 59231 and 59233 bodies carry their earlier
  preflight claims; this sync changed only a docstring in AbcConjecture.lean.
