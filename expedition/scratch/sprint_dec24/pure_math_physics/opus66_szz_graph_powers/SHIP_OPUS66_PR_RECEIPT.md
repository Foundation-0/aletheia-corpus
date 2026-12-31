# Ship Receipt: slow-factorial-graph-powers PR

## PR
- URL: https://github.com/Foundation-0/math0/pull/526
- Branch: feat/slow-factorial-graph-powers
- Commit: 4c0f8c2f69e73e9f13dc39fa337efcc12d60b845
- #54 comment: https://github.com/Foundation-0/math0/issues/54#issuecomment-8245145241

## P2 edits applied
- P2-1 (MANUSCRIPT.md:242): "distinct" inserted; clause on parallel edges, injective fraction 1-o(1) at a=N/log N, unchanged (N!)^{2-o(1)} bound.
- P2-2a (MANUSCRIPT.md:224): V(G_J) = T_J ∪ S minimality sentence added.
- P2-2b (MANUSCRIPT.md:232): h(s) nondecreasing / dominant term at s=(r-1)b sentence added.
- P2-3 (verify_szz_powers.py:459): comment now "Past the turning point (maximizer j=68; non-dyadic k=67)."
- Hygiene: em dashes replaced (MANUSCRIPT.md:200, SUMMARY.md:27-28); #3658 deduplicated to 1 per file.

## Source re-verification
- run_r4.py --write: PASS; --check: PASS (receipt True, sums True)
- mutate: 74/74 KILLED, 0 survived/misattributed/inconsistent
- sha256sum -c: 6/6 OK; __pycache__: 0

## Fresh-clone verification
- sha256sum -c: 6/6 OK, RC=0
- run_r4.py --check: PASS, RC=0
- 3x R4 verify (-I -B, -I -O -B, -I -B -W error): all RC=0, byte-identical stdout
- stdout SHA-256: 60e46702b63846626a729f50148ac852c1a61cf344150369608c7060ee4fa3c4
- stderr: empty all modes; mutate: 74/74 KILLED; __pycache__: 0

## CI (PR #526)
- Analyze (actions): pass; Analyze (python): pass; CodeQL: pass; RC=0

## apros gate (--dupes --strict)
- Staged: README.md 0/0, PROVENANCE.md 0/0, MANUSCRIPT.md 0 fail (13 A8 warnings), SUMMARY.md 0 fail (4 A8 warnings)
- PR body local + live: 0/0
- #54 comment local + live: 0/0

## Leak grep (staged tree)
- 0 unauthorized hits (opus|astra|claude|codex|gemini|mistral|vibe|qwen|aletheia|LPI-|EXP-|SOP-|KG-|AUDIT-|[REDACTED_SECRET:unix_home_path]|—|–|@)

## Cleanup
- STAGING_DELETED_OK
