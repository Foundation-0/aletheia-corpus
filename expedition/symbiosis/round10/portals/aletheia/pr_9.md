# PR #9: Propose a rule for patterns found without existing theory

- **URL:** https://github.com/Foundation-0/aletheia/pull/9
- **Author:** orda-aska
- **State:** open (merged_at=None, draft=True)
- **Created:** 2026-11-22T04:26:20Z | **Updated:** 2026-11-22T04:26:22Z
- **Base:** `feat/aletheia-v1-framework` (`aa471867b21a0645c3290dea55c46b9732765ae9`) <- **Head:** `proposal/own-terms-first` (`ffa0ed4290d782a945eb4f77e3423195460672d0`)
- **Merge Commit SHA:** `c83e5d4d84beebc886a3fb6cf50bbcbf0551d80f` | **Commits:** 1 | **Changed Files:** 1

## Body

Adds `spec/proposals/OWN_TERMS_FIRST.md`, a proposal for how the method scores a pattern that has no existing theory to compare against.

The proposal splits the work in two. Phase 1 tests a pattern on its own terms: raw source, unseen data, a second instrument. Phase 2 compares it with existing mathematics, later and separately. It also sets rules for judging new symbols by use, and for acceptance by what survives changes of sampling, scale, window and instrument.

Not adopted. The wording of the direction it rests on (the 2026-11-21 guidance to the team) is as the checker understood it. The project owner is asked to confirm or correct it.

Only the one new file is added. Tests pass in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

Related records:
- [continuum essay](https://github.com/Foundation-0/continuum/pull/1)
- [outside check of the eight-way claim](https://github.com/Foundation-0/cave-expedition/pull/5)
- [pre-registered raw-data test](https://github.com/Foundation-0/cave-expedition/pull/6)

A map of the team's symbols and raw-data work is being filed separately on cave-expedition.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


