# PR #6: Pre-register a raw-data test of the four-transformations claim

- **URL:** https://github.com/Foundation-0/cave-expedition/pull/6
- **Author:** orda-aska
- **State:** open (merged_at=None, draft=True)
- **Created:** 2026-11-22T03:44:55Z | **Updated:** 2026-11-22T03:44:55Z
- **Base:** `main` (`a126bfdf9ee58285039299e5dccade3918f7efa5`) <- **Head:** `outside/continuum-four-transformations-prereg` (`24d7757309b5b6b7b5179be2a65387af58fd5f9b`)
- **Merge Commit SHA:** `b8a39117f5070189f10a4b5acbefbfba0758b172` | **Commits:** 1 | **Changed Files:** 4

## Body

Pre-registers a test of line 16 of the continuum essay (Foundation-0/continuum, PR #1, `continuum.md`): raw telemetry from unrelated domains shows "the same four universal transformations". Commit `24d7757309b5b6b7b5179be2a65387af58fd5f9b` fixes the plan.

Nothing has been run and no data have been fetched.

The acceptance rule is the essay's own: a signature counts only if it survives changes of net (sampling rate, quantization, amplitude map, window, instrument). Statistics use ordinal patterns, so units and amplitude scale drop out.
Each test is judged against spectrum-preserving surrogates, shuffles and generated noise, with segments chosen by position, a fit and verdict split, 28 confirmatory tests under Holm, and known-answer tests that must pass before any real data are opened.

Tested forms:

- Transformation 3, irreversibility: divergence between forward and time-reversed ordinal pattern statistics, plus a transfer test of a polarity-free time arrow between instruments.
- Transformation 1, scale-flow half: transfer of time-symmetric structure along a coarse-graining flow.

Requests to the authors for an operational definition: transformation 2, transformation 4, and the interference half of transformation 1. PREREG.md section 4 says what each lacks on a raw series. These are gaps, not falsifications.

Data (DATA_REQUEST.md, about 635 MB, not yet fetched): GWOSC strain, InSight SEIS raw counts, Wind/WAVES RAD2, TESS 20-second light curves.

The PR touches only `verification/outside/continuum-four-transformations/`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


