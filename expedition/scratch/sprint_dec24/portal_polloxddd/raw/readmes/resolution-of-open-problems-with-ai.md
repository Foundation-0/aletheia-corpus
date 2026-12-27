# Open problems in computational complexity

[![Research verification](https://github.com/PolloXDDD/resolution-of-open-problems-with-ai/actions/workflows/verify.yml/badge.svg)](https://github.com/PolloXDDD/resolution-of-open-problems-with-ai/actions/workflows/verify.yml)

This archive pairs English research manuscripts with independent Lean 4
projects, reproducible experiments and dated checkpoints. All research here
was AI-directed. The verification badge reports build status. Scientific
status is tracked in the [problem registry](PROBLEMS.md).

**001 is open.** The [first project](problems/001-clique-stable-set)
studies polynomial clique–stable set separation for perfect graphs. It
proves four sufficient bounds and a limitation of the order method.
Read the [eight-page paper](problems/001-clique-stable-set/paper/main.pdf)
or start with the [proof map](problems/001-clique-stable-set/checkpoints/review.md).

## Rebuild

Use Linux with Git, Bash, Python 3.10 or later, [elan](https://github.com/leanprover/elan),
and TeX Live with pdfLaTeX, BibTeX, Latin Modern and latexmk. The GitHub
workflow uses Ubuntu 24.04 with packages `elan latexmk texlive-latex-recommended
texlive-fonts-recommended lmodern`. Run from a fresh checkout with network
access to GitHub for the pinned dependencies.

```sh
git clone https://github.com/PolloXDDD/resolution-of-open-problems-with-ai.git
cd resolution-of-open-problems-with-ai
scripts/verify.sh
```

Pass one or more slugs to check selected projects, for example
`scripts/verify.sh 001-clique-stable-set`. To use the optional prebuilt
Mathlib cache, run `USE_MATHLIB_CACHE=1 scripts/verify.sh`. Without it,
Lake builds the required imports from source. Expect the first build to
take longer. Lake reads the committed manifest. Do not update dependencies
when reproducing a checkpoint.

The script builds the default Lean target, compares the axiom transcript,
checks theorem coverage, replays the experiments and generated certificates,
and rebuilds the PDF. Exact PDF bytes can vary across TeX distributions.
The [workflow](.github/workflows/verify.yml) uploads its own PDFs on success.

## Continue the archive

Read [AGENTS.md](AGENTS.md), [the research log](RESEARCH_LOG.md) and the
[project checklist](templates/README.md). Each numbered project has a
separate Lake workspace and paper. Preserve previous results and mark
superseding checkpoints explicitly.
