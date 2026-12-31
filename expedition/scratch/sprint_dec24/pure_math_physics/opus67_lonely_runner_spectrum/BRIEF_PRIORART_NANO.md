# Prior-Art Literature Survey: Lonely Runner Spectrum (Giri-Kravitz arXiv:2304.01462)

Write a concise, strictly factual plain-text prior-art survey to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus67_lonely_runner_spectrum/sources/PRIOR_ART_SURVEY.md`

## Tasks
1. Inspect existing staged files in `./sources/` (`2304.01462.tex`, `pr13236.diff`).
2. Query arXiv API (`https://export.arxiv.org/api/query`) and GitHub (`gh api`) for papers and PRs from 2023 through December 2026 citing or relating to:
   - "lonely runner spectrum" OR "lonely runner spectra"
   - "Giri" AND "Kravitz" AND "lonely runner"
   - `2304.01462` (citations/follow-ups, e.g., Fan-Sun, Kravitz, Malikiosis-Santos-Schymura, Rosenfeld, Tao, etc.)
   - `google-deepmind/formal-conjectures` PR `#13236` and any issues/PRs mentioning `lonely_runner` or `Giri` or `Kravitz`
   - `1337isnot1337/solved-conjectures` issues/PRs mentioning `lonely runner` or `spectrum`
3. For every relevant 2023-2026 paper or PR found, record:
   - Exact arXiv ID / PR number, publication date, authors, title
   - Exact results proved regarding the Lonely Runner Spectrum $S(n)$ for $n = 3, 4, 5, \dots$ and Conjecture 1.5 (the accumulation points / largest non-isolated values / structure of $S(n)$ for $n \ge 4$, and finite-index gaps below $1/n$ or $1/(n+1)$)
   - Whether Conjecture 1.5 (or $n=4$ full spectrum) has been solved, partially solved, or disproved as of December 2026!
4. Keep `PRIOR_ART_SURVEY.md` clean plain Markdown (no raw XML dumps, under 250 lines). Do NOT modify `2304.01462.tex` or `pr13236.diff`.
