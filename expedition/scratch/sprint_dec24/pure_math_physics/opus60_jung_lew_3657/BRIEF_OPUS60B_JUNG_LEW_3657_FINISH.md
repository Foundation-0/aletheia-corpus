# OPUS-60B: Finish Generic d-Rigidity of Complete Multipartite Graphs (`solved-conjectures#3657`)

ALETHEIA-SCOPE: pure-lean

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657`

## Continuation Mission
You are continuing the pure-mathematics investigation of Jung & Lew (`arXiv:2504.01181`, `1337isnot1337/solved-conjectures#3657`) on generic $d$-rigidity of complete multipartite graphs $K_{n_1, \dots, n_k}$.
Your prior run already downloaded 9 primary prior-art papers into `prior_art_sources/` (`bolker_roth_1980`, `whiteley_1984`, `jordan_egresqp_22_02`, `jung_lew_2504.01181`, `arxiv_0909.3802`, `arxiv_1011.3208`, `arxiv_2105.01389`, `arxiv_2311.14451`, `arxiv_2511.00298`) and wrote 8 exact Python analysis scripts into `scratch/` (`lab.py`, `conj.py`, `conj2.py`, `fl.py`, `regB.py`, `condR.py`, `classify.py`, `run_classify.py`), timing out mid-execution of `classify`.

## Rules (Strict Pure Mathematics Only — Zero Lean Builds, Zero Floats in Core)
1. **CPU-only pure Python (`int`, `fractions.Fraction`, `sympy` if needed; ZERO floating point in core proofs/certificates, ZERO bare `assert` statements, ZERO `lake`/`lean` builds so host stays clean).**
2. **Inspect `BRIEF_OPUS60_JUNG_LEW_3657.md` and `scratch/*.py` first** to recover the exact theorem/conjecture, obstruction/sufficiency candidates, and why `run_classify.py` was slow (optimize or bound the exact finite verification so it runs cleanly in `< 60s`!).
3. **Deliver a rigorous, honest mathematical verdict (`PROVED` / `DISPROVED` / `PARTIAL_SHARP_CLASSIFICATION` / `OPEN_WITH_SHARP_OBSTRUCTION`):**
   - If you prove a complete characterization or sharp family of new cases (or find a minimal counterexample to Jung–Lew's conjecture), prove it cleanly with full human-readable mathematical proof + exact zero-float Python verification (`verify_jung_lew_3657.py`), independent zero-shared-code recheck (`independent_recheck.py`), and `100%` mutation-kill test (`mutate_jung_lew_3657.py`).
   - Run all 3 R4 parity modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) via `run_r4.py` and verify `sha256sum -c SHA256SUMS`.
   - Enforce honest Law-4 novelty accounting (`N0`/`N1_provisional`/`N2`) explicitly checked against the full text of all 9 papers in `prior_art_sources/`.
4. **Deliverable:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/OPUS60_JUNG_LEW_3657_REPORT.md` (with `<= 35`-line Executive Verdict at top) + `CLAIMS_SPEC.md` + `PRIOR_ART_3657.md` + `R4.json` + `SHA256SUMS`. Keep runtime well within the 2000s budget!
