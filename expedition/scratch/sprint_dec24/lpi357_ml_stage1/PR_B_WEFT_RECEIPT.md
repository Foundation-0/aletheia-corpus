# Weft PR B verification

Local commit `abfa6f69df85ae448099e92dcef04af9ca62500b` is one signed-off commit above `origin/main` at `070fdef`. The DCO check passed. A trial merge with #557 at `03746e6` had no conflicts.
The study is in `studies/poincare-h3-m3/`. No push or PR creation took place.

- CPU only, Python 3.12.16 and NumPy 2.5.5, with CUDA hidden and the Hugging Face Hub offline.

- R4 produced identical JSON bytes within each fixture across `-I -B`, `-I -O -B` and `-I -B -W error`.

- Synthetic SHA-256 `314dc88dce4d807bdba9a1cfa58bee2afc677bcdbbd9de3f762c302671bcc9f7`

- Frozen SHA-256 `6a3ae9e4cfbffd7c949508f4f8a5b51fda8f113ee6574b316c3a4f8ca60d9dc6`

- Frozen replay matched the source tables. All 2,160 suffix checks preserved the prefix. W4A8 drift fell by 4.2% against RMSNorm and 21.0% against RMSNorm + BoundedLLG.

- The maximum depth error was 2.44 × 10⁻¹⁵. Depth 14 gave full recall with 2.39 × 10⁻¹⁶ anchor drift. At depth eight the shared rotation gave 60% and the local WY cycle gave 100% in 15/15 cases.

- All ten pytest tests and 35 Linux workflow steps passed locally with two platform skips. The Plasm suite required Lean 4.36.0 here after 4.37.1 failed. Native macOS and trained perplexity remain untested.

- The README and `PR_B_WEFT_BODY.md` each passed the prose gate with `--dupes` and zero warnings. Gitleaks found no leaks in the available history. The worktree is clean, including ignored files.
