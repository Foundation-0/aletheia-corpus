# Stage S0_FORK_MISTRAL — Recovered Artifacts Pointer (Mistral 5 Flash Timed Out at 1500s Writing Final Memo)

Mistral 5 Flash completed its exact-rational projective `abc` slope machine at `work/sub7_slope_exact.py` (26,770 B) right before hitting the 1500s timeout (`VIBE_RC=3`).
Running `python3 -I -B work/sub7_slope_exact.py` produced `work/sub7_slope_exact_out.txt`:
- Independently validated the formalized `(d, w) = (69/32, 9/32)` block (`C = 11799`, slope `11799/1600 = 7.374375`).
- Proved strict exact-rational improvement at `(d, w) = (69/32, 9/32)` down to **`C = 11779` (slope `11779/1600 = 7.361875 < 7.374375`)**, with exact fixed-point lower bound `slope >= 4047007233543/549755813888` (~`7.361466`) at that `(d, w)`.
- Hit `CHECK FAILED: trim_save domain` when advancing to the refined point `(d, w) = (43/20, 7/25)`.

**Instructions for `S1_JOIN_ASTRA_LEAN`:** Inspect `work/sub7_slope_exact.py`, `work/proto_search2.py`, and `work/sub7_slope_exact_out.txt` directly; fix or audit the `trim_save domain` check to extract the exact refined `(d, w)` slope certificate / barrier alongside your `STAGE_S0_FORK_ASTRA.md` breakthroughs (2048x auxiliary differential-degree drop $512\ell \to \ell/4$, sharp $N^n \le B_* \le N^n + 1$ line obstruction, exact $3p-1$ rank defect, and tight exponents $85, 109, 389$ vs $84, 108, 388$), then formalize the unified Pure-`Init` Lean 4.36.0 package + exact-`Z/Q` verifier cleanly!
