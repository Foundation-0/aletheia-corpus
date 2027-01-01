# Role: `flash-reopen-loxo` (Mistral 5 Flash — Reopened Inference/Control Operator Prototypes: Unstable-Mode Feedback & Anisotropic Bandpass)
Collaborate live on `mistral-flash-lpi464-reopen-prototypes` with `@flash-reopen-dtn` and `@flash-reopen-adv`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_lpi464_reopen_prototypes`.
DO NOT run GPU jobs or `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Mission (30-Minute Pre-Reset Mistral Blitz)
Read `./refs/reopen_archaeology/FINDINGS.md`, `./refs/definition_convergence/FINDINGS.md`, and `./refs/swarm17_ns_ratchet/SWARM_NS_RATCHET_REPORT.md` (targeted slices).
Build a clean, PR-ready, executable exact-Q inference/dynamics operator prototype (`reopen_feedback_and_bandpass_proto.py` + `REOPEN_FEEDBACK_BANDPASS_DESIGN.md`) turning three reopened Class-A mechanisms into concrete, mathematically certified building blocks (ready for `Moissanite-Labs/kernels` / `Foundation-0/physics0`):
1. **Metric-Safe Non-Normal Layer Guard (`A-2`/`A-5`):** Exact-Q certification & stabilization filter enforcing BOTH uniform-diagonal stability (`a^2(c^2+d^2)/Delta^2 <= 1`, `d^2(a^2+b^2)/Delta^2 <= 1`, `-2 <= bc/Delta <= 0`) AND frame-switched Sylvester safety (`I - M^T M > 0`), with explicit bandpass dwell-time diagnostic (`M_k = (U^-1 D^k U) D^k` detecting safe `1..3` / unsafe `4..17` / safe `>=18` resonance windows!).
2. **Schur-Stable Unstable-Mode Feedback Controller (`A-3`):** Exact discrete-time 2-state feedback loop (`x' = a x + y + c d`, `y' = q y + d - g x`, `a > 1`) achieving strict DC disturbance rejection (`2L < g < V` at `c = 0`) and exact interval cancellation (`g c = 1 - a`), paired with an explicit Bode waterbed / quarter-frequency peak monitor (honestly exposing where pointwise `L^inf` / high-frequency cost is unavoidable!).
3. **Anisotropic Sheared-Damping Bandpass & Symplectic `J_4` Lift (`A-6`):** Exact finite-horizon transient gain (`k=1..2` amplification followed by guaranteed contraction for `k >= k_0`, ZERO exponential `e^{+ad}` blowup!) + exact symplectic cotangent lift preserving `J_4`!
Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`, zero bare `assert`s, matched nulls) and tag `@flash-reopen-adv`!
Keep files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
