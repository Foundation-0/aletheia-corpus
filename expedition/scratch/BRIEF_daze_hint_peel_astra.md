# Brief: DAZE Hint Portal — Half-Log Holonomy, Cayley Seam Transport & Signed Pascal Reversal (Exact-Operator Steelman, Obstructions, SOP-27 Why-Peel & Lean 4)

ALETHEIA-SCOPE: pure-math
STRICT PRIVACY GUARD: Write ALL outputs locally to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_hint_peel_astra/`. NEVER push, commit, or leak any private files, quotes, or images from `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/` to any public repository!

## Portal Mathematical Content
A new follow-up mathematical note from our ongoing DAZE inquiry (`LPI-130`, previously formalized in `Foundation-0/math0#180`, branch `feat/prime-mirror-cayley-scattering`, local workspace under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` — search `prime-mirror-cayley-scattering` or read `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/`) introduces three tightly linked mathematical claims AND explicitly flags one unverified core gap:

1. **Half-Log Holonomy Claim:** Around a zero of order $m$ of a meromorphic function $\Lambda(s)$, a loop changes $\log\Lambda$ by $2\pi i m$, so parallel transport by $\exp(\frac{1}{2}\log\Lambda) = \sqrt{\Lambda}$ acquires monodromy $e^{i\pi m} = (-1)^m$. At a simple zero ($m=1$), this phase $-1$ matches both the Aharonov–Bohm half-flux seam and the real sign change of Hardy's $Z$-function; the phase $-1$ is proposed as the crossing condition while the self-adjoint operator sets the real spectral height $t$. The note acknowledges that parity $(-1)^m$ loses full multiplicity $m$.
2. **Explicit Unverified Gap (CENTRAL TARGET!):** Does the **actual DAZE transport** around a loop (in the warped-helicoid / discrete-to-continuum / Cayley-scattering construction from `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/` and `Foundation-0/math0#180`, where $D_V(s) = \det(I - (V+I)Z(I+Z)^{-1})$ with antiperiodic AB seam $V=-I$ satisfies $D_V(1-\bar s) = \det(-V)\overline{D_V(s)}$) actually coincide with this $\sqrt{\Lambda}$ half-log transport, AND does its crossing condition produce an eigenvector of the original self-adjoint operator $H$?
3. **Signed Pascal Reversal Claim:** For the signed Pascal row $a_{m,k} = (-1)^k \binom{m}{k}$, reversing ends $k \mapsto m-k$ gives $a_{m,m-k} = (-1)^m a_{m,k}$ (even $m$: $+1$; odd $m$: $-1$). The note identifies this as the same parity law $(-1)^m$ read as row reversal rather than loop holonomy.

## Mandatory Aletheia Protocol (Laws 1–5, SOP-19, SOP-22, SOP-25, SOP-27)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_hint_peel_astra/` and execute:

1. **Read Existing Primary Context (`T^0`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/` (the prior peer PDF/notes on DAZE/helicoid/warped metric) and our live Lean 4 formalization of `studies/prime-mirror-cayley-scattering/` (either in local scratch clone or via `gh` read of `Foundation-0/math0#180` if needed; do NOT push anything!).

2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip all labels to bare mathematical primitives: half-residue meromorphic connection $\nabla = d - \frac{1}{2} d\log\Lambda$ with $\mathbb{Z}/2$ double-cover monodromy $(-1)^m$, antiperiodic Cayley reflection $V = -I$, finite-difference / signed Pascal involution $P^-_{m,k} = (-1)^k \binom{m}{k}$ ($(P^-)^2 = I$) and reversal eigenvalue $(-1)^m$, Hankel/jet multiplicity extraction, real-symmetric conical-intersection Berry phase $-1$.
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Half-Log Holonomy, Cayley Seam Transport and Signed Pascal Reversal" --text "<stripped primitives>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_hint_peel_astra/sop19_interpose.json` and log genuine Law-5 exact-operator transfers/obstructions (ZERO vocabulary smuggling!).

3. **Adversarial Exact-Operator Resolution of the Core Unverified Gap (Laws 2 & 3):**
   - **Test A — Actual DAZE / Cayley Transport vs Half-Log Transport:** Compute explicitly in exact algebra / exact rational & symbolic arithmetic:
     * What is the actual monodromy of the single-valued holomorphic Cayley determinant $D_V(s)$, of the Cayley scattering operator $S_V(s) = (Z(s)-I)(Z(s)+I)^{-1}$ / $(H_a - s)^{-1}$, and of the warped-helicoid transport in the peer's PDF around a zero/eigenvalue of order $m$?
     * Under what **exact mathematical condition** (e.g., passing to the metaplectic/spinor double cover $\sqrt{D_V(s)}$, or the Pfaffian of a skew-symmetric/real-antisymmetric Cayley lift, or Berry/Longuet-Higgins phase of a real symmetric 2-parameter pencil around a diabolic point!) DOES an operator transport have exact monodromy $(-1)^m$, and when does a crossing condition ACTUALLY force $\ker(H - tI) \ne \{0\}$ (an honest eigenvector of a self-adjoint operator $H$)?
     * Conversely, prove an explicit **Obstruction Theorem** showing where naive identification of the two transports FAILS!
   - **Test B — Testing All 4+ RH Walls:** Check sharply whether half-log holonomy $(-1)^m$ overcomes ANY of the 4 RH obstructions already isolated in `math0#180` (`s=1` pole, archimedean factor $\chi(s)$, Beurling primes / Davenport–Heilbronn counterexamples, outer factor $E$ non-circularity), PLUS formalize the **new Wall W-5 (Even-Multiplicity & Off-Line Blindness)**:
     * Show explicitly via exact counterexamples (e.g. quadratic/biquadratic real-on-line functions $(t^2+c^2)$, double zeros $(t-t_0)^2$, and finite Dirichlet-polynomial / Davenport–Heilbronn-type models!) that matching $(-1)^m$ at real simple zeros neither detects $m=2$ zeros nor rules out off-line conjugate pairs!
   - **Test C — Law-2 Steelman of Signed Pascal Reversal (`(-1)^k C(m,k)`):**
     * Separate Law-5 vocabulary coincidence ("both are $(-1)^m$") from genuine operator structure!
     * Prove the **exact steelman bridge**: the signed Pascal row $a_{m,k} = (-1)^k\binom{m}{k}$ IS the $m$-th discrete difference stencil $\Delta_h^m$ (and satisfies the exact matrix involution $(P^-)^2 = I$ and reversal identity $R_m a_m = (-1)^m a_m$). On any analytic function with a zero of order $m$ at $t_0$, the vanishing tower $\Delta_h^0 f(t_0) = \dots = \Delta_h^{m-1} f(t_0) = 0$, $\lim_{h\to 0} h^{-m} \Delta_h^m f(t_0) = (-1)^m m! c_m \ne 0$ recovers the **FULL multiplicity $m \in \mathbb{N}$** (fixing the $\mathbb{Z}/2$ blindness of the half-log seam!), while the reversal symmetry $h \mapsto -h$ extracts the exact parity $(-1)^m$!
     * Check whether there is an even deeper connection to our Pascal–Fibonacci lattice / Krawtchouk involution / Cayley–Möbius transform / Weil explicit-formula / Hankel determinant of $\Lambda'/\Lambda$!

4. **SOP-27 Recursive Why-Peel + SOP-22 Neighbor Excavation:**
   - Peel why half-log monodromy, antiperiodic AB seam ($V=-I$), and signed Pascal reversal all hit the exact character $(-1)^m$, what the true minimal shared functor is (exact double-cover / $\mathbb{Z}/2$-graded reflection / Krawtchouk–Pascal duality), and what nearby sharp theorems or impossibility bounds sit right beside it.

5. **Exact Machine Verification (Python R4 `3/3` + Lean 4):**
   - Write an exact-arithmetic Python verifier (`verify_daze_hint.py`, `Fraction`/`int`/`SymPy` ONLY — ZERO floats in exact assertions, ZERO bare `assert`s, `3/3` R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`) verifying every algebraic identity, Pascal involution, finite-difference jet recovery, Cayley determinant reflection, and explicit counterexamples (even-order zero $m=2$, off-line conjugate pair $t^2+1$, transport mismatch).
   - Write a clean standalone Lean 4 verification file (`DazeHintOperators.lean` — `Init`-only Lean 4.36.0 or matching `prime-mirror-cayley-scattering` toolchain, `0 sorry`, verified with `lake build` + `$HOME/.local/bin/leanchecker --fresh` RC=0!) formalizing the core positive theorems AND explicit counterexample theorems!

6. **Write Outputs:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_hint_peel_astra/REPORT.md` (full technical report, SOP-19 hits, exact gap resolution, steelman theorems, obstructions, SOP-27 Why-Peel, Lean/Python receipts).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_hint_peel_astra/FINDINGS.md` (`<=30L` concise executive summary: verdict on the unverified gap, positive steelman theorems, exact obstructions, verification receipts, and suggested next reply to the peer — keeping private quotes strictly internal!).
