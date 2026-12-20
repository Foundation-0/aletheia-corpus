# SOP-27 Recursive Why-Peeling & T1–T4 Sieve — Holospheric Recursion Dec-20 (`LPI-186`)

**Trigger Artifact:** `scratch/lpi186_holospheric_recursion/REPORT_HOLOSPHERIC_RECURSION_DEC20.md`
**Oracle Receipt:** `verify_holospheric_shots.py` (V1–V6, **374,799 exact checks**, 3-mode R4 byte-identical `eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`, 0 floats/asserts).

## 1. Meta-Peeling & Audit Catch
- **Verified Unified Artwork:** Every Dec 14–20 breakthrough (`math0#275`, `openai/math#10`, `math0#277` Erdős #811, `#270/#272/#273/#274` Davenport–Minkowski–Hessenberg, Henriksson $S = [-1, 25/23]$) instantiates a single quadratic-form squeeze $g \le q = g + \Delta \le c$ on a finite-rank lattice $L$ with three regimes: Peak ($g=c$), Cliff ($+1$ rigidity break), and Coprime-Factor Break ($r = m$, $n = m\Phi_4(m) = m(m^2+1)$ restoring capacity multiplicatively).
- **Exact Typo Caught in Phase 3 #6 (Law-3 audit):** Savant wrote *"since `7/5 < 4/3`, the cap lowers the threshold"* — arithmetic slip! $7/5 = 1.4 > 4/3 = 1.333\dots$, so the pole cap **raises** the threshold from $\lceil 4g/3 \rceil$ to $\lceil 7g/5 \rceil$ (exact jump $\ge \lfloor g/15 \rfloor$, already kernel-proved in `Foundation-0/math0#279` `WittPoleCapJump.lean`). Recorded here so the slip never propagates.

## 2. Four-Test False-Bedrock Sieve (T1–T4) on FB1–FB3
- **T1 (Prototype / Capacity / Bug Split):**
  - `FB1` (PR #10 $c_r$ invisibility): Not a bug in RADCOM; $\det(I + \mathrm{diag}(u)D)^r$ has integral coefficients before $\otimes\mathbb{R}$ normalization erases $\mathbb{Z}$-covolume.
  - `FB2` (`#270` peak isolation): Refuted directly by V2/V5 exact tables ($\mu(30)=9=\mu(27)$, $\mu(10)=4=\mu(8)$).
  - `FB3` (Henriksson $[-1,1]$): Refuted directly by V1 exact Sturm checks at $t \in (1, 25/23]$ (`24/23, 25/24, 13/12, 23/22, 25/23`).
- **T2 (Basis / Metric / Representation Swap):**
  - `FB1`: Normalized $L$-limit $\to$ unnormalized $\mathbb{Z}$-lattice covolume & Weil–étale local-factor product.
  - `FB2`: Euclidean volume $\to$ quotient step $\lfloor n/m \rfloor$ + $\gcd(n, m)$ coprime splitting.
  - `FB3`: Parameter $t$ $\to$ reciprocal polynomial $h(X + X^{-1})$ Sturm count on $[-2, 2]$.
- **T3 (Dual / Quotient / Inversion Flip):**
  - `FB1`: Invert "normalize $L$ until $\mathbb{Z}$ disappears" $\to$ "de-normalize period side until $\mathbb{Z}$-covolume is the object" (mirrored by `FunctionFieldBSD` in PR #10 and CRT local factors in `#274`).
  - `FB2`: Invert "why does $+1$ drop?" $\to$ "where does the drop stop?" $\implies r = m$, $n = m\Phi_4(m)$.
  - `FB3`: Reciprocal boundary occurs at discriminant degeneration $(23t^2+25)^2 - 2300t^2 = (23t^2-25)^2 \iff t = 25/23$.
- **T4 (True-Bedrock Certificate vs Open Boundary):**
  - **CERTIFIED BEDROCK:** V1–V6 exact checks (`374,799` checks, R4 `eaecb879…`); Witt pole-cap jump $\lceil 4g/3 \rceil \to \lceil 7g/5 \rceil$ (Lean `math0#279`).
  - **OPEN BOUNDARIES (DISPATCHED IMMEDIATELY):**
    1. `FB1` $\to$ **Single greenlit `claude-fable-5-2` extreme-frontier strike** (`scratch/lpi180_fable_bsd_cr/`): Full BSD $c_r$ ($r \ge 2$ over $\mathbb{Q}$) via unnormalized $\mathbb{Z}$-lattice covolume × `FunctionFieldBSD` × `389a1` kill gate.
    2. `FB2` $\to$ Immediate exact kill test (`scratch/lpi186_holospheric_recursion/phi4_killtest/`): $m = 6$ ($\mu(217..222, 2, 3)$ — tests $\mu(222) = 36$ vs $<36$) and rank-3 ($m = 2$, $n = 17..20$).
