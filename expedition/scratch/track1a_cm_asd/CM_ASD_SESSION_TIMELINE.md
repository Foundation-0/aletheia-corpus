# Forensic Process Timeline: All-$r$ Genus-1 CM Modular ASD, $s=6$ Split Jacobian, and Exact $p=5$ $\mathbb{Q}_5$-Locus

- **Source trace:** `scratch/ext_astra_cm_asd_allr.log` (`434,360` bytes, `211` JSONL lines, `108` completed items: `10` `agent_message`, `83` `command_execution`, `15` `web_search`).
- **Observed window:** `2026-12-15 ~10:28:48Z – 10:46:23Z` (`17m 35s` wall-clock).
- **Token & cache telemetry (`L211`):** `6,815,079` input tokens (`6,702,539` cached, `98.35%` cache hit rate), `37,579` output tokens (`10,224` reasoning tokens).
- **Provenance boundary:** This timeline reconstructs strictly what occurred inside the `17m 35s` Wave-2 solver trace (`L001–L211`). The subsequent inert-prime staircase and higher Tate-twist probe (`probe_inert_digit.py`) occurred in the post-run forensic tomography pass and is explicitly separated in the boundary table below.

---

## 1. Chronological Phase-by-Phase Reconstruction

### Phase 0 — Wave-1 Continuity & Environment Grounding (`L004–L010`, `~10:28:48Z – 10:29:20Z`)
- **`L004–L010`:** Read the three primary Wave-1 handoff documents (`WHY_PEEL_AND_UNLOCKS.md`, `ASTRA_SELF_METAREFLECTION.md`, `FINDINGS.md`, and `verify_genus1_asd_s34.py`) to lock the exact summand conventions ($v_{m,s}(N;c) = \sum_{k=0}^N \binom{N}{k} c^{N-k} \binom{2k}{k} \binom{mN+sk}{sk}$, $\Delta_r = v_{m,s}(np^r;c) - v_{m,s}(np^{r-1};c)$ with $\Delta_0 = 0$) and inspected host build tools (`g++`, `lean 4.36.0`, `leanchecker`, available RAM).
- **Strategic lock:** Rather than guessing an algebraic ansatz blind, the solver committed to running a fast, exact, depth-5 C++ grid *first* to expose every sharpness wall and false extrapolation before attempting a proof.

### Phase 1 — Deep Exact Grid & Immediate $s=6$ Falsification (`L012–L025`, `10:29:20Z – 10:30:39Z`)
- **`L012` (C++ depth-5 grid):** Wrote and compiled `deep.cpp` (`-O3 -std=c++17 -fopenmp`, `__int128` intermediates modulo $p^{14}$, common-denominator ratio accumulation with a single final unit inversion). Ran across $s \in \{3,4,6\}$, $p \in \{5,7,11,13,17,19\}$, $m \in \{-p,-3,-2,-1,0,1,2,3,p\}$, $n \in \{1,2,3\}$, $r \le 5$ (`486` rows, `1,296` genus-1 checks) in `8.239s` wall (`49.23s` CPU across 6 threads).
- **`L014` (`10:29:54Z`):** Wrote and ran an independent exact-integer `scan.py` cross-checking small-depth values against `deep.csv` (zero shared modular code).
- **`L016–L017, L023` (`10:30:31Z`) — Pivot #1 (Immediate Refutation of Naive $s=6$ Extrapolation):**
  - All `1,296` genus-1 checks ($s \in \{3,4\}$) passed $\nu_p(Q_a \Delta_r) \ge 2r-1$.
  - **Crucial falsification:** On $s=6$ at split distinct-trace primes ($p \equiv 7 \pmod{12}$, specifically $p \in \{7, 19\}$ where $b = (\frac{-1}{p})a = -a \ne 0$), the product Euler factor $Q_a Q_b \Delta_r$ **dropped by one full power** from $2r-1$ to **`2r - 2`** (`P4 = 6, P5 = 8`, witnessed already at $p=7, s=6, m=-1, n=1$). This immediately killed any naive extrapolation of $2r-1$ from the single passing $m=n=1$ sample in Wave 1.
- **`L019, L021`:** Initial targeted web searches on Beukers–Vlasenko (*Dwork crystals* / Cartier operators) and Coster–van Hamme CM supercongruences to verify prior art boundaries before constructing the proof.

### Phase 2 — Silent 3m 21s Algebraic Derivation Window (`L027–L073`, `10:30:44Z – 10:34:05Z`)
Between `10:30:44Z` and `10:34:05Z`, the solver executed `23` minimal `date -u` keep-alive turns (`L027–L072`, one roughly every `8–12s`) while constructing the complete all-$r$ proof in two clean mathematical breakthroughs:

- **Breakthrough #1 (`L027–L044`, `10:30:44Z – 10:32:03Z`) — Constant-Term Extraction & Poisson Kernel:**
  - Restricted initially to $m < 0$ (extending later to $m \ge 0$ by $p$-adic polynomial continuity $m - p^h \to m$), expressing the Bala sum as a two-variable Laurent constant term:
    $$v_{m,s}(N;-4) = \operatorname{CT}\!\left(G X^N\right), \qquad G = \frac{-t}{1-t}, \quad F = t^s(2+z+z^{-1}) - 4, \quad X = G^m F.$$
  - Exploited $C G = G$ to match the lower scale $\operatorname{CT}(G \sigma(X^{N/p})) = \operatorname{CT}(G X^N \exp(-N H_X))$, yielding the normalized difference $d_r = \Delta_r / N \equiv \operatorname{CT}(X^N G (H_F + m H_G)) \pmod{p^r}$ (Eq. `(1)`).
  - Proved $G H_G \in \mathcal{D}$ directly by pairing $j$ with $k-j$ modulo $p^{\nu_p(k)}$, eliminating $m H_G$ completely by integration by parts!
  - Factored $F = -(1+y)^2(1-\alpha z)(1-\alpha/z)$ with $y = \sqrt{1-t^s}$ and $\alpha = (1-y)/(1+y) = t^s/(1+y)^2$, introducing the Poisson kernel $P = 1 + \sum_{j \ge 1} \alpha^j (z^j + z^{-j})$ satisfying $P F = -4y$. Absorbing $H_F + P H_\alpha$ into $D_z$-derivatives isolated the exact single-variable weight $\theta = -G H_\alpha$:
    $$d_r \equiv T_r(P\theta) \pmod{p^r}, \qquad T_u(h) = \operatorname{CT}(X^{np^u} h) \tag{2}.$$
  - Announced the bridge at `L044`: *"I've found a way to connect the binomial sum to $y^2 = 1-t^s$ through a formal logarithm."*

- **Breakthrough #2 (`L046–L073`, `10:32:12Z – 10:34:05Z`) — Integral Pole Reduction, Formal-Group Logarithm, & High-Index $U(h)$ Continuity:**
  - Recognized that $\mathbb{Q}_p$-cohomology reduction is insufficient; proved strict $\mathbb{Z}_p$-integrality of the reduction $\theta \in \sum_{1 \le i < s,\, 2i \ne s} \mathbb{Z}_p \omega_i + D\mathbb{Z}_p[[t]]$ ($\omega_i = t^i/y$, Eq. `(3)`):
    - Substituted $Y = \sigma y = y^p(1+pV)^{1/2}$, $A = ((1+y)^p+(1-y)^p)/2$, $B = ((1+y)^p-(1-y)^p)/2$, $R = (1+Y)/(A+B)$, and $U = (1-A)/(Y+B)$ so $\alpha^p/\sigma\alpha = R^2$ and $H_\alpha = \frac{4}{p}\sum_{j \ge 0} U^{2j+1}/(2j+1)$.
    - Bounded pole orders to $l \le p-2 + 2k(p-1)$ at $p$-adic order $k$, and iterated logarithmic differentiation $f_{l+2} = \frac{2}{sl} D f_l + \frac{sl-2i}{sl} f_l$ (Eq. `(4)`), controlling total denominator loss by $\lfloor \log_p l \rfloor \le k$ for all $p \ge 5$ (since $p-2+2k(p-1) < p^{k+1}$).
  - Separated low holomorphic indices $i < s/2$ from high non-holomorphic indices $j = s-i$ (`L073`):
    - **Low indices ($i < s/2$):** Mapped $(t,y)$ explicitly to good-reduction elliptic models ($Y_E^2 = x^3+1$ for $s=3,6$, $x^3-x$ for $s=4$, $x^3-1$ for $s=6$), applying the elliptic formal-group Frobenius characteristic equation $[p]P(t) - [a_i]P(t^p) + P(t^{p^2}) \in pt\mathbb{Z}_p[[t]]$ directly to the formal logarithm $\ell(t) = \sum b_k t^k/k$ (needing neither ordinarity nor an invertible linear term!).
    - **High indices ($j = s-i$):** Split by residue $p \equiv \pm 1 \pmod s$:
      - *Split ($p \equiv 1 \pmod s$):* Base-$p$ doubling carries on $k \equiv j(p^v-1)/s > (p^v-1)/2$ force $\omega_j \in D\mathbb{Z}_p[[t]]$ directly.
      - *Inert ($p \equiv -1 \pmod s$, $a_i = 0$):* Defined $b = (pi-j)/s < (p-1)/2$ and the unit ratio $U(h) = W(ph+b)/W(h)$, proved $U(h+p^d) \equiv U(h) \pmod{p^{d+1}}$ by complete odd/even residue cancellation, and set $\lambda = U(-i/s)$ to obtain $C\omega_j - \lambda \omega_i \in p D\mathbb{Z}_p[[t]]$, proving $(C^2 - a_i C + p)\omega_j \in p D\mathbb{Z}_p[[t]]$ (Eq. `(5)`) without any ordinary-crystal hypothesis!
  - Immediately explained the $s=6$ product drop from $2r-1$ to $2r-2$: splitting $\Delta = \Delta^{(1)} + \Delta^{(2)}$ and applying $Q_b = 1 - pbL + p^3 L^2$ to an $O(p^{2r-1})$ error gives $\min(2r-1, 1 + 2(r-1)-1, 3 + 2(r-2)-1) = 2r-2$.

### Phase 3 — Sharpness Probes, Refutation of the $p \mid m$ Upgrade, & Verifier Bug Repair (`L077–L093`, `10:34:13Z – 10:36:15Z`)
- **Tooling Glitch (`L087, L078, L084, L086`):** Running `leanchecker --help | head -50` at `10:34:13Z` left a wedged `leanchecker` process (`PID 3377020`, state `Il`, `99%` CPU). The solver detected it via `ps` (`L078`), verified its command line (`L084`), and cleanly terminated it with `kill -9` (`L086`), confirming zero zombie processes (`L103`).
- **Pivot #2 (`L077–L089`) — Refuting the Apparent $p \mid m$ Extra-Digit Upgrade:**
  - On the initial `deep.csv` grid ($n \le 3$), every multiple-of-$p$ shift $p \mid m$ appeared to gain an extra digit (`[3, 6, 8, 10]` vs `[3, 5, 7, 9]`).
  - Rather than conjecturing a false $p \mid m$ upgrade from $n \le 3$, the solver wrote `test.cpp` (`1,764` rows covering $n = 4..24$ up to $r=4$, `L077–L082`), immediately uncovering **128 counterexamples** to a uniform $p \mid m$ upgrade (e.g., $p=13, m \in \{-26,-13\}, n \in \{5..12, 18..24\}$).
  - Confirmed through $r=5$ in `extra.cpp` (`L086`): at $p = m = 13, n = 5$, **both** $s=3$ and $s=4$ hit the exact sharp floor **`[3, 5, 7, 9]`**. Meanwhile, `0/882` inert rows in `test.csv` dropped below `Q4 = 8`.
  - Patched `deep.cpp` (`L089`) to include the three witness triples `(13, 13, 5), (5, -1, 5), (7, 2, 7)` for all $s \in \{3,4,6\}$, bringing the canonical replay dataset to **`495` rows / `2,090` recurrence evaluations** (`1,320` genus-1 + `440` equal-trace $s=6$ + `330` product $s=6$).
- **Bug & Single-Line Repair (`L091–L093`, `10:35:56Z`):**
  - First execution of `verify_asd.py` failed immediately (`rc=1`, `ArithmeticError: ((5, 3, -5, 1), 0, 'table')`).
  - Root cause: the Horner accumulation loop iterated backward (`range(N, -1, -1)`) instead of forward (`range(N+1)`), weighting $k=0$ by $(-4)^0$ instead of $(-4)^N$.
  - Fixed with a single `sed` (`L093`); immediately passed `3x -I` byte-identical replay.

### Phase 4 — Prior-Art Audit, $p=5$ Locus Verifier, & 8-Iteration Lean Axiom Minimization (`L095–L169`, `10:36:19Z – 10:40:18Z`)
- **Prior-Art Verification (`L111–L116, L138–L150`):** Ran `13` targeted web searches across Atkin–Swinnerton-Dyer / Honda (Li–Long), Li–Long–Tu (Whipple), Sun–Tauraso, Osburn–Sahu–Straub, Bala OEIS `A363985`/`A363986`, and LMFDB `36.2.a.a` / `32.2.a.a` to anchor exact citations and retain conservative `N2 candidate` status.
- **Exact $p=5$ Locus Verifier (`L124`, `10:37:45Z`):** Built and `3x -I` passed `verify_locus.py` (completely decoupled from the ASD scripts), certifying:
  - All `5` Hensel lifts modulo `125` at $m=0$ (`[0, 49, 72, 121, 123]`),
  - Signed filters at $m=-1$ for $s \in \{1,2,3,4,5,6,11,100\}$,
  - `40` exhaustive one-digit lifts through $R=5$ (cross-checked against an independent Laurent constant-term oracle $(X+X^{-1}+2+c)^N$ through depth 4),
  - `1,620` $5$-adic ball samples, `936` direct fixed-$M$ shifted valuation bounds (`(10)`), and `3` negative controls (wrong center, oversized ball, moving-$M$ derivative error).
- **8-Iteration Pure-`Init` Lean Core Build & Axiom Minimization (`L123–L169`):**
  The solver refused to accept classical axioms (`Classical.choice`, `Quot.sound`) pulled in by high-level tactics and iteratively drove `CmAsdCore.lean` down to pure `import Init` with `0` warnings and `7 []` + `5 [propext]`:
  1. `L123`: Initial `grind`-based draft compiled cleanly, but `#print axioms` revealed `[propext, Classical.choice, Quot.sound]` from `grind`.
  2. `L128`: Replaced `grind` with explicit rewrites; failed on `rw Int.pow_succ`.
  3. `L132`: Failed on `Unknown identifier congrArg₂`; diagnosed that Lean `4.36.0` `Init`'s `Int.*` arithmetic lemmas themselves carry `[propext]`.
  4. `L148`: Failed on an unsolved `x * 1` subgoal.
  5. `L154`: Failed on `Unknown constant Int.pow_two`; observed `allRoots` and `poisson` still pulled `Classical.choice`/`Quot.sound`.
  6. `L158–L160`: Rewrote `poisson` and `twistTerms` in `Nat` with a private `assocN` induction; compiled with 1 unused `simp` warning (`1.9s`).
  7. `L162`: Replaced `allRoots` loop with pure `Nat.rec` + `bif Nat.beq` and eliminated `ac_rfl` from `twistTerms` $\implies$ **`0` warnings (`1.1s`)**, driving `allRoots` and `twistTerms` to literal **`[]` axioms**.
  8. `L169`: Added `signedFilters` (`[]`) and `chooseShift` (`[propext]`) $\implies$ final `12` theorems (`7 []`, `5 [propext]`), verified via serialized `flock /tmp/lean_build.lock` + `leanchecker --fresh RC=0`.

### Phase 5 — Stronger $s=6$ Obstruction, Interior Bridge Verifier, & Symbolic Self-Audit (`L171–L210`, `10:41:23Z – 10:46:23Z`)
- **Pivot #3 (`L178–L184`, `10:43:47Z`) — Impossibility of ANY Single Quadratic Trace at $s=6, p=7$:**
  - Tested whether *some* non-standard integer trace $c'$ could salvage a single quadratic operator at $s=6, p=7, n=1, r=3$: $m=1$ forces $c' \equiv 10 \pmod{49}$ while $m=2$ forces $c' \equiv 38 \pmod{49}$. Appended this incompatibility check directly into `verify_asd.py` (bringing table checks to `1,848`).
- **Pivot #4 (`L195`, `10:45:06Z`) — Testing the Interior Proof Mechanism (`verify_bridge.py`):**
  - Instead of only checking final binomial inputs vs. outputs, wrote `verify_bridge.py` to test the *interior analytic mechanism* of Sections 1–4 directly: constructed $H_\alpha$ independently from $D\log\alpha = s/y$ and $H_\alpha(0) = -\log(4^{p-1})/p$, verified `202` Cartier recurrence coefficients on $\theta$, verified `40` constant-term transfers via $PF = -4y$, and included a causal negative control dropping the measure $G$ (which failed `38/40` times, proving $G$ is load-bearing).
- **Cleanup & Tightening (`L198–L200`):** The tool safety router rejected a bare `rm -f` command (`L198`); the solver cleanly archived scratch artifacts (`extra*`, `test*`, `scan.py`, `trial.log`) into `.lake/exploration/`, tightened `verify_bridge.py` from `delta%N==0 or delta%q==0` to strict `delta%q==0`, fixed Markdown escaping typos in `FINDINGS.md`, and re-verified `cmp deep.csv .lake/replay.csv` plus `3x -I` across all three scripts.
- **Final Symbolic Self-Audit (`L209`, `10:46:23Z`):** Audited Section 2 of `FINDINGS.md` line-by-line and closed two subtle exposition gaps before closing:
  1. Explicitly noted the $t^{sp}$ cancellation in $\alpha^p / \sigma\alpha = R^2$ via $\alpha = t^s/(1+y)^2$ so all remaining denominators are units at $t=0$.
  2. Made explicit the pole-order inequality $(2j+1)(p-2) + 2h(p-1) \le p-2 + 2(h+j)(p-1)$ justifying order assignment $h+j$.
  Verified AST zero-assert compliance across all three Python verifiers, SHA-256 receipts, 12-line handoff receipt, and `leanchecker --fresh RC=0`.

---

## 2. Node-by-Node Dependency & Verification Boundary Map

To prevent any conflation of algebraic helper lemmas in Lean with full formalization of $p$-adic analysis, every claim in this theorem wave is explicitly classified below:

| Proof / Claim Node | Formal Status | Primary Artifact & Exact Scope |
|---|---|---|
| **Tate-twist scaling** ($Q_a(p^2 w x, p w y, w z) = p^2 w(x - ay + pz)$) | **Kernel-checked Lean 4.36.0** | `CmAsdCore.scaled` (`[propext]`) and `CmAsdCore.twistTerms` (`[]`, pure `Nat`) |
| **Split-Jacobian degree-4 Euler expansion** ($Q_b \circ Q_a$) | **Kernel-checked Lean 4.36.0** | `CmAsdCore.split` (`[propext]`) |
| **Pole-reduction algebraic identity** (`(4)` cleared of denominators) | **Kernel-checked Lean 4.36.0** | `CmAsdCore.reduceStep` (`[propext]`) |
| **Poisson identity** ($A^2 - a^2 = 4yA$, positive `Nat` form) | **Kernel-checked Lean 4.36.0** | `CmAsdCore.poisson` (`[propext]`) |
| **$p=5$ initial roots (`m=0`) & exhaustive `mod 125` sweep** | **Kernel-checked Lean 4.36.0** | `CmAsdCore.rootCheck` (`[]`), `CmAsdCore.allRoots` (`[]`, `Nat.rec`) |
| **$p=5$ signed filters (`m=-1`, all 5 regimes $s=1,2,3,4,\ge 5$)** | **Kernel-checked Lean 4.36.0** | `CmAsdCore.signedFilters` (`[]`) |
| **$p=5$ perturbation depth arithmetic & binomial shift identity** | **Kernel-checked Lean 4.36.0** | `CmAsdCore.failureDigit` (`[]`), `CmAsdCore.radiusDigit` (`[]`), `CmAsdCore.shiftFactor` (`[]`), `CmAsdCore.chooseShift` (`[propext]`) |
| **Theorem 1 ($s \in \{3,4\}$, all $m \in \mathbb{Z}, n \ge 1, p \ge 5, r \ge 2$: $(Q_a\Delta)_r \in p^{2r-1}\mathbb{Z}_p$)** | **Written proof + exact replay** | `FINDINGS.md` §§1–4; `deep.csv` (`1,320` checks), `verify_asd.py` (`1,848` table + `1,041` int checks + controls), `verify_bridge.py` (`202` Cartier + `40` transfer checks + `38/40` measure-drop rejection). Formal power series, $p$-adic convergence, $U(h)$ continuity, and elliptic formal-group Frobenius are **not** in Lean. |
| **Theorem 2 ($s=6$: equal-trace $2r-1$; general product $2r-2$ for $r \ge 4$, sharp at $p=7$)** | **Written proof + exact replay** | `FINDINGS.md` §4; `deep.csv` (`440` equal-trace + `330` product checks); `verify_asd.py` (forced traces $10 \not\equiv 38 \pmod{49}$ at $p=7, n=1, r=3$; exact `P4=6, P5=8` at $m=-1, n=1$). |
| **Theorem 3 (exact $p=5$ $\mathbb{Q}_5$-locus $\bigcup_{b \in B_s^*}(b + 5^{R+2}\mathbb{Z}_5)$)** | **Written proof + exact replay** | `FINDINGS.md` §5; `verify_locus.py` (`40` lifts through $R=5$, `1,620` ball samples, `936` fixed-$M$ bounds, `3` negative controls, independent Laurent CT). |
| **Inert-prime staircase $\nu_p(Q_0 \Delta_r) \ge \lfloor 5r/2 \rfloor - 2$ & higher Tate-twist tower $Q_a^{(2)} Q_a^{(1)} \Delta_r \in p^{3r-4}\mathbb{Z}_p$** | **Open conjecture + post-run exact probe** | Newly isolated in the post-run tomography script `probe_inert_digit.py` (`r \le 8` at $p=5$; `0` drops across `p in {5,7,11,17,19,23}`, `s in {3,4,6}`; sharp `min_ex=0`). Full all-$r$ proof remains open. |
| **General $s \ge 5$ non-split higher-genus curves ($s=5,7,8,\dots$)** | **Honestly open** | $y^2 = 1-t^s$ has genus $\lfloor(s-1)/2\rfloor \ge 2$ with non-split or higher-rank Hecke/Galois actions; not covered by Theorems 1–2. |
| **Universal Lean 4 formalization of Theorems 1–3** | **Honestly open** | Requires formalizing $\mathbb{Z}_p((t))[z,z^{-1}]$, Euler-derivative integration by parts, Hensel/Mahler $p$-adic continuity of $U(h)$, and elliptic formal-group Frobenius in Lean 4 / Mathlib. |

---

## 3. Causal Attribution of Solver Methodology

| Factor in Trace | Impact | Concrete Evidence |
|---|---|---|
| **Depth-5 C++ grid before proof (`L012–L023`)** | **HIGHLY CAUSAL** | Exposed the $s=6$ product drop (`2r-2` at $p=7, m=-1, n=1$) in the first 90 seconds, preventing wasted effort attempting to prove a false `2r-1` statement for $s=6$. |
| **Large-$n$ sharpness probe (`L077–L086`)** | **HIGHLY CAUSAL** | Expanding $n \le 3$ to $n \le 24$ produced `128` counterexamples (`p=m=13, n=5`) refuting a tempting but false $p \mid m$ extra-digit upgrade. |
| **Direct interior-mechanism verification (`L195`)** | **HIGHLY CAUSAL** | `verify_bridge.py` verified `202` Cartier coefficients and `40` $PF=-4y$ transfers independently of the CSV, proving the measure $G$ is mathematically load-bearing (`38/40` failures when removed). |
| **Explicit axiom minimization (`L123–L169`)** | **MODERATE (assurance)** | Drove `CmAsdCore.lean` from `grind` (`3` axioms) to `7 []` + `5 [propext]` with `0` warnings and `leanchecker --fresh RC=0`, keeping the Lean boundary sharp and auditable. |
| **Final line-by-line symbolic self-audit (`L209`)** | **HIGHLY CAUSAL** | Caught and closed two genuine exposition gaps in Section 2 ($t^{sp}$ cancellation in $\alpha^p/\sigma\alpha = R^2$ and the $(2j+1)(p-2)+2h(p-1)$ pole bound) that numerical replay could never detect. |
| **Horner loop bug (`L091`), `leanchecker --help` hang (`L087`), `rm -f` rejection (`L198`)** | **INCIDENTAL** | Caught immediately by exact-oracle parity, `ps` monitoring, and safety guardrails; resolved in 1 turn each without affecting mathematical direction. |
