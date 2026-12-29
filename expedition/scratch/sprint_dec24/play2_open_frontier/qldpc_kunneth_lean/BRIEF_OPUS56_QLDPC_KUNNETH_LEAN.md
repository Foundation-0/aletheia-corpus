# Pure-Math Formalization Strike (`Init`-Only Lean 4.37.1): Lifted-Product QLDPC Exact Künneth / Polynomial-GCD Dimension Law (`k_LP = 2K`)

## Objective
Formally prove, unconditionally in **`Init`-only Lean 4.37.1** (ZERO Mathlib, ZERO Batteries, ZERO external packages, ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`/`native_decide`), the exact algebraic dimension law for cyclic lifted-product / bivariate-bicycle CSS quantum LDPC codes over $R_L = \mathbb{F}_2[t]/(t^L - 1)$ (directly upgrading our `Foundation-0/math0#441` study at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/` — read-only, NEVER mutate!):

1. **Exact Polynomial Algebra over $\mathbb{F}_2$ and $R_L = \mathbb{F}_2[t]/(t^L - 1)$:**
   - Construct $\mathbb{F}_2[t]$ (exact normalized polynomials over `Bool`/$\mathbb{F}_2$), Euclidean division, Bézout's identity, and $\gcd(f, g)$ with exact degree lemmas (`deg (gcd f g)`).
   - Construct the quotient ring $R_L = \mathbb{F}_2[t]/(t^L - 1)$ (equiv. $L \times L$ circulant binary matrices), polynomial multiplication, antipode/transpose involution $a^*(t) = t^L a(t^{-1}) \bmod (t^L - 1)$ (`circulantTranspose`), and exact $\mathbb{F}_2$-linear dimension of principal ideals / kernels!
2. **Exact CSS Orthogonality & Lifted-Product Homology ($H_X H_Z^\top = 0$):**
   - For any pair of cyclic polynomials $a, b \in R_L$ (defining the $2L$-qubit bivariate-bicycle / $1\times 1$ lifted-product CSS code $H_X = [A \mid B]$, $H_Z = [B^\top \mid A^\top]$ where $A = \operatorname{circ}(a), B = \operatorname{circ}(b)$):
     - Prove exact CSS commutativity $H_X H_Z^\top = 0$ over $\mathbb{F}_2$ (for ALL $L \ge 1$ and ALL $a, b \in R_L$!).
     - Prove the exact **Kernel / Ideal Dimension Theorem:** $\dim_{\mathbb{F}_2} \ker(A) = \deg \gcd(a, t^L - 1)$ and $\dim_{\mathbb{F}_2} \operatorname{im}(A) = L - \deg \gcd(a, t^L - 1)$.
     - Prove the exact **Lifted-Product Künneth / GCD Dimension Theorem (`k_LP = 2K`):**
       $$k(a, b, L) = 2L - \operatorname{rank}_{\mathbb{F}_2}(H_X) - \operatorname{rank}_{\mathbb{F}_2}(H_Z) = 2 \deg \gcd(a, b, t^L - 1)$$
       unconditionally for ALL $L \ge 1$ and ALL $a, b \in \mathbb{F}_2[t]$ (first check if $L$ odd vs $L$ even has any edge case — e.g., when $(t^L - 1)$ has repeated factors for even $L$, does $\operatorname{rank}([A \mid B]) = L - \deg \gcd(a, b, t^L - 1)$ STILL hold over $\mathbb{F}_2[t]/(t^L - 1)$? Verify algebraically FIRST: since $\mathbb{F}_2[t]$ is a PID, the image of $(a, b) : R_L^2 \to R_L$ is the ideal $(a, b, t^L - 1)/(t^L - 1) = (d)/(t^L - 1)$ where $d = \gcd(a, b, t^L - 1)$, whose $\mathbb{F}_2$-dimension is ALWAYS $L - \deg d$ for EVERY $L \ge 1$, even or odd! And $\operatorname{rank}(H_Z) = \operatorname{rank}([B^\top \mid A^\top]) = L - \deg \gcd(b^*, a^*, t^L - 1) = L - \deg d^* = L - \deg d$ because $\gcd(a, b, t^L - 1)^* = \gcd(a^*, b^*, t^L - 1)$ and $\deg(d^*) = \deg(d)$ since $d \mid (t^L - 1) \implies t \nmid d$!).
       WAIT — check that edge case $t \nmid d$! Since $(t^L - 1)$ has constant term $1$ in $\mathbb{F}_2[t]$, EVERY divisor $d \mid (t^L - 1)$ has constant term $1$, so $\deg(d^*) = \deg(d)$ unconditionally for ALL $L \ge 1$!
   - Also formalize the general **Multi-Block Lifted-Product ($m \times n$ matrix over $R_L$) CSS Orthogonality Theorem** ($H_X H_Z^\top = 0$ for Panteleev-Kalachev lifted products over any commutative ring with involution!) AND check our concrete `P = 127` and bivariate-bicycle `math0#441` parameters directly in the Lean kernel as non-vacuity witnesses (exact `k` on the concrete `P = 127` / cyclic polynomials from `qldpc_break150/deliverable/`!).
   - Also check whether `qldpc_break150/deliverable/` states a specific $k_{\mathrm{LP}} = 2K$ lifted-product scaling formula for higher-size base matrices ($m \times n$ matrices over $R_L$); read `qldpc_break150/deliverable/README.md` and `RESULTS.md` first so our Lean theorems cover BOTH the $1 \times 1$ bivariate-bicycle exact law AND whatever exact $k_{\mathrm{LP}}$ theorem `math0#441` studies!

## Workspace & Deliverables
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/`
- Deliverable package directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/deliverable/`
  - `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml`, `lake-manifest.json` (`packages = []` — 100% `Init`-only!)
  - Root module `QldpcKunneth.lean` + clean submodules `QldpcKunneth/*.lean`
  - `AxiomAudit.lean` (`#print axioms` on EVERY main theorem + full-library constant sweep confirming ONLY `[]`, `[propext]`, `[propext, Quot.sound]` — ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`, ZERO custom axioms!)
  - `README.md` (passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`, ZERO internal IDs, ZERO host paths, ZERO em dashes)
  - `SHA256SUMS` covering all files in `deliverable/` (excluding `.lake/` and `SHA256SUMS`).

## Build & Verification Protocol (MUST USE LEAN ADMISSION POOL & CORRECT FLAGS!)
- Use `--wait-seconds 600` (NOT `--pool-wait`) and run `lake env "$HOME/.local/bin/leanchecker" --fresh` (WITH `lake env` in front!):
  ```bash
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --pool lean --wait-seconds 600 --min-mem-gib 4 --timeout-seconds 600 -- \
    bash -lc 'cd ... && lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth && lake env "$HOME/.local/bin/leanchecker" --fresh AxiomAudit'
  ```
- Self-verify in an isolated copy under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/qldpc_kunneth_selfcheck/`, then delete that snap.
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> `0/0`.

## Final Report (`<= 45` lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/OPUS56_QLDPC_KUNNETH_LEAN_REPORT.md` with exact theorem statements proved, concrete `P=127` / BB non-vacuity checks, module/theorem/constant counts, clean build & `lake env leanchecker --fresh` times/RCs, exact `#print axioms` summary, `apros` result, and `SHA256SUMS` count.
