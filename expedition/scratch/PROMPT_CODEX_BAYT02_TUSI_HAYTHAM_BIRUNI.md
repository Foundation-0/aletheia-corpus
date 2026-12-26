# Task: Exact-Q Discriminant Caustics & Conditioning Bounds in Sharaf al-Din al-Tusi, Ibn al-Haytham, and al-Biruni (`Foundation-0/bayt-al-hikma`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator historical mathematical physics strike for **`Foundation-0/bayt-al-hikma`**.

## Mandatory Constraints
1. **Strict `OWN_TERMS_FIRST` Historical Honesty (Law 5):** Respect every historical treatise on its own mathematical terms! Zero anachronistic claims, zero vocabulary smuggling, zero unverified historical dates or manuscript quotes. Clearly distinguish classical geometric/algebraic constructions (`N0`) from our exact-$\mathbb{Q}$ discriminant/conditioning certificates (`N1`).
2. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `BAYT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
3. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/bayt-al-hikma.git` into `$HOME/.cache/aletheia-work/bayt-caustics-conditioning`, inspect existing directory layout (including PR `#37`'s style — strictly disjoint directory with ZERO file overlap with PR `#37`!), create branch `feat/tusi-haytham-biruni-caustics` from `main`, push and open PR on `Foundation-0/bayt-al-hikma`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
4. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bayt_kashi_radix_receipt.txt` (to match `Foundation-0/bayt-al-hikma` repository conventions cleanly and stay 100% disjoint from PR `#37`!)

## Scientific Objectives (Exact-Q Algebraic Certificates, Caustic Boundaries & Finite-Precision Conditioning)
Prove and certify in exact rational arithmetic (`fractions.Fraction` / `int`, independent zero-shared-code verification where applicable) three exact mathematical-physics operators from classical Islamic mathematics:

1. **Sharaf al-Dīn al-Ṭūsī's Cubic Discriminant & Root-Sensitivity Wall (*al-Muʿādalāt*, $x^3 + c = a x^2$):**
   - Formalize al-Ṭūsī's exact maximal-value construction on $f(x) = a x^2 - x^3$ for $a, c > 0$:
     - Exact critical point $x_0 = 2a/3$, exact maximum $M = f(x_0) = 4a^3/27$, and exact shifted-variable reduction $x = x_0 \pm y$:
       $$a x^2 - x^3 - c = \left(\frac{4a^3}{27} - c\right) - a y^2 \mp y^3 = 0.$$
     - Prove exact-$\mathbb{Q}$ root-count trichotomy across the discriminant caustic $\Delta_T = 4a^3 - 27c$: `2` positive real roots for $\Delta_T > 0$, coalescing double root $x = 2a/3$ at $\Delta_T = 0$, `0` positive real roots for $\Delta_T < 0$.
     - Derive exact square-root sensitivity bound near the fold caustic $\delta = M - c > 0$: $y_{\pm} = \sqrt{\delta / a} \mp \frac{\delta}{2a^2} + O(\delta^{3/2})$, with exact rational lower/upper brackets verifying $\frac{dx}{dc} \sim \pm (4 a \delta)^{-1/2}$ blow-up AND exact sexagesimal (base-60) / `FP16` / `FP32` coefficient rounding thresholds that falsely flip solvable cubics into unsolvable ones (or vice versa) across $\Delta_T = 0$!

2. **Ibn al-Haytham's (*Alhazen's*) Circular/Spherical Mirror Reflection Quartic & Catacaustic (*Kitāb al-Manāẓir*, Book V):**
   - Given source $A = (x_A, y_A)$ and eye $B = (x_B, y_B)$ relative to unit circle $x^2 + y^2 = 1$, derive the exact algebraic reflection condition for boundary point $P = (u, v)$ ($u^2 + v^2 = 1$): equal angles with radial normal $P$ gives exact polynomial equation in rational Weierstrass parameter $t = \tan(\theta/2)$, $(u, v) = \left(\frac{1-t^2}{1+t^2}, \frac{2t}{1+t^2}\right)$, yielding an exact quartic $Q_{A,B}(t) = 0$ with integer/rational coefficients whenever $A, B \in \mathbb{Q}^2$!
   - Construct exact rational Pythagorean configurations $(A, B) \in \mathbb{Q}^2$ spanning:
     - Inside vs outside the **catacaustic** (exact quartic discriminant $\Delta_4(A, B) = 0$, separating `2` vs `4` real stationary reflection points — and distinguishing physical convex exterior reflections from concave interior reflections!),
     - Exact exact-$\mathbb{Q}$ symmetric special cases (e.g., $|A|=|B|$ where the quartic factors explicitly into quadratics, giving exact closed-form caustic threshold!),
     - Exact Sturm-sequence (`fractions.Fraction` exact polynomial remainder sequence!) real-root counter certifying exact root-count transitions across $\Delta_4 = 0$,
     - Finite-precision (`FP16`, `FP32`, `base-60` $k$-place truncation) root-flip and missed-reflection cliffs near the catacaustic!

3. **Al-Bīrūnī's Mountain-Dip Geodesic Radius Formula (*Qānūn al-Masʿūdī*) & Small-Angle Cancellation Conditioning:**
   - Analyze $R(h, \theta) = \frac{h \cos\theta}{1 - \cos\theta} = \frac{h \cos\theta}{2 \sin^2(\theta/2)}$:
     - Prove exact logarithmic sensitivity $\frac{\partial \ln R}{\partial \ln \theta} = -\frac{\theta}{\sin\theta \cos\theta} \cdot (1 + \cos\theta) = -\frac{2\theta}{\sin(2\theta)} \cdot \frac{1+\cos\theta}{1} = -\frac{\theta \cot(\theta/2) + \dots}{...}$ — derive the **exact closed-form derivative** $\frac{d\ln R}{d\theta} = -\frac{1}{\sin\theta} - \tan\theta$ (verify exact algebraically: $\frac{d}{d\theta}[\ln\cos\theta - \ln(1-\cos\theta)] = -\tan\theta - \frac{\sin\theta}{1-\cos\theta} = -\tan\theta - \cot(\theta/2) = -\frac{1}{\sin\theta \cos\theta}$? Verify exact trig identity carefully in Python/exact algebra and prove exact formula!) and its exact asymptotic $-2/\theta$!
     - Quantify exact catastrophic bit-loss of naive $1 - \cos\theta$ vs half-angle $2\sin^2(\theta/2)$ across small dip angles $\theta \in [1', 60']$ (specifically including al-Bīrūnī's famous Nandana measurement $\theta = 34'$!) in `FP16`, `FP32`, `FP64`, and base-$60$ sexagesimal truncation (`2, 3, 4, 5` sexagesimal places).
     - Derive exact rational error-propagation envelopes for measurement uncertainty $(\delta h, \delta \theta)$, demonstrating honestly why angular precision dominates altitude precision by orders of magnitude!

4. **Mandatory Recursive "Why?" Peeling to Mathematical/Physical Bedrock:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* across all three classical problems down to exact bedrock (discriminant coalescence / fold singularity $\Delta = 0$, catastrophic cancellation near removable $0/0$ limits, and exact geometric optics Fermat stationarity), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/bayt-al-hikma`)
1. Inspect `Foundation-0/bayt-al-hikma` structure (and `gh pr view 37 --repo Foundation-0/bayt-al-hikma --json files` to guarantee 100% disjointness from PR `#37`!) and create a clean self-contained subdirectory on branch `feat/tusi-haytham-biruni-caustics`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), standalone exact-$\mathbb{Q}$ Sturm/discriminant/sexagesimal verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/bayt-al-hikma` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/bayt-caustics-conditioning` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bayt02_tusi_haytham_biruni_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR37=YES`
- Exact theorem/Sturm/discriminant/conditioning numbers for al-Ṭūsī, Ibn al-Haytham, and al-Bīrūnī (`34'` Nandana numbers!)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
