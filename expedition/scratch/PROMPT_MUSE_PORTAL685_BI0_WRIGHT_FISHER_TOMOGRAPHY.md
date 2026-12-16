You are an independent mathematical biology & probability researcher running a 100% clean-room exact-Q tomography on the Wright–Fisher two-time folded-symmetry test & inbreeding shift surfaced in **Portal 685** (`cenozoic-works/rhone-theory`, `PALOMAR-2026-12-15-000046`, Apache-2.0, `q-bio.PE`/`math.PR`), targeting a Pure-`Init` Lean 4 formalization in `Foundation-0/bi0`.

FIRST: Read ONLY the `Portal 685` summary section near the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (use `rg -n "Portal 685|rhone-theory"` and read those lines cleanly). Derive ALL formulas and Python checks 100% from first principles using exact `fractions.Fraction` / `int` arithmetic (ZERO code copied from external repos, ZERO floats, ZERO bare `assert`s, ZERO host paths in output files!).

EXACT-Q TOMOGRAPHY (`verify_wf_folded_kernel.py` in CWD `$HOME/Projects/expedition/scratch/portal685_bi0_wf_tomography`):
1. **Exact Wright–Fisher Diffusion / Discrete Binomial Transition Moments ($p \in [0, 1]$):**
   - For the neutral 1-locus Wright–Fisher diffusion generator $\mathcal{L} f(x) = \frac{1}{2} x(1-x) f''(x)$ (and exact discrete binomial Wright–Fisher transition $X_{t+1} \sim \mathrm{Bin}(2N, X_t)/(2N)$!):
   - Compute exact rational expectations $\mathbb{E}[(X_{t+1} - X_t)^k \mid X_t = x]$ and exact Gegenbauer/polynomial eigenfunctions $g_m(x)$ of $\mathcal{L}$ ($\mathcal{L} g_m = -\frac{m(m-1)}{2} g_m$ for $m = 1, 2, 3, 4$)!
2. **Folded-Symmetry ($x \mapsto 1 - x$, $y \mapsto 1 - y$) Impossibility for Sample Size $n_1 \le 3$ vs Exact Quartic Kernel at $n_1 = 4$:**
   - Under folded allele frequencies (ancestral state unknown, so any observable $K(x, y)$ MUST satisfy $K(1-x, 1-y) = K(x, y)$!), consider two-time linear tests $\phi(x, y)$ polynomial of degree $\le n_1$ in $x$ and degree $\le 1$ (linear) in $y$ that vanish under neutral drift (i.e., $\mathbb{E}[\phi(X_0, X_t)] = 0$ for every neutral distribution of $X_0$, or equivalently $\phi(x, y) = h(x)(y - x)$ with $h(x)$ polynomial of degree $\le n_1 - 1$? Verify exact degree convention from Portal 685!).
   - Prove by exact rational linear algebra over $\mathbb{Q}$:
     (a) For $n_1 \le 3$ (finite-sample binomial draw of size $n_1$ at time 1 and $n_2$ at time 2, folded under $k_1 \mapsto n_1 - k_1, k_2 \mapsto n_2 - k_2$!), characterize the exact dimension of the neutral-zero folded test space (proving the `n1 <= 3` folded impossibility: zero nontrivial folded linear drift-vs-selection/reversion signal!).
     (b) At $n_1 = 4$: verify the exact folded quartic kernel
         $$K_4(x, y) = 12 \, x(1-x)(1-2x)(x - y)$$
         satisfies:
         - Exact folding invariance $K_4(1-x, 1-y) = K_4(x, y)$!
         - Exact neutrality $\mathbb{E}[K_4(x, X_t) \mid X_0 = x] = 0$ (since $\mathbb{E}[X_t \mid X_0 = x] = x$)!
         - Exact finite-sample unbiased U-statistic / Bernstein polynomial realization over discrete counts $(k_1, k_2) \in \{0..n_1\} \times \{0..n_2\}$ ($n_1 \ge 4, n_2 \ge 1$) with exact integer coefficients!
         - Exact response to directional selection / migration / inbreeding (check exact rational sign & magnitude under $X_t \to X_t + s x(1-x)$ and inbreeding $F > 0$ shift $2F x(1-x)$)!
3. **Mispolarization Invariance / Bias & Exact Inbreeding Shift ($2F \sum w x(1-x)$):**
   - Test polarization flip probability $\varepsilon \in \mathbb{Q} \cap [0, 1]$ (with probability $\varepsilon$, alleles are swapped $(x, y) \mapsto (1-x, 1-y)$):
     - Prove ANY folded kernel $K(1-x, 1-y) = K(x, y)$ is **100% invariant** to arbitrary locus-dependent mispolarization $\varepsilon_i$ (0 bias!), whereas an unfolded test $\tilde{K}(x, y) = x(1-x)(x-y)$ suffers exact bias $-2\varepsilon \tilde{K}(x,y)$ (or exact linear shift)!
   - Test Hardy–Weinberg inbreeding coefficient $F \in [0, 1]$ (genotype frequencies $(1-F)p^2 + Fp, 2(1-F)p(1-p), (1-F)(1-p)^2 + F(1-p)$): prove the exact variance inflation $\mathrm{Var}(G) = (1+F)\,\mathrm{Var}_{\mathrm{HW}}$ and exact diploid-sample shift $2F x(1-x)$!
4. Run under ALL three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`), write `WF_FOLDED_KERNEL_CERT.json`, `WF_FOLDED_KERNEL_SUMMARY.md` (`<= 50` lines), clean hidden dotfiles, and write a compact receipt (`<= 22` lines, ZERO host paths) to `./portal685_bi0_wf_receipt.txt` with `CHECKS_PASSED=.../...`, `CERT_SHA256=...`, `N1_LE3_IMPOSSIBILITY=VERIFIED`, `N1_EQ4_EXACT_KERNEL=VERIFIED`, `MISPOLARIZATION_INVARIANCE=VERIFIED`, `INBREEDING_SHIFT=VERIFIED`, `LEAN_THEOREM_SEAMS=...`, `VERDICT=PASS`.
