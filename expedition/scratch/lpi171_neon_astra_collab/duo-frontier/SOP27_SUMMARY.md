# SOP-27 Summary — `duo-frontier` (LPI-171)

SOP-25 why-peel × SOP-27 four-test sieve (T1 bug/capacity/intrinsic, T2 basis/metric swap, T3 dual/quotient flip, T4 kernel certificate; no T4 ⇒ `FALSE_BEDROCK_SUSPECT`) applied to all 4 boundaries + 2 auxiliary controls. Full peel: `SOP27_WHY_PEEL_DUO_FRONTIER.md`.

1. **B1 generic $(m+1)$-term `abc`:** simultaneous $1+\varepsilon$ because all maximal minors $\Delta_j=\pm y_j/\prod y_i$ share one rank-1 pole + one $\gamma(w)$; product formula cancels $\sum\log|y_i|_w$, leaving slope $(1-1/B)$, $m$ only as $\log m$. Old bounds summed $\binom m2$ / $2m-3$ separate radical terms. BB escapes via kernel-verified relation witnesses ($V^2+4U(1+U+V)$, norm 13; $V^2-4U$, norm 5) with $h\ge2\log\mathrm{rad}-2\log2$.
   - "Exclusion necessary" = **TRUE_BEDROCK** (T4: BB witness). "$E$ irreducible" = **FALSE_BEDROCK_SUSPECT** (T3: Subspace-Theorem-style stratified descent classifies every exception).
2. **B2 Möbius Case 4:** Bézout-2 two-point intersection blocks 2 anchors (TRUE_BEDROCK, T4); 3-point cancellation $z_0(z_2-z_1)=(R_{01}-R_{02})c$ kills the ghost root (T4) but $\Delta_N=\frac{5(3N-10)}{(N+5)(3N+10)}\to0$ with $|c-c'|=1$ — raw-coordinate metric is not $\mathrm{PGL}_2$-invariant. Case 4 = **FALSE_BEDROCK_SUSPECT** (T2: 4-point cross-ratio rigidity swap).
3. **B3 non-primitive mixed powers:** **TRUE_BEDROCK** (T4: `crt_nonprimitive_4567_exists` + `crt_ratio_grid_dense`). LCM-weight lattice obstruction: $\mathrm{lcm}(4,5,6,7)=420$; weight vector $w=(2,1,0,1)$ forces $a{=}210=\mathrm{lcm}(5,6,7)$, $b{=}84=\mathrm{lcm}(4,6,7)$, $c{=}300=5\mathrm{lcm}(4,5,6)$; powers $x{=}s^{53}t^{21}r^{75}, y{=}s^{42}t^{17}r^{60}, z{=}s^{35}t^{14}r^{50}, w{=}s^{30}t^{12}r^{43}$.
4. **B4 iterated shifts:** quantifier swap is a tautology (T4); uniform $h-\varepsilon$ = **TRUE_BEDROCK** (T4). Sharpness of explicit $(h-1)^2/(n+1)$ = **FALSE_BEDROCK_SUSPECT** (T2 lead: per-step $N_j=q^j$ gives $h(h-1)/2/(n+1)<(h-1)^2/(n+1)$ for $h>2$).
5. **Aux:** constant-intercept $\deg h\ge1$ sharp = **TRUE_BEDROCK** (T4, survives log-basis swap); tower-scale constants = **FALSE_BEDROCK_SUSPECT** (inherited, no T4).

Score: 5 TRUE_BEDROCK (all T4 kernel-verified), 4 FALSE_BEDROCK_SUSPECT (T2/T3 leads open). No git repos touched; nothing pushed.
