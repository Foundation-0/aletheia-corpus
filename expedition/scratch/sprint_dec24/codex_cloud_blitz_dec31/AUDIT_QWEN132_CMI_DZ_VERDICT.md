I'll begin the read-only audit by reading both files in bounded slices.

Script fully read (~330 lines). Continuing with REPORT.md in slices.

Both files fully read (REPORT.md 3234 lines in 8 slices; script ~330 lines in one slice). Now I'll verify the hardest inequalities by hand and pin exact line numbers for citations.

VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 5

# Blinded Referee Audit — CMI Constants & Dales–Żelazko Obstructions

Scope: static, read-only. Both files read in full (REPORT.md 3234 lines in ≤450-line slices; script 330 lines). I did **not** execute the script (no shell in this audit); the report's execution claim (REPORT.md:36–40) is taken as reported. All inequalities below were re-derived by hand.

## Theorem ledger (1 line each)

| Result | Status | Hand-check |
|---|---|---|
| 383/100 refutation (REPORT.md:24, 2846–2852) | ✅ | Sharp constants 1/√ln2≈1.2011 and 1/ln2≈1.4427 both < 3.83; certified brackets non-vacuous. |
| Thm 1 hypercube √2 (146–230) | ✅ | Donsker–Varadhan with uniform prior: Σln cosh(taᵢ)≤n ln cosh t; supₜ{t\|b\|−ln cosh t}=φ(\|b\|); BSC((1−b)/2) witness exact; φ(x)=Σx²ʲ/((2j−1)(2j)) verified by integrating φ''=1/(1−x²). |
| Thm 2 iid 1/√ln2 (340–505) | ✅ | S⟂W ✓; (X,X′)⟂S and X′⟂(S,X,W) give ghost marks iid Bern(q) independent of (Sᵢ,train mark) given W=w; row info exactly F(p,q)=mφ(v/m); ∂ₘF=½ln(1−v²/m²)≤0 ✓; m=(1+v²−(p+q−1)²)/2 ✓; h′,h″ re-derived and match (451–462); h″ strictly decreasing, h(1)=L ⇒ h≥Lv²; Jensen chain ✓; memorization witness I=nL exact for all n. |
| Thm 3 frontier H⁻¹(c) (559–722) | ✅ | B′=(1−x)h″, B(0)=−L, B(1)=0 ⇒ unique contact a∈(0.6,0.61) (hand: B(0.6)≈−2.9e−4, B(0.61)≈+2.6e−3); tangent-below-h on both convex/concave pieces ✓; lookup gap v(1−1/N)ⁿ, I→nh(v), I≤nh(v) ✓; flagged mixing gives envelope in closure; dual = Fenchel biconjugate ✓. |
| §7 attainment iff τKₙ(a)≤1 (724–870) | ⚠️ P1 | Sufficiency fully checked (Hölder, ∫f=1, Kₙ=∫fⁿ); necessity compressed — see P1-1. |
| Thm 4 R≤I/(n ln2) (874–915) | ✅ | Forced coordinates ⇒ H(S\|W,Z̃)≤(n−EB)L; nR≤EB; θ-mixture attains every budget. |
| Thm 5 C_β=1/λ_β, β=2 golden ratio (929–1010) | ✅ | G convex, vertex values {1, e^{(1−β)λ}, (e^λ+e^{−βλ})/2} ✓; rare-event limit F/(q−βp)→λ via e^λ+e^{−βλ}=2 ✓; x³−2x²+1=(x−1)(x²−x−1) ✓; hand: F(p,q)/(q−2p)≈0.4812081 < 1000/2078≈0.4812320 (margin ~2.4e−5, enclosure ~1e−20). |
| §10 evaluated CMI (1014–1290) | ✅ | I_eval=(n−1)L+φ(v) re-derived via (S,c)~(S̄,1−c) table symmetry; 2e₀=E(2q−1)²−(1−2m) verified algebraically; conditional Pinsker + (n−1)I(Sᵢ;L,S_j)≤I(S;L\|S_j)≤nc ✓; δ²/c≤3/2 or <768/385 ✓; asymptotic 2ln(n+1) step correct but compressed (P2-3). |
| §11 shattered minimax (1294–1380) | ✅ | ½Σpⱼ(1−pⱼ)ⁿ ✓; (n/(n+1))^{n+1}≥1/4 ✓; d=2,n=1: R=1/4, I=L/4 matches script channel. |
| §12 coupon-collector proper refutation (1382–1440) | ✅ | μ≥1 via (1−1/x)^x≥1/4; negative correlation ⇒ EU²≤μ+μ²; CS ⇒ E[U/(1+U)]≥1/3; nR≥dr/3; (3/2,1/2) exponential pair valid (sum=2, product 3/4<1); r arbitrary ⇒ no O(d). Rigorous. |
| §13 Ω_C(d) with training errors (1442–1537) | ✅ | Overlap ΣⱼI(W;S_{B_j})≤2I via chain rule ✓; goodness ≥1−1/(2a)−1/16 (two-sided Chebyshev covers count=0) ✓; 43b/128≥b/4 ✓; per-site Pinsker valid **because z includes labels** (P2-4). |
| One-inclusion lemma + Thm 6 120d (1547–1640) | ✅ | Induction needs inclusion–exclusion \|E(V₀)\|+\|E(V₁)\|=\|E(∪)\|+\|E(∩)\| (implicit in text); Hall ⇔ induced-subgraph bound ✓; outdegree=errors ✓; H_b(p)≤2√p ✓ (2/e+√p≤2); Σ√(pⱼpₖ)≤(3/2)Σpⱼ ✓; 6d·5·4=120d ✓; n<5: 4L<120 ✓; scope correctly limited to evaluated CMI. |
| Thm 7 M²=M (1742–1775) | ✅ | MA left ideal ⊋M ⇒ MA=A; M²=M(AM)=(MA)M=AM=M. M_r(k) principal witness ✓. |
| Thm 8 Σgʲ (1825–1890) | ✅ | M^{j+1}=ΣMʲxᵢ ✓; D-division-ring quotient ✓; truncated free algebra sharp ✓. |
| Thm 9 binom(g+k−1,g) (1894–1935) | ✅ | Hockey-stick ✓; K[t]/tᵏ residue-degree necessity ✓; Gelfand–Mazur ✓. |
| Thm 10 semisimple top (1967–2065) | ✅ | Nakayama minimal-list argument ✓; Mᵢ/JMᵢ≅B(1−eᵢ)⊕(J/J²)eᵢ ✓; ceiling formula and a_{ji} criterion algebra checked. |
| M₃(Λ⁴) amplification (2150–2270) | ✅ | μ=⌈(s−1+r)/s⌉=2 ✓; AX+AY=M verified entrywise (col1 spans J, cols2–3 free); top 18 vs A/J 9 ⇒ 1 generator impossible ✓; dim 144, J⁴=9, J⁵=0 ✓. |
| Thm 11 μ(J)≤1+(g−1)N (2343–2400) | ✅ | Schanuel/fiber-product J⊕Aᴺ≅A⊕⊕Mᵢⁿⁱ ✓; top multiplicity [1+(g−1)N]nⱼ re-derived ✓; M₂(truncated free r=3,k=4) dim 160, top 8 ✓. |
| §24–26 stabilization, C[[t]] (2404–2520) | ✅ | Nakayama on f.g. Jᵏ ✓; σ(t)={0} vs ‖tᵏ‖≥cᵏ‖1‖ contradiction via bounded inverse on closed tA ✓. |
| Thm 12 commutative Banach (2540–2700) | ✅ | Zorn chain-union ✓; Lemma 2 closedness ✓; prime via I=K+a(I:a) ✓; boundary-spectrum normalized-resolvent argument ✓; ACC maximal infinite-codim ideal ⇒ domain ⇒ C contradiction ✓. Fully rigorous. |
| Thm 13 conditional collapse (2732–2800) | ✅ | k-fold lift/split residual ≤(C‖1−P‖)ᵏbₖ ✓; Riesz ⇒ J finite-dim ✓; 4-way equivalence cycle ✓; limitations honestly stated (2802–2812). |

## Findings

### P1-1 — §7 necessity: equality characterization asserted, not proved (REPORT.md:805–858)
The sharp attainment criterion "τKₙ(a)≤1 **precisely**" (REPORT.md:753–757) rests on: (i) conditions 1–4 listed at 807–812 with no derivation; (ii) the detailed-balance measure identity at 816–824 stated as "comparing posterior probabilities … gives"; (iii) "unequal likelihood ratios force the loss to be binary almost surely" at 833 with no argument. I verified the downstream steps (normalization c_w=1 since ∫r dP_w=p+q=1; partition/martingale domination 1≥τKₙ(a) at 838–858 is correct), but the equality-case lemma is the load-bearing omission. **Repair:** add a lemma proving (a) equality in H(S|W,Y)≤ΣH(Sᵢ|W,Yᵢ) ⇔ conditional row factorization; (b) equality in the marking data-processing step ⇔ losses binary a.s. on the branch (continuous loss values strictly lose information under Bernoulli marking); (c) strict Jensen for H on the linear piece forces row gaps ∈{a,1} with common sign; (d) F(p,q)=h(v) ⇔ p+q=1; then derive the 0ⁿ-vs-1ⁿ posterior ratio identity explicitly from (a)+(d). Sufficiency (761–803) needs no change.

### P2-1 — "uniformly randomized order" phrasing (REPORT.md:394)
An order drawn independently of Sᵢ would make Yᵢ⟂Sᵢ (zero information). The math is correct only because Yᵢ=(M_{i,0},M_{i,1}) is in **slot order**, so Sᵢ *is* the order. State this explicitly to prevent misreading of the row experiment.

### P2-2 — one-site marginal cost unproved (REPORT.md:688)
"Each costs at most h(v)" for the one-site marginal is asserted. It is true: the marginal channel has information φ(v)/2, and φ(v)/2 ≤ Lv²/2 ≤ h(v) (φ(v)/v² increasing to L; h≥Lv²). Add this one line.

### P2-3 — asymptotic 2ln(n+1) step compressed (REPORT.md:1273–1283)
Correct but cryptic. Expand: I(S;L,j,q) ≤ nc + H(j|L) + I(q;S|L), and q⟂S|(L,k) with k the ghost count gives I(q;S|L)≤H(k|L)≤ln(n+1); then condition on (j,q) (t uniform weight-j, ghosts iid Bern(q), S uniform) and run the Thm 2 row argument. I reconstructed this fully; no mathematical gap.

### P2-4 — §13 supersample must include labels (REPORT.md:1509–1518)
The per-site Pinsker bound I(W;S_{B_j}|z)≥2·2^{−4a}(qⱼ−pⱼ)² is valid **only** because z fixes the target labels, making the error indicator a deterministic function of W. With labels treated as fresh randomness the inequality is false (e.g. "predict seen label, else fair coin" gives I=0 but q−p=π/2). Say "conditional on the supersample locations **and labels**".

### P2-5 — logbox fixed precision, no width guard (verify_cmi_dales_zelazko.py:30–41)
Sound for every positive rational, but with n=40 the enclosure is vacuous for extreme x (e.g. x=2^{−12} gives |z|≈0.9995, remainder ≈24). All actual call sites are well-conditioned (max |z|=0.6 at the tangent check, width ~1e−18; margins: B(3/5)≈−2.9e−4, rare-event ≈4.2e−7 absolute, h(1/2) bracket margin 4e−5), so every current certificate is non-vacuous. Add `assert r < some_tolerance` or adaptive n for future reuse.

## Code & verification integrity

- **Bare asserts / `-O`:** all checks are bare `assert`s, but verify_cmi_dales_zelazko.py:4–5 (`if not __debug__: raise RuntimeError`) makes `-O` fail loudly at import — **no `-O` vulnerability**. Not a finding.
- **Exactness:** only `Fraction` imported; all arithmetic int/Fraction; `mul` loop instead of `**`; `choose` uses exact divisibility at each step; no float/complex literals, no `pow`. Matches REPORT.md:36–40 AST claims.
- **Enclosures:** `logbox` atanh-series geometric remainder bound correct (REPORT.md:2762–2772); `lin` handles negative coefficients; `kl` implements 0ln0=0; `cost` m=0 convention ✓.
- **Non-vacuity & faithfulness:** ln2, 1/ln2, 1/√ln2, √2, e (E₁₂+1/(12·12!) tail ✓), D(3/4‖1/2), D(1/2‖1/3), h(1/2)∈(0.23,0.231) (true value 0.2300401), tangent signs at 3/5, 61/100 (B(a) computed exactly as h(a)+(1−a)h′(a)−L), golden-ratio bracket, rare-event 1000(q−2p)>2078F — all re-derived and match the report table (2820–2835).
- **Channels:** BSC ratio dict 3^{n−j}/2ⁿ exact ✓; common-sign channel {2ⁿ(1−ε):1−ε, 2ⁿε:ε} ⇒ I=nL−H_b(ε) ✓; prefix channels 2ʳ ✓; 256 supersamples with distinct-case exact product {1:6/16, 9/5:9/16, 1/5:1/16}² (re-derived ✓), collision case I<2h(1/2) ✓, gap 9/32=v(1−1/4)² ✓ (line 169); K₂=7/3=9/4+1/12 ✓ (line 175).
- **VC:** d=2,n=1 channel {1:½,2:½} ⇒ I=L/4, err/8=1/4 ✓ (196); coupon μ≥1, EU²≤μ+μ², 3μ²≥μ+second for r,d≤3 ✓ (203–204); goodness 43/128≥1/4 ✓ (205); all 255 classes on 3 points, edges≤dim·|V| ✓ (208–213); n−⌊n/5⌋≤4(⌊n/5⌋+1) checked n=5..99, trivially true for all n ✓; 6·5·4=120 ✓ (216).
- **Algebra:** word counts rⁱ and binom(r+i−1,i) ✓; F₄ via u²=1+u ✓; M₂ truncated-free dim 160, layers 4·3ˡ, top 8, 2-generator identity ✓ (252–253); wedge associativity all 16³=4096 triples with signs ✓; M₃(Λ⁴): Jˡ={weight≥l}, dim J⁴=9 (292), top 18 (295), M²=M, dim A/M=3, AX+AY=M ✓ (299); triangular orders 2–8: Jˡ={j−i≥l}, top multiplicity 1+(i>0), generators A(1−Eᵢᵢ)+AE_{i−1,i} ✓. Signs dropped in `times` only for span membership (products are ±basis or 0) — legitimate; associativity checked separately with signs.
- Embedded copy (REPORT.md:2884–3207) matches the standalone script; execution claims are reported, not re-run here.

## Bottom line
All headline constants, witnesses, and proof cores survive hand verification: C_cube=√2, C_iid=1/√ln2, C_int=1/ln2, C₂=1/ln φ, 120d evaluated-CMI bound, M²=M collapse, M₃(Λ⁴) two-generator obstruction, and the commutative Banach theorem. One genuine proof-compression (P1-1, §7 necessity) needs expansion before publication; five minor clarifications/robustness notes. Scope claims (N0/N1/N2, `NO_FORCED_LINK`, open full-CMI and noncommutative conjectures) are honest and consistent with what is proved.