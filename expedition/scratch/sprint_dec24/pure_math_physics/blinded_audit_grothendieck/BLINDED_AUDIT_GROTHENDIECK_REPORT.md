# Blinded Adversarial Audit — Real Grothendieck Constant Lower Bounds K_G(4)..K_G(8)

VERDICT: AUDIT_PARTIAL

**The five lower bounds survived every attack. The PASS is withheld for one reason: a sentence in the proof describes a check that the submitted verifier does not perform (finding F1).** The brief allows PASS only if every paper-to-code correspondence holds with zero gaps, and this one does not hold as written. F1 affects no bound: the stated, stronger check is true for all five orders, and I verified it exactly. Correcting one sentence, or passing `mu_lo` in one line of code, removes the only obstacle to PASS.

| Question | Result |
|---|---|
| Are the five numerical bounds valid? | Yes, on my hand audit of sections 1–6 plus an independent exact verifier |
| Does the proof cover independent signs, a ≠ b? | Yes. No step assumes a = b |
| Counterexample to any lemma or bound? | None found |
| Paper-to-code mismatches | One (F1), harmless |
| Novelty statement | The K_G(4) comparator is out of date (F2). The new bound still exceeds the later claim |

## 1. Findings

**F1. Tail check: the prose and the code differ (`REPORT.md:168`, `verify_grothendieck.py:277` and `:279`).**
- The report says `check_tail` compares with "a rational **lower** enclosure of L_c + μ²δ/S". The code passes `bound = mu_hi**2*(...)`, the **upper** enclosure.
- The code therefore proves C ≤ U_* for X ≥ tail. It does not prove the statement announced in section 3, G ≥ −δ. For even d these differ by the π enclosure (width of μ² under 5·10⁻²⁵). For d = 5 and 7, μ is rational and there is no difference.
- The final bound is unaffected, because section 2 needs only C ≤ U_*, and B is built from that same U_*.
- My verifier enforces the stronger printed statement. It holds with margins 8.4e-4, 3.2e-4, 1.1e-4, 5.8e-5 and 5.9e-5 for d = 4..8.

**F2. The K_G(4) benchmark is out of date.**
- A public claim opened on 20 December 2026, [physics-commons issue 4107](https://github.com/[REDACTED_EXCLUDED:recon_ref]/physics-commons/issues/4107), gives K_G(4) ≥ 9563625π²/62681888 > 1.505844804648. It is marked accepted and "AI-checked", with expert review pending and minor reviewer issues reported. I did not audit it.
- The submission compares only with 1.5055270762. Its supplied records file attributes the 1.505844804648 figure to a heuristic arXiv paper.
- The submitted bound still exceeds the later claim, by more than 0.000333478695. Against that claim the gain is about half the advertised 0.000651.

**F3. Editorial.**
- `REPORT.md` links to `r4_plain.txt`, `r4_optimized.txt`, `r4_warnings.txt` and `search/README.md`, which are not in the snapshot. The search description therefore cannot be audited; the proof does not use it.
- The verifier docstring cites a differently named report.
- The submitted verifier does not compare certificates with the parameter table in section 3. Mine does, and they agree.

## 2. Verified bounds

Each row is a chain of exact rational comparisons. The two decimals are themselves exact rationals p/10¹⁸, rounded toward each other's side, so *K_G(d) ≥ Q/(R²B) > left decimal > right decimal > benchmark*. The reduced fractions Q/(R²B) are in the appendix.

| d | Q/(R²B) exceeds | Cited benchmark | Benchmark is below | Gain exceeds | Witness/B |
|---:|---:|---|---:|---:|---:|
| 4 | 1.506178283344178396 | 9624375π²/63093368 | 1.505527076280575098 | 0.000651207063603 | 0.996415188 |
| 4 | same | 9563625π²/62681888 (F2) | 1.505844804648644555 | 0.000333478695 | |
| 5 | 1.552402662600003114 | 704/455 | 1.547252747252747253 | 0.005149915347255 | 0.996559574 |
| 6 | 1.586313126012124621 | 2625π²/16384 | 1.581281222708713768 | 0.005031903303410 | 0.996751740 |
| 7 | 1.611161921979651971 | 2048/1275 | 1.606274509803921569 | 0.004887412175730 | 0.996932777 |
| 8 | 1.630132150095932144 | 205065π²/1245184 | 1.625390646289535784 | 0.004741503806396 | 0.997095250 |
| 8 | same | 165/109 | 1.513761467889908257 | 0.116370682206 | |

All claimed decimals, gains, witness ratios and leaf counts (38, 39, 46, 51, 57) are reproduced. π² is bounded above by Machin's formula with 40 terms.

For even d my least admissible B is slightly smaller than the stored one, because my π enclosure is tighter. The stored B is larger, so it is a valid denominator. My verifier requires stored B ≥ required B, with relative excess below 10⁻²⁰.

## 3. Axis 1: analytic audit

I re-derived each formula by hand. This is a careful reading by an AI auditor, not a formal proof.

### The asymmetric sign question

The proof bounds the score for all pairs (a, b).
- With p = (a+b)/2 and v = (a−b)/2, polarization gives aᵀMb/D = ‖m₁(p)‖² − c‖m₃(p)‖² − ‖m₁(v)‖² + c‖m₃(v)‖². This is an identity for independent a and b. The case a = b is v = 0.
- The dangerous term is +c‖m₃(v)‖², which comes from the negative eigenvalue. It is kept throughout. It becomes 𝒲 in equation (1) and the (24/25)β term in the tail.
- The only constraint linking p and v is |p| + |v| = max(|a|, |b|) ≤ 1, which is correct for independent signs.
- Cauchy–Schwarz is applied only to squared norms or with nonnegative weights, never to the indefinite kernel.

### Step by step

| Step | What I checked | Result |
|---|---|---|
| §1 vectors | X_d has d coordinates. ‖X_j‖² ≤ L^{2(j−2)}(r²+u²) ≤ L^{2(j−1)}, so ‖X_d‖ ≤ R at midpoints and all fine nodes | Holds |
| §1 shared endpoints | Each endpoint is a separate occurrence in each adjacent cell, in M, T and both score sums. T = 2∏(2·total_j) | Holds; explicit in Axis 3 |
| §2 cut | Weights ξ/4, 1−ξ/2, ξ/4 sum to 1. C − score = ξ‖m₁(v)‖² ≥ 0 | Holds |
| §2 transfer | Derivative bound 2k! from r+iu = 2/(1−ix) − 1; factor count j−1+h; (1/80+1/48)/24 = 1/720; 2/W for numerator plus mass; 2h/L rounding; factor 2 for two lists | Holds |
| §3 L_c, equation (1) | Block multiplicities 1,3,3,1; K, J; ρ² coefficient B₀/2. Exact test with random p, v at d = 5 | Holds as an identity plus dropped squares |
| §3 (2), (3) | Weighted Cauchy–Schwarz, traceless norm √(1−e), completed square in ρ | Holds |
| §3 decagon | Annihilation at ±1, ±3 in Z[ζ₁₀]; maximum 24/5 over 32 signs | Holds |
| §4 (4), (5) | ψ bound, reflection of q_i > b₀, squaring sign, j(1+z) ≤ b₀ | Holds |
| §4 X in [0.1, 0.19] | Z ≥ Ȳ²; √Z ≤ X−eZ below Z = X²/(1+2eX); slope sign; concavity in Z above it | Holds |
| §4 d ≥ 5, X ≤ 0.1 | Tangent replacement, φ(m) by density filling, retained j₀ term | Holds |
| §5 | Moment identities, coefficient ratio ≥ A, (7), R′ ≥ 32 case, Y = 0 case, completed square in D_h/N_h² | Holds |
| §6 | Gram matrix, Bessel, \|z\| ≤ 2, five vertices of the pointwise LP, 4m²+2m curvature, interpolation of maxima, affine crossing in Z | Holds |
| Tail | α/β decomposition and parallelogram step | Mathematics holds; see F1 |

**Coverage.** The regions meet at closed endpoints: X ≤ 0.19 with Z ≤ 0.16; X ≤ 0.19 with Z ≥ 0.16; [0.19, 0.27]; [0.27, tail]; [tail, 1]. Order 4 additionally covers X ≤ 0.1, Z ≤ 0.011 by 20 abutting strips.

**Direction of the ratio.** Q is exact and B is an upper bound for max over a, b of aᵀMb. The code checks Q > 0 and 0 < witness ≤ B. So Q/(R²B) is a lower bound for K_G(d).

### Supplementary attacks (`indep_analytic_checks.py`, output in `analytic_output.txt`)

- Equation (1) holds **exactly** in rational arithmetic for 24 random odd quintic pairs (p, v) at d = 5, including every dropped square.
- Floating-point searches for counterexamples to (4), (7) and (8) found none. The closest approach was (4) at d = 6, with (lhs−rhs)/Y = −0.000187. These searches are evidence only.

## 4. Axis 2: independent verifier

`indep_groth_verifier.py` was written from the equations. I had read the submitted code beforehand as part of the audit, so the independence is of implementation, not of exposure. It differs in method where that was practical:
- Q and the witness come from joint moments lifted level by level.
- Univariate positivity uses blossoms and de Casteljau, then a Sturm-chain cross-check.
- The sphere identities use Laplacian harmonic decomposition.
- The meridian integrals are rounded up at every node.

It contains no floats and no `assert`. All 74 true-division sites were exercised and returned Fractions. Imports are `gzip`, `json`, `fractions` and `sys` (for arguments only).

| Mode | SHA-256 of stdout |
|---|---|
| `python3 -I -B` | `7bd1a380ed95e2515964186dbb5f74c56baf5ed528435dfb59d34957ab45ae81` |
| `python3 -I -O -B` | `7bd1a380ed95e2515964186dbb5f74c56baf5ed528435dfb59d34957ab45ae81` |
| `python3 -I -B -W error` | `7bd1a380ed95e2515964186dbb5f74c56baf5ed528435dfb59d34957ab45ae81` |

The three streams are byte-identical. The submission's own three-mode replay also reproduces its published hash `643330031c551222abe20dc6433d28f67778decca8678baf5bb2074e3e5b1109`.

## 5. Axis 3: explicit games and exhaustive signs

Output is in `axis3_output.txt`.

**Entry-by-entry sums.** For (d,N) = (3,1), (4,1), (4,2), (3,2) and (5,1), the naive Q, witness and total weight equal the factorized values exactly. This includes the full 128 × 128 game with the real L and W. The submitted `contraction`, `coordinate_check`, `entry` and `vector` also agree on these games.

**Exhaustive maximum over independent signs**, divided by D:

| d, N, m | max over (a,b) | max over a = b | Sphere bound | Dominated |
|---|---:|---:|---:|---|
| 3, 1, 8 (65,536 pairs listed literally) | 0.100376847 | 0.100376847 | 0.104736842 | Yes |
| 4, 1, 16 | 0.049347136 | 0.049347136 | 0.054499497 | Yes |
| 3, 2, 32 | 0.084898919 | not computed | 0.104736842 | Yes |
| 5, 1, 32 | 0.030728398 | not computed | 0.038466013 | Yes |

- For m = 16 and 32, each a is paired with its optimal b, which covers all pairs. For m = 32 the antipodal symmetry reduces a to 2¹⁶ cases.
- **a ≠ b never beat a = b** in the two games where both maxima were computed.
- The test can detect asymmetry: on the same d = 3 grid with c = 3/2, 2 or 5, the asymmetric maximum is strictly larger.
- **Limitation:** at N = 1 or 2, E_grid is between 5.9 and 1361, so domination by U_* + E_grid is trivial there. The informative comparison is with the sphere bound alone, which also held in all four games.
- There is no order-3 certificate. The d = 3 rows use the section 3 projection bound at X = 0 with c = 20/19.

**Transfer lemma.** For a = b = sign(x_d) the sphere score is exactly L_c, so |witness/D − L_c| ≤ E_grid(N) must hold. It does, exactly, for all five orders at N = 2, 8, 64 and 2048.

**Larger games.** 168 alternating ascents (d = 4, 5, 6; m up to 3456) found nothing above U_* + E_grid. At d = 4 and 5 nothing exceeded U_* either. Every ascent limit with a genuine a ≠ b advantage scored below the hemisphere. At d = 6, N = 2 even the hemisphere exceeds U_*, which is a coarse-grid effect and shows that the E_grid term is needed.

## 6. Axis 4: mutations

**227/227 killed, 0 survivors**, from 68 distinct templates.

| d | 4 | 5 | 6 | 7 | 8 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Killed | 55/55 | 52/52 | 40/40 | 40/40 | 40/40 | 227/227 |
| Of which ignore stored pivots and results | 32 | 17 | 17 | 17 | 17 | 100 |

- Every mutation must be rejected by an expected check, not merely by any error. The unmutated certificate passes through both entry points as a control.
- The 100 "forged" mutations switch off comparison with stored values, so only the mathematics can reject them.
- One mutation in my first draft survived: ε = 0.30 at d = 7. It is an equivalent mutant. Every tested ε from 0.288 to 0.42 gives a valid proof there. I replaced it with ε = 0.05, which is rejected at every order.

## 7. Novelty and scope

- **Contribution.** The bounds are quantitative improvements using the known cubic kernel t − ct³ with c pushed slightly past the hemispherical threshold. The kernel and the reductions are credited to earlier work. The new elements are the parameter bounds and explicit finite matrices.
- **Orders 5–8.** My search found no stronger explicit bound. A [public repository dated 7 December 2026](https://github.com/Prospe-Labs/kg-finite-order-bounds) lists the same benchmark values for these orders.
- **Order 4.** See F2. The bound is also consistent with the public upper bound 1.5192663 in that repository.
- **Limits of the search.** It was brief. I did not open the cited Hexagon, Lemmata or arXiv papers, so benchmark attributions are taken from the submission. Priority should stay provisional.
- **What was proved.** The matrices have order 2·4096^{d−1} and are given by formula. The exact classical optimum is not determined: B exceeds the sign witness by 0.29–0.36%.
- **Trust base.** The result rests on my hand audit of sections 1–6, Python integer arithmetic and two verifiers. Nothing here is formalized in a proof assistant.

## 8. To reach AUDIT_PASS

Change `REPORT.md:168` to say "upper enclosure U_*" and state that the tail proves C ≤ U_*, **or** build the tail comparison from `mu_lo`. I also recommend updating the order-4 comparison (F2) and supplying or removing the missing links (F3).

## Appendix: exact certified ratios Q/(R²B)

**d = 4**

```text
8755011545840368796560886134432954603219746815146401359575520381448218681777935093640042134564598377050111522893431445123583920618021731947757831981255267066406011743110989411378270192534378062973725643571330874929634418160814929209922084257185697326250977370719643121618575993560592351348276467848933974634863685911022669239986764917087496019294223043721446240822910756016451175251637461453272139612268458019513018012855192444826596955693807
/
5812732558061821307435836939593358224616606428872087188593109271196003395344896421272128152250792542645339280879355453693003277988762238648515825348380849303858013028432339979716151418054065613757707500367468411921032492013233634845004947765107265923993434735970449440025708765557959834797548150251525095028627315560784560208889949141866889498574206669280486953986328125000000000000000000000000000000000000000000000000000000000000000000000000
```

**d = 5**

```text
1252879881688513484174811153484804475770778182911774981558429784530712313489381915186777350047701405470836793819810736576400213661675403012104262482655958317138258491487514667351140256040499429694584086428352610589460512660481584908205684357528859900699292472123504614393640902030687837927027530466498200719792491335507695955197939249532632228512047823240332451018043428295019368006122486129113068108177277404999708223316937475310442333763743966111418312095720461549332809336058026430124974253814399594237558144696868716960032920412814495545397849347076648632360433634010078317051312277809
/
807058575634081092142596952657036655231547718242509735814341572653767731037874602920704281076631751407179551503883010246013820460718340175313891017443433638400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

**d = 6**

```text
7308775692957017675821726479608860110408487395242970986413992970884104416562129301173881471644062683994322504857119873560676731501078728684035288744674984317774361934602006901606443826519509502292076317172045478144193037850188665109126298131982398825935309728587626968284558833526120179513480278818277992495815294946887052144396852774461625496796685131702410466862994600385893919834575374710438870909801188777456551990588580929094035573197449117194775618938324690741408566622956747765103232965388187124068555155942161120197898276405922899351023653722651800917388564133642988430702368002885344479466130300592747859956208956691203027867024764088364448684012433165549616619051308068245386953056170994256182416687071274941819339087320901567
/
4607397854250091302638954625177547138848421832551675399718982766997258186837541981769066201511682606177970344678332878772853382467814435444900771589060415593281206414815000556961819035550782342605311765199336420312981812104623775694260623214867360076759412535783236601571132209636876719576550700605249764597974039570526463828475369460286784711086364473703328389798177828218613325115765278629550946695128147735248981201201708924345542642899607124563809903781005916367865061817526807514549996831053000926348552589992416488425483379548309001276724997312841573189128568573596733251288386367264784058494216308593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

**d = 7**

```text
1726218132071230102369937673584914738914944982530365934898292199418547816225546206548180319831621941647109877221120089106954746726666827956932494456846738723443929877903293216037068447478536031093709534248551986452924021315792612642935486860846281650816267215732840632109844949733554867773327196438297316947591475591106141688002321111819229953379594969861420521426927819713672615179450002558570701002405469169212357960014864434698743726433713321790442407051241847538320400207459223552055759218714525523332695676968168769757595361710633170462638871593066935555871334333917513805060246040553956107060589512982801193181983994936675882397492302587540343570230786710085182693048351206735598114162465262172756792829116330147515379542963264987003449146110396534263315450293459958637622814868482699060427734644486057506080989567196682804999204207002330450218349970872916198652852035886551
/
1071411947192872662450972495393566761027252834878955243439645029041922089741354934489502337778074245899907326260170724959302671328437349153443408017089786640578410989073695561755656319874555930321840490740166918964336350058752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```

**d = 8**

```text
8983990578697018317353000148086012912436433089518373731793045586957342729775909702846540234405090951368606410925324947753722927908398027216705208975734095977688955090194867869540354434369469104816811747339829723814622609129966106351026805473784869431278313575518965770630485472131975478035297438636042477511997537662744258944893265286462464533511826052670687015921048010900503706612544480795890693085237357202760450000380040846625455725420204348157211413725475810901261384033702167766371405741846325982901204714284303344871190059352929587554158085950129135281015981561784727800221207872780205656688699809476235339817666932462214467372231541972203712005945119895349802318392088849980413157235367432214518100781248688883497348475898803607900892529909474002115434664490197264259277137334544804992404791271682111443431475117490930758598998661735999296268527702995377123011394211083981074967330646426753240616568627703040847316422132725986783811918161429187861695596976313581291972868257175637717541874344371899929403520888520674631
/
5511203848208451514108369775552795905442894074318037283742011571890817833781064838178575716822474075617024534074689964400654876933322463931492990562872059842716737061848947544983205987868557463959196878998256937899692289670479142029832804094309981791631870298962096784433562885444410295601824979760544426284530940596125019349145081032265607445336658395551588420697457043207084513083288049564524995417109670452983148775705355524063094128930647900745995194651421058721466822244365593213630139007140709081999015061588959976873232548505274243697364675515118606214431915707878412563203636560851080781762186571118737294030687890896758268309081866223769165710662203844714805913144534694991795130928361019848885405060433969156877565388309891863408281827922942491751501208779643664708241229561720628359309576639222165334550150980160477158175374290325641632080078125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
```
