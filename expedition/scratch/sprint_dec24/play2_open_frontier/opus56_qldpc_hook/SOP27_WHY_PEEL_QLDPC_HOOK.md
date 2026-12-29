# SOP-27 Why-Peel & Neighbor Excavation (LPI-95): QldpcHook

Evidence base: `deliverable/README.md`; `QldpcHook/{Averaging,Balance,Subgroup,TwinChar,Hook,Tradeoff,Bicycle,Collision,LiftedProduct,TwinHook}.lean`. Verdict: three exact mechanisms, each narrower than its
headline. Averaging is a sign-load squeeze; depth-4 is Cayley bipartiteness of $\langle u,v\rangle$, not of $G$; depth-5 hook collapse is a $2{+}2$-term pigeonhole. None is yet a theorem about the gross code's
fault-tolerant distance.

## Peel 1 — Averaging & parity $m+n+(mn\bmod 2)$

Bare operator (Law 5 A→B). Fix depth $D$, `part D t` = early/mid/late round (`Balance.lean:18`), sign load $\varepsilon_D(t)\in\{+1,0,-1\}$ (`Balance.lean:21,27`). SquarePaired (`LiftedProduct.lean:254`): the two
data qubits of a square see X-before-Z in the same order. Then `square_nonneg` (`Balance.lean:61`, finite table `square_table:55`): $(x+z')(x'+z)\ge0$ — a pure order-vs-sign lemma, no group. `total_nonneg`
(`Averaging.lean:105`) reindexes the sum over squares into loads at checks/qubits via `fibre_product`/`collect` over $g\in G$ (`Averaging.lean:60,94`), using `far A B s t g = a_s^{-1}\cdot g\cdot b_t^{-1}$-type
translation. Finiteness of $G$ is load-bearing here: the two groupings must be the same finite sum.

Squeeze. At a vertex with $m+n$ gates, `Bound` (`Averaging.lean:170`) gives loadA+loadB $\in[-1,1]$ when $D\le m+n+1$ (`Bound.within:251`), so loadA·loadB $\le0$ (`Balance.lean:232`). Nonnegative total + termwise
$\le0$ forces every product $=0$: `checks_balanced` (`Averaging.lean:276`). At $D=m+n$, `Bound.exact:264` gives loadA+loadB$=0$, hence `saturated_balanced:318`: both loads $=0$ at every check. Now $mn\bmod2=1\iff
m,n$ both odd (`lp_exact_depth:355`). Then $D=m+n$ is even, there is no mid round ($\varepsilon=0$), and loadA is a sum of an odd number $m$ of $\pm1$'s — odd, $\ne0$ (`even_of_load_zero`, `Balance.lean:243`;
`no_paired_schedule_odd`, `Averaging.lean:343`). Contradiction. The lower bound $D\ge m+n$ is `degree_le_depth:327`; sufficiency is `universal_depth` + `colour_schedule` (`LiftedProduct.lean:362`), i.e.
translation-invariant paired schedules from a term-colouring.

Exact break in `Collision.lean`. `SquareFree` (`LiftedProduct.lean:279`): equal `far` values (same check pair) + equal row/col positions force $s=s',t=t'$. `paired_of_commutes:284` uses it to isolate one square in
`lp_xFirst` via `sum_single`, turning "total X-first count even" into "this square is paired". Without SquareFree, Commutes only says the *sum over colliding squares* is even: two squares joining the same $(x,z)$
can cancel with opposite orders, unpaired. Averaging assumes SquarePaired as hypothesis (`total_nonneg:105`), so the squeeze simply does not apply. Witness `collision_depth_six` (`Collision.lean:48`): $A=B=1+x+x^2$
over `Cyc 3` $=\mathbb Z_4$ (README:22; `Cyc 3` is order 4 in this codebase), products collide (e.g. $(0,1,1,0)$), $\neg$SquareFree by `decide`, yet a non-translation-invariant schedule `collTable/collSched:17,29`
(rounds vary with the copy $g\in\mathbb Z_4$) is Proper, depth 6, Commutes. This also falsifies any unconditional reading of `lp_label_suffices` (`Averaging.lean:382`): label-sufficiency needs SquareFree too.

## Peel 2 — $H^1(H,\mathbb Z_2)$ vs $H^1(G,\mathbb Z_2)$

Definitions (`Subgroup.lean:33,37`): `SubgroupChar u v χ` = homomorphism only on `Gen u v` $=\langle u,v\rangle$, $\chi(u)=\chi(v)=1$; `GlobalChar` = everywhere on $G$. `Bipartite u v c` (`Subgroup.lean:42`):
right-mult by $u$ or $v$ flips $c$ — i.e. $\mathrm{Cay}(G,\{u,v\})$ bipartite, a disjoint union of copies of $\mathrm{Cay}(\langle u,v\rangle,\{u,v\})$. Chain: `twin_two_iff` (reused Base, `README.md:122`) $\to$
`two_colouring_iff` (`TwinChar.lean:27`) $\to$ `colouring_iff_character` (`Subgroup.lean:234`) $\to$ `twin_depth_four_iff_character` (`TwinChar.lean:47`), equivalently `twin_depth_four_iff_words:53` /
`character_iff_no_odd_word` (`Subgroup.lean:361`): depth 4 $\iff$ no odd-length word in $u^{\pm1},v^{\pm1}$ equals 1. Bare mechanism: a schedule only ever compares rounds along right-multiplication by
$u=a_0^{-1}a_1$, $v=b_0^{-1}b_1$; it never sees left translations or relations outside $\langle u,v\rangle$. `global_character_iff` (`TwinChar.lean:93`) makes the surplus exact: global $\iff$ some valid colouring is
preserved-or-swapped by *every* left translation — symmetry the circuit never requires.

Why global fails. Any $\chi:G\to\mathbb Z_2$ kills squares: `char_square` (`TwinChar.lean:122`), `no_global_of_square:127` ($x^2=u\Rightarrow\chi(u)=0\ne1$), and kills commutators. (i) $A_4$: every element is a
square (`Alt4.two_squares:184`), so `Alt4.no_character:188` gives $H^1(A_4,\mathbb Z_2)=0$, yet explicit $a,b$ and colour separate (`alt4_separates:215`). (ii) $D_4$ (order 8): $u=r^2$ is a square in $G$ but $v=s$
and $u$ generate a subgroup with a character; `dih4_separates:270`. (iii) $\mathbb Z_2\times\mathbb Z_4$, $\mathbb Z_{12}$: same square obstruction ($u\in 2G$ kills global $\chi$, $u\notin$ odd relations in $\langle
u,v\rangle$) — but flag honestly: in-repo these are Python-oracle separations only (`search/hook_oracle.py:56,179`, "groups where the global criterion fails = Z2xZ4, D4, A4, Z12"), not Lean theorems. Lean proves
$A_4,D_4$ and the lower bound `separation_order` (`TwinChar.lean:317`): separation needs $|G|\ge8$, sharp by $D_4$. $twin\_exact\_depth:71$: least depth is 4 with $H$-character, else 5.

## Peel 3 — Depth-5 hook collapse vs depth-6 preservation

Hook algebra is general (`Hook.lean`): fault at $t$ $\to$ suffix support (`hook_support_eq:60`); up to the check row, $\le\lfloor w/2\rfloor$ qubits (`hook_reduced:223`); hence $d_{\rm eff}\ge\lceil d/\lfloor
w/2\rfloor\rceil$ for *any* schedule (`hook_effective_distance:286`). `hook_safe_preserves_distance:305` is only a sufficient criterion (logical $e$ has $d$ odd-meeting sets $M_i$, each fault hits $\le1$); no code
below is proved safe *via* it — safe cases are explicit schedules + case exhaustion. Correcting the brief's premise: depth-6 preservation is not a corollary of that theorem.

Twin codes ($2{+}2$, $d=2$): logicals include `pairErr p` (both qubits over $p$, `pair_logical`, `TwinHook.lean:135`; `twin_distance:190`). At $D\le5$, `five_rounds:228` (decide-checked finite pigeonhole): paired
qubit orders force the two gates of each copy-pair to lie on one side of round 2 (`OneSide`), then `cut_round:238` gives a round $t$ separating the two term-pairs at every check, so the suffix *equals* `pairErr p`
(`twin_shallow_hook:246`): one fault = logical, $d_{\rm eff}=1<2$. Depth 6: block-ordered `slowSched:306` (copy $s$ as high bit); `slow_hooks:327` says every suffix is detected (`twin_hook_detected:116`, needs
Separated), empty, or the full stabilizer row; `slow_eff:332`, `twin_hook_depth:384`: safe $\iff D\ge6$.

Five code ($\mathbb Z_5$, $A=1+x$, $B=1+x^2$, $w=4$, $d=3$, `Tradeoff.lean:7,24`): `block_order_depth` (`Averaging.lean:452`, needs $m,n\ge2$): a block-separated check forces $D\ge m+n+2=6$. Contrapositive at
$D\le5$ gives `mixed_hook` (`Bicycle.lean:137`): every check has a suffix with exactly one gate per block. That mixed pair + one data fault is a weight-3 logical (`mixed_logical:102`, detector-witnessed
`mixed_check:95`), so 2 faults suffice (`five_shallow:154`); `five_tradeoff:325`: schedulable $\iff D\ge4$, $d_{\rm eff}=3$ $\iff D\ge6$, via `slowFive:189` + 16-representative classification (`slowFive_eff:300`).

Gross code $[[144,12,12]]$ ($3{+}3$, $w=6$, `Bicycle.lean:168ff`): `gross_depth:187` proves only schedulable $\iff D\ge7$ (from `bicycle_exact_depth:57`: commutative $G$ + DistinctProducts $\Rightarrow$ SquareFree).
Depth 7 preserving $d=12$ is **open here**: universal bound gives only $d_{\rm eff}\ge\lceil12/3\rceil=4$; no `hook_safe` instance, no mixed-hooks theorem for $3{+}3$ (the cut lemmas are `Fin 5`/`Fin 2` checks), and
`README.md:132` explicitly disclaims it ("They do not say that this happens for the gross code"). README:114 cites Strikis et al. limiting circuit distance for one gross-code circuit family — suggestive of a drop,
not a proof for all depth-7 schedules. Answer: neither preservation nor collapse at depth 7 is currently a theorem; existence-vs-universality over depth-7 schedules is itself unresolved.

## T1–T4 false-bedrock sieve

**T1 Hidden assumptions.** (a) SquareFree — load-bearing for Peel 1 lower bound and

label-sufficiency; fails exactly in the $\mathbb Z_4$ example. (b) Regularity: every row/column exactly $m$/$n$ terms (`Averaging.lean:22`). (c) `Colours` (`LiftedProduct.lean:349`) is a *hypothesis* of
`lp_exact_depth:355`; "Kőnig exists" is prose (README:130), not a Lean proof — upper bound is conditional on colourings. (d) Separated voltages for all twin results (`TwinChar.lean:47`); non-separated $a,b$ are
outside every iff. (e) Single ancilla/check, one measurement round, perfect final measurement, faults = one data error XOR one ancilla hook of one type at a time; no two-qubit-gate or measurement faults, no repeated
rounds (README:126). $d_{\rm eff}$ is a single-fault-type distance, not a full circuit distance. (f) Finite $G$ for averaging sums; CSS orthogonality (`T.Orth`) for Hook results.

**T2 Over-claims to avoid.** "Depth $m+n+(mn\bmod2)$ for any finite group" silently

needs SquareFree+Regular+Colours. "Depth 6 preserves distance" is proved only for twin ($d{=}2$) and five ($d{=}3$) codes, by explicit schedules, not by `hook_safe_preserves_distance`. "$H^1$ obstruction" slogan
must say $H^1(\langle u,v\rangle)$, and $\mathbb Z_2\times\mathbb Z_4/\mathbb Z_{12}$ separation is oracle-grade, not kernel-grade. `gross_depth` is re-derivation of known depth-7 optimality (next section), not new
physics about distance 12.

**T3 Open gaps.** (i) Exact $d_{\rm eff}$ of depth-7 gross/BB schedules (some/all).

(ii) Hook tradeoff for general $(m,n)$: `mixed_hook`/`block_order_depth` chain is proved for the cut at $2{+}2$; $3{+}3$ analogue (mixed suffix $\Rightarrow$ logical completion within $d$) is unproved and
code-dependent. (iii) Classification of colliding-square codes admitting $D=m+n$: one example + cited prior art only. (iv) $\mathbb Z_2\times\mathbb Z_4/\mathbb Z_{12}$ Lean witnesses missing. (v)
Flag/multi-ancilla, non-CSS, hypergraph-product, repeated-round schedules absent.

**T4 Prior art (honest tags).** Li et al. arXiv:2509.26494 already prove depth-7

optimal for $3{+}3$ BB with distinct products, depth-6 with repeated products, and exclude $D=m+n$ when $m,n,|G|$ all odd; gross-code depth 7 is theirs (README:102). New here (N1/N2): all odd $(m,n)$, noncommutative
$G$, general matrix shapes, iff form, translation-invariance dispensable (`lp_label_suffices`), subgroup-character schedule criterion + $A_4/D_4$ separation, and all-schedules hook tradeoffs for twin/five (Cheng et
al. arXiv:2611.08247 and Strikis et al. arXiv:2603.05481 are computer/family-limited, README:114). N0 (known, formalized): hook suffix $\lfloor w/2\rfloor$ bound, Cayley-bipartite$\iff$character, pairing condition
(Nguyen et al. arXiv:2608.19917), Manes–Claes/Tan–Stambler hook-safety ideas. Reused Base modules from QldpcHolonomy (`twin_two_iff`, `universal_depth`) are not new (README:120). Search was limited; "first" claims
are explicitly disclaimed.

## SOP-22 / LPI-95 neighbor excavation (U-1..U-5)

**U-1 (highest EV) Exact $d_{\rm eff}$ at depth 7 for gross/BB.** Extend the

independent oracle (`search/hook_oracle.py` pattern) to enumerate logicals/hooks for the Bravyi et al. depth-7 schedule, then search paired depth-7 schedules; target theorem: $\exists\sigma$ depth-7 with EffGe 12,
or $\forall\sigma\,\neg$EffGe 12 ($d_{\rm eff}\le11$, maybe $\le6$). Either outcome is publishable and settles Peel 3.

**U-2 General $(m,n)$ mixed-hook ⇒ distance-drop criterion.** Generalize

`mixed_cut_fun` from $D\le5,2{+}2$ to: at $D\le m+n+1$, non-block-ordered checks have suffixes meeting both blocks; combine with a code-level hypothesis "every mixed suffix completes to a logical with $<d-1$ extra
data faults" to get tradeoff iff block-ordering is possible. This is the correct general form of `five_tradeoff`.

**U-3 Collision-graph classification.** Replace SquareFree by the multigraph of

squares sharing a check-pair; Commutes = even cancellation over collision classes. Conjecture target: $D=m+n$ schedulable iff collision classes admit an unpaired even-cancellation assignment extending
`checks_balanced` loads. Subsumes `Collision.lean` and Li et al.'s repeated-product depth 6.

**U-4 Multi-ancilla / flag schedules.** Split each check ancilla by block (or add a

flag): suffixes shrink per sub-ancilla, loads in Peel 1 become per-sub-check loads. Target: depth-vs-$d_{\rm eff}$ frontier strictly dominates single-ancilla, with `hook_reduced` applied at sub-check weight. Flag
variant: hook detection converts $d_{\rm eff}$ drop into flagged erasure — model needs Fault extension first.

**U-5 Cross-domain audit (hypergraph / SiliQuant / SphereMap / math0).**

Hypergraph-product: instantiate `hook_safe_preserves_distance` for Manes–Claes circuits — real transfer, medium EV. SiliQuant/math0: transfer is *methodological* only — the squeeze template (nonnegative signed total
+ termwise $\le0\Rightarrow$ each $=0$) and odd-word parity tests are reusable finite-sum rigidity patterns, and the Init-only `AxiomAudit`/`leanchecker` pipeline is already the shared substrate; no theorem
statement transfers (different objects: quantization grids vs $\mathbb F_2[G]$ Tanner lifts). SphereMap: **no transfer** — its operators are real-valued (Sinkhorn/radial warps on $S^{d-1}$), with no Cayley graph,
sign-load, or hook fault; any claimed bridge would be metaphor, and should be rejected at sieve. EV ranking: U-1 > U-2 > U-3 > U-4 > U-5(hypergraph) >> U-5(SphereMap: nil).
