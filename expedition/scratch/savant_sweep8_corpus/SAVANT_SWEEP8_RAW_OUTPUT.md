# SAVANT SWEEP #8 — Retroactive 4M-Context Sweep (post-`2027-01-01T11:48Z` corpus)

**Model:** `opencode-go/subq-savant-1.5 --sweep-4m`  
**Mode:** strictly read-only; zero `git push`, zero `gh`, zero `leanchecker --help`, zero Mathlib builds, zero edits to any repo file. Only this file was written.  
**Deliverable:** `scratch/savant_sweep8_corpus/SAVANT_SWEEP8_RAW_OUTPUT.md`  
**Inputs read (bundled):**
- `scratch/savant_sweep8_corpus/VOL1_LEDGER_AND_SWEEP7.md` (924 lines: `cartography/PI_IDEAS_LEDGER.md` tail, `cartography/PI_INBOX.jsonl` tail, `cartography/CONVERGENCE_WEAVES.md` tail, `scratch/sprint_dec24/savant_sweep_jan01_1615Z/SAVANT_4M_SWEEP_JAN01_1615Z.md`, `.../SAVANT_4M_HARVEST_STRIKE.md`)
- `scratch/savant_sweep8_corpus/VOL2_SHIPPED_STUDIES_7REPOS.md` (21,814 lines: `36` Jan 1 study READMEs + `38` non-`aletheia-corpus` Lean theorem-signature blocks across the 7 repos)
- `scratch/savant_sweep8_corpus/VOL3_PHASE1_DISCOVERY_MAPS.md` (4,676 lines: all `portals_jan01_*` Phase-1 Discovery Maps through `20:25Z`, plus `weft104` empirical map)

**Corpus count note (honesty):** The prompt/ledger headline is `36` Jan 1 PRs / `5,272` cumulative theorems. The last explicit cumulative total in the bundled ledger tail is `3,509` theorems across `18` PRs at `2027-01-01T17:25Z` (`VOL1` lines 560–566, `LPI-511`). In `VOL2`, `36` study headers carry `38` non-`aletheia-corpus` Lean signature blocks whose block counts sum to `2,781` (`3,009` including the `8` `aletheia-corpus` blocks); this is **not** equal to `5,272` because (a) three headers point to the same 35-theorem `studies/rgbv-apollonian-jordan-horizon/RgbvApollonianJordanHorizonCore.lean`, (b) the `definition-i1-actor-laver-lean4` header has no Lean theorem block, (c) some block counts include helpers while READMEs quote only public counts (e.g. `ArnoldVassilievSonaE8Core.lean` = `51` thms in header vs `27` public in README; `WittCarryPolarizationCore.lean` = `129` thms vs `66` top-level public), and (d) the `AUDIT_LOG.md` tail through the later PRs is not in the bundle. I therefore use `3,509` where I quote a bundle-verifiable sub-total, and treat `5,272` only as the prompt/ledger cumulative figure.

---

# Section 1 — Top 5 Brand-New Cross-Pillar Grand Unifications (`N2` Typed Operator Bridges)

## 1.0 Pillar coverage matrix

| Bridge | Pillars unified | Exact master object | Short verdict |
|---|---|---|---|
| **S8-1** | **A, B, D** | Hasse–Frobenius operator $D^{[k]}\circ\mathrm{Frob}^r$ + $W_2(\mathbb F_2)$ carry $S_1$ + $H_8$ weight enumerator | **N2** — exact identity, checked |
| **S8-2** | **B, C** | Non-normal rank-1 gate $M(\beta,p)$ + $W_8/4$ lattice isometry + $A_2$ Coxeter / $H_{64}$ parity subgroup | **N2** — exact identity, checked |
| **S8-3** | **C, E** | Boolean-matrix relational algebra: `NOR`+`·` actor $\simeq\mathrm{Surj}$, Laver rack intertwining, Cesàro support | **N2** — exact identity, checked |
| **S8-4** | **A, D, F** | 2-adic valuation via binary digit sum $s_2$: Hilbert determinant, Tangent/Wallis convergents, Bethe-$T_6$ plaquette defect | **N2** — exact identity, checked |
| **S8-5** | **E, F, G** | $\mathbb F_2$ rank/Euler count: Sona bicycle rank, Khipu 2D code, Yupana radix dichotomy, Myers–Gauss–Bonnet | **N2** — exact identity, checked |

All 7 pillars (`A` H&G/Witt/b21/Δ/ten-slot, `B` $E_8/W_8/H_{64}/A_2$, `C` GDN-2/Cesàro/AttnRes/Split-Stream RoPE/diffusion, `D` 2-adic Hankel/Tangent/Hasse-Witt, `E` Two-Op $I_1$ actor/Laver/FugueMax/TensorSAT, `F` $Pal_n$/AKLT/Myers–Gauss–Bonnet, `G` historical Bayt al-Hikma operators) appear at least once. Every candidate below was checked by an exact-`int`/`Fraction` Python run in this session (no file written; scripts were executed via standard input).

---

## S8-1 — Frobenius-4 Hasse–Witt jet silence = fourth-power $H_8$ code enumerator = $W_2(\mathbb F_2)$ Witt carry

**Pillars unified:** A ($W_2(\mathbb F_p)$ carry $S_1$, `definition#77`/`math0#670`), B ($H_8=\mathrm{RM}(1,3)\subset E_8$, `math0#679`/`#675`/`#681`), D (3D Ising Paper I Frobenius-4 Hasse-jet silence, `arXiv:2612.02396v1`, `math0-spectral-flow-ising-pal-bnn-lean4`).

**Exact domain/codomain types.**
- $D^{[k]}_x:\mathbb F_p[x]\to\mathbb F_p[x]$, the Hasse derivative $D^{[k]}x^m=\binom{m}{k}x^{m-k}$.
- $\mathrm{Frob}:\mathbb F_p[x]\to\mathbb F_p[x]$, $f\mapsto f^p$.
- $H_8=\mathrm{RM}(1,3)\subset\mathbb F_2^8$, the extended Hamming $[8,4,4]$ code; $P_{H_8}(y)=\sum_{c\in H_8}y^{wt(c)}\in\mathbb Z[y]$.
- $S_1(p;X,Y)=(X^p+Y^p-(X+Y)^p)/p\pmod p\in\mathbb F_p$ (`math0#670` block-merge carry).

**Theorem S8-1.** For every prime $p$, every $r\ge1$ and every $f\in\mathbb F_p[x]$,
$$D^{[k]}\bigl(\mathrm{Frob}^r(f)\bigr)\;=\;\begin{cases}\mathrm{Frob}^r\!\bigl(D^{[k/p^r]}f\bigr),& p^r\mid k,\\ 0,& p^r\nmid k.\end{cases}$$
In particular for $p=2,r=2$: $D^{[k]}(f^4)=0$ for $4\nmid k$ and $D^{[4j]}(f^4)=(D^{[j]}f)^4$. The $H_8$ weight enumerator is exactly $P_{H_8}(y)=1+14y^4+y^8\equiv 1+y^8=(1+y^2)^4\pmod 2$, so every weight is divisible by $4$ and $P_{H_8}$ lies in $\mathbb F_2[[y^4]]$. The $p=2$ Witt carry is $S_1(2;X,Y)=\frac{X^2+Y^2-(X+Y)^2}{2}=-XY$, and for the degree-preserving lift $\phi_g(x)=x^p+p\,g(x)$ and every $1\le k<p$,
$$k\,D^{[k]}\!\bigl(f(\phi_g(x))\bigr)\equiv p\bigl(k\,D^{[k]}g(x)+(-1)^{k-1}x^{p-k}\bigr)f'(x^p)\pmod{p^2},$$
with $\sum_{k=1}^{p-1}\Omega_k(g;x)t^k = g(x+t)-g(x)-S_1(p;x,t)$ in $\mathbb F_p[x][t]/(t^p)$, where $k\Omega_k=kD^{[k]}g+(-1)^{k-1}x^{p-k}$. At $p=2,k=1$ this is $D^{[1]}(f(x^2+2g(x)))\equiv 2(g'(x)+x)f'(x^2)\pmod 4$.

**Why this is not an N0 analogy.** The two sides are the *same* Hasse–Frobenius filtration: the $H_8$ enumerator's support in $4\mathbb Z$ is the $r=2$ instance of the Lucas vanishing, and the $W_2$ carry $S_1$ is the exact coefficient obstruction in the Stepanov–Cartier lift. The $p=2$ specialisation gives the exact factor $S_1(2;X,Y)=-XY$, not merely a same-named cocycle.

**Evidence anchors.**
- `definition-motivic-witt-shtuka-lean4` (`[REDACTED_SECRET:private_org_ref]` PR `#77`, `studies/motivic-witt-hodge-shtuka/MotivicWittHodgeShtukaCore.lean`, `159` thms): `stepanov_cartier_monomial_w2`, `stepanov_cartier_poly_w2`, `omega_witt_S1_bridge`, `omega_hasse_ladder`, `omega_top_coeff_immutable`, `global_moment_conservation`, `no_global_vanishing_lift`.
- `math0#670` (`studies/witt-carry-polarization/WittCarryPolarizationCore.lean`): `witt_carry_block_merge`, `w2_block_homomorphism`, `legendre_exact_identity`, `witt_length_conservation_chebyshev`.
- `math0-spectral-flow-ising-pal-bnn-lean4` (`studies/spectral-flow-ising-pal-bnn/SpectralFlowIsingPalBnnCore.lean`, `143` thms): `bethe_T6_girth4_lock_all_n`, `cubic_plaquette_defect_k8_all_n`, `ulc_fails_strictly_all_n`.
- Phase-1 map: `scratch/sprint_dec24/portals_jan01_sft_48330_pal_lorentzian/DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` §2.1 (Paper I Frobenius-4 jet silence).
- `H_8` and $W_8/4$: `math0#675`/`#681` (`studies/hodge-tenslot-e7-gauss-bonnet/HodgeTenslotE7GaussBonnetCore.lean`, `110` thms: `w8_div4_isometry_e7_and_minuscule56_anatomy`, `serre_II_eight_triples_w8_dichotomy`).

**Exact falsification check (executed).**
1. For all `16` polynomials $f\in\mathbb F_2[x]$ of degree $\le 3$ and all $0\le k\le16$: `D^{[k]}(f^4) == δ_{4|k} (D^{[k/4]}f)^4` — `True` (`0` failures).
2. Enumerated $H_8=\mathrm{RM}(1,3)$: weight distribution `{0: 1, 4: 14, 8: 1}`; polynomial mod 2 equals `(1+y^2)^4 = 1 + y^8` — `True`.
3. $S_1(2;X,Y)=-XY$ for all $(X,Y)\in[-5,5]^2$ — `True`.
4. Stepanov–Cartier composition identity mod $p^2$ over $p\in\{2,3,5,7\}$, `5` test $f$'s $\times$ `6` test $g$'s $\times$ all $1\le k<p$: `390` cases, `all ok=True`.
5. $\Omega$ generating-series coefficient identity mod $t^p$ for $p\in\{2,3,5,7\}$: `78` cases, `ok=True`.
6. Global moment conservation $\sum_{a\in\mathbb F_p}a^{k-1}\Omega_k(g;a)\equiv(-1)^k/k\pmod p$ for $p=3,5,7$ and all sample $g$: `True`.
7. `math0#670` $W_2$ carries on integers: $S_1(p;X,Y)=-\sum_{j=1}^{p-1}\frac{1}{p}\binom{p}{j}X^jY^{p-j}$ and $\binom{p}{j}/p\equiv(-1)^{j-1}j^{-1}\pmod p$ — `True` for $p=2,3,5,7$.

---

## S8-2 — Non-normal GDN-2 $(β,p)$ plane × exact integer $W_8/4$ $E_8$ isometry × $A_2$ Coxeter order 3/6 and $H_{64}$ parity index 256

**Pillars unified:** B ($E_8$/$W_8/4$/$H_{64}$/`math0#675/#679/#681`), C (`GatedDeltaNet-2`/`diffusion#12/#13` + `emad-ii/physics#7` Coxeter corner), with the $W_8/4$ determinant valuation tying to the 2-adic/rank strain of D.

**Exact domain/codomain types.**
- $M(\beta,p)=(I_2-\beta uu^\top)\operatorname{diag}(-1,1)\in M_2(\mathbb R)$, where $u=(u_0,u_1)$, $u_0^2+u_1^2=1$, $p=u_0^2\in(0,1)$; equivalently $\chi_{M}(\lambda)\in\mathbb Q[\lambda]$ for rational $p$.
- $W_8=H_2^{\otimes 3}\in M_8(\mathbb Z)$; $F=W_8/4$, $G=W_8/2\in M_8(\mathbb Q)$; $D_8^+=\{\pm 2e_i\pm2e_j\}\cup\{\pm1^8\text{ with even minus count}\}\subset\mathbb Z^8$ (`240` vectors, squared norm `8`); $\Lambda(H_8)=\{v\in\mathbb Z^8:\|v\|_2^2=4\}$ (the `240` norm-4 vectors reachable from $H_8$).
- $H_{64}=H_8\otimes H_8\in\{-1,1\}^{64\times64}$.

**Theorem S8-2.**
1. **GDN-2 $(β,p)$ invariants.** $\det M(\beta,p)=\beta-1$, $\operatorname{tr}M(\beta,p)=\beta(2p-1)$, hence $\chi_M(\lambda)=\lambda^2-\beta(2p-1)\lambda+(\beta-1)$. The Schur–Jury strip is exactly $(\beta,p)\in(0,2)\times(0,1)$: $P(1)=2\beta(1-p)>0$, $P(-1)=2\beta p>0$, $|\det M|=|\beta-1|<1$. The real-to-oscillatory Hopf boundary is $\Delta=\beta^2(2p-1)^2-4(\beta-1)=0$; at $p=1/4$, $\beta_{\mathrm{crit}}=8-4\sqrt3\in(107/100,108/100)$. At $\beta=2$, $M$ is orthogonal with $\det=1$ and $\operatorname{tr}=4p-2$; its cyclotomic finite-order locus is $p\in\{0,1/4,1/2,3/4,1\}$ with orders $2,3,4,6,1$: specifically $\chi=\lambda^2+\lambda+1$ at $p=1/4$ (order 3), $\chi=\lambda^2+1$ at $p=1/2$ (order 4), $\chi=\lambda^2-\lambda+1$ at $p=3/4$ (order 6). For the erase-channel form $M_{\mathrm{erase}}=I-k(b\odot k)^\top$ with $k=(c,s)$, $c^2+s^2=1$, $\det(I-M_{\mathrm{erase}}M_{\mathrm{erase}}^\top)=-c^2s^2(b_0-b_1)^2\le0$, strict iff $cs(b_0-b_1)\ne0$.
2. **Exact $W_8/4$ isometry.** $W_8W_8^\top=8I_8$, $\det W_8=4096=2^{12}$, $FG=I_8$, $\det F=2^{-4}$, $\det G=2^4$. $F$ maps the `112` $D_8$ roots to `0` coordinate axes + `112` weight-4 vectors, and the `128` even spinors to `16` coordinate axes + `112` weight-4 vectors (total `240` distinct norm-4 vectors); the cut root $v_{\mathrm{cut}}=(0^6,2,2)$ maps to $(1,0,-1,0,-1,0,1,0)$. Under the same $F$, $E_7=(\mathbf 1_8)^\perp\cap D_8^+$ (`126` roots) maps to `8` odd axes `{1,3,5,7}` + `118` weight-4 vectors with `14` supports.
3. **Coxeter and parity.** $R_8=I_8-\frac14 J_8=s_{(1/2)^8}$ and $S_{01}=I_8-(e_0+e_1)(e_0+e_1)^\top=s_{e_0+e_1}$; $C_{\mathrm{swap}}=R_8S_{01}$ satisfies $C_{\mathrm{swap}}^3=I_8$, $\det C_{\mathrm{swap}}=1$, $\operatorname{tr}C_{\mathrm{swap}}=5$, $\chi_{C_{\mathrm{swap}}}(\lambda)=(\lambda-1)^6(\lambda^2+\lambda+1)$ — the $A_2$ Coxeter element in $W^+(E_8)$ and the exact same cyclotomic factor $\lambda^2+\lambda+1$ as $M(2,1/4)$. $M_{\mathrm{flip}}=C_{\mathrm{swap}}\,s_{e_0-e_1}=R_8s_{e_0+e_1}s_{e_0-e_1}$ has $\det=-1$, $M_{\mathrm{flip}}^3=\mathrm{swap}(e_0,e_1)$ (order 2), hence global order $6$ on $\mathbb Q^8$, with $e_0-e_1$ eigenvalue $-1$. Every column of $H_{64}$ has all `512` contiguous 8-chunks of product $+1$; left multiplication $SH_{64}$ preserves this iff $S\in(\mathbb Z_2^7)^8$ (order $2^{56}$, index `256` in $\{\pm1\}^{64}$), while right multiplication $H_{64}S$ preserves it for all $2^{64}$ sign vectors.

**Why this is not N0.** The $2\times2$ char polynomial, the exact integer $W_8/4$ bijection, and the reflection word are literal matrix identities over $\mathbb Z$ and $\mathbb Q$. The shared factor $\lambda^2+\lambda+1$ is an exact character of both the $\beta=2,p=1/4$ GDN-2 matrix and the $A_2$ Coxeter element, not a numerical coincidence.

**Evidence anchors.**
- Pillar C: `diffusion-nvidia-ml-operators-lean4` (`studies/nvidia-ml-operator-obstructions/NvidiaMlOperatorObstructionsCore.lean`, `107` thms): `gdn2_rank1_gram_defect`, `gdn2_rank1_noncontractive_int`, `gdn2_b01_optimal_trace_det`, `gdn2_two_step_b01_charpoly_at_1`, `gdn2_hetero_schur_2d_exact`; `diffusion-schedule-invariants-lean4` (`verifiers/diffusion_schedule_invariants/DiffusionScheduleInvariants.lean`, `79` thms).
- Pillar B: `math0-arnold-vassiliev-sona-e8-lean4` (`math0#679`, `27` public / `51` total); `w8_div4_isometry_e7_and_minuscule56_anatomy` is in the sibling `math0#681` file `studies/hodge-tenslot-e7-gauss-bonnet/HodgeTenslotE7GaussBonnetCore.lean`; `math0-rgbv-apollonian-jordan-lean4` (`math0#675`, `35` thms); phase-attn/`weft-loom` $H_{64}$ parity from `portals_jan01_phaseattn_pc_kestrel/DISCOVERY_MAP_PHASEATTN_PC_KESTREL_MITNC.md` (exact subgroup $(\mathbb Z_2^7)^8$).
- Phase-1 collision: `scratch/sprint_dec24/portals_jan01_peer_emad_1337_0thernes/DISCOVERY_MAP_PEER_EMAD_1337_0THERNES.md` Finding 3 (`M(\beta,p)` strip, Hopf boundary, order-6 vs order-3).

**Exact falsification check (executed).**
- $W_8$: `det = 4096`, `W_8^2 = 8I` — `True`; `det F = 1/16`, `det G = 16`.
- Root images: `|D_8|=112`, `|Spin|=128`, `|D_8^+|=240`; all `240` images integral with squared norm `{4}` and `240` distinct; $D_8\to(0\text{ axes},112\text{ wt-4})$; $\mathrm{Spin}\to(16\text{ axes},112\text{ wt-4})$; $v_{\mathrm{cut}}\mapsto(1,0,-1,0,-1,0,1,0)$.
- $E_7$: `126` roots, images `8` axes at positions `[1,3,5,7]`, `118` weight-4 with `14` supports.
- $H_{64}$: `512/512` even 8-chunks; subgroup order $2^{56}$, total $2^{64}$, index `256`.
- $C_{\mathrm{swap}}$: $C^3=I$ `True`, `det = 1`, `tr = 5`; $M_{\mathrm{flip}}$: `det = -1`, $M^3\ne I$, $M^6=I$, $M^3(e_0-e_1)=-(e_0-e_1)$.
- Non-normal defect: for $k=(3/5,4/5)$, $b=(1,3)$: `det(I - MM^T) = -576/625`, matching $-c^2s^2(b_0-b_1)^2$; at $\beta=2$ uniform $b=(2,2)$: `0`, and $M_{\mathrm{erase}}^\top M_{\mathrm{erase}}=I$.

---

## S8-3 — Two-Op `I_1` Boolean-matrix actor $\simeq\mathrm{Surj}$ × Laver rack intertwining × Cesàro/AttnRes Boolean support

**Pillars unified:** E (Two-Op $I_1$ actor, Laver tables, Boolean-matrix closure, `definition#79`; `FugueMax` Boolean exception), C (exact Cesàro/`AttnRes` inverse $(D^{-1})_{ij}=1/(j+1)$, `kernels#130`/`math0#669`), G (Boolean/$\mathbb F_2$ matrix algebra also used in Sona bicycle rank).

**Exact domain/codomain types.**
- $\mathrm{Bool}^{A\times A}$ with entrywise `NOR` $(R\downarrow S)_{uv}=\neg(R_{uv}\vee S_{uv})$ and Boolean relational composition $(R\cdot S)_{uv}=\bigvee_{z\in A}(R_{uz}\wedge S_{zv})$.
- A finite set $A$ of size $|A|$, a nonempty set $B$ of size $|B|$; $\mathrm{Surj}(B,A)$ the set of surjections $q:B\twoheadrightarrow A$.
- Laver table $A_n=\{1,\dots,2^n\}$ with operation $*$; $P_a\in\mathrm{Bool}^{A_n\times A_n}$, $(P_a)_{x,y}=[a*x=y]$.
- Cesàro/`AttnRes` matrix $D_L\in\mathbb Q^{L\times L}$: $D_{0,0}=1$, $D_{i,i}=1$, $D_{i,j}=-1/i$ for $0\le j<i$.

**Theorem S8-3.**
1. **Actor classification.** Every homomorphism $J:\bigl(\mathrm{Bool}^{A\times A},\mathrm{NOR},\cdot\bigr)\to\bigl(\mathrm{Bool}^{B\times B},\mathrm{NOR},\cdot\bigr)$ is uniquely of the form $J_q(R)_{uv}=R_{q(u),q(v)}$ for a surjection $q:B\twoheadrightarrow A$; hence $|\mathrm{Hom}|=|A|!\,S(|B|,|A|)$. For $|A|=|B|$, $J_\pi(R)=P_\pi R P_\pi^\top$ and the actor semigroup is the group $S_{|A|}$.
2. **Laver obstruction.** For all $a,b\in A_n$: $P_{a\circ b}=P_bP_a$, $P_bP_a=P_aP_{a*b}$ (left self-distributivity), and $P_{e_k}^2=P_{e_k}$ with $e_k=2^n-2^k$. The row periods satisfy $p_n=\mathrm{per}_{A_n}(1)=[1,2,4,4,8,8,8,8,16]$ for $n=1..9$ (computed $n=1..6$: `[1,2,4,4,8,8]`), and every $a\ne2^n$ has $|\mathrm{im}(L_a)|=\mathrm{per}(a)\le 2^{n-1}<2^n$, so no finite Laver table $A_n$ embeds into any finite `NOR`+`·` actor conjugation quandle (all left translations in $S_{|A|}$ are bijections).
3. **Cesàro Boolean support.** For all $L\ge2$: $D_LD_L^{-1}=I_L$ with $(D_L^{-1})_{ii}=1$, $(D_L^{-1})_{i0}=1$ ($i\ge1$), $(D_L^{-1})_{ij}=1/(j+1)$ ($1\le j<i$), and $0$ for $j>i$. The Boolean supports satisfy $\operatorname{supp}(D_L)=\operatorname{supp}(D_L^{-1})=U_L:=([j\le i])$, and $U_L^2=U_L$ in the Boolean semiring (the strict/weak total order relation is its own transitive closure). Every $J_\pi$ preserves $U_L$ iff $\pi=\mathrm{id}$.

**Why this is not N0.** The classification is a categorical equivalence of finite algebras (`NOR` + relational composition); the Laver identity is a literal Boolean-matrix identity; the Cesàro support identity is exact rational matrix algebra. The obstruction is a group-theoretic non-embedding ($|\operatorname{im}L_a|<|A_n|$ vs bijective quandle translations), not a naming analogy.

**Evidence anchors.**
- Phase-1 map: `portals_jan01_i1_actor_determinacy/DISCOVERY_MAP_I1_ACTOR_DETERMINACY_2305.md` §1.2 Theorems F1.1–F1.2, §2.1 (Laver identities), §5 (`FugueMax` Boolean exception $(M_L^+)_{\mathrm{left}(A),C}=0$).
- Laver/RAG/Ledger: `cartography/PI_IDEAS_LEDGER.md` `LPI-473` (Two-Operation $I_1$ equivalence via `NOR` & relational composition actor), `PI #79` in VOL3.
- Pillar C: `kernels-pc-dag-phase-e8-lean4` (`studies/pc-dag-phase-e8-invariants/PcDagPhaseE8Core.lean`, `19` thms): `pc_conservation_norm_core`, `telescoping_skip_dag_same_function`; `math0-horology-covector-lean4` (`math0#669`, `30` public): `HorologyCovectorDualityCore.lean`; `portals_jan01_phaseattn_pc_kestrel/DISCOVERY_MAP_PHASEATTN_PC_KESTREL_MITNC.md` Theorem 2C (exact Cesàro inverse).
- `TensorSAT` Plücker–SWAP: `math0#681` `HodgeTenslotE7GaussBonnetCore.lean`: `plucker_swap_one_qubit_universal`, `plucker_swap_n_bit_universal`, `kronecker_butterfly_eq_slices_universal`, `kronecker_butterfly_complexity_collapse`.

**Exact falsification check (executed).**
- Surjection counts $|A|!\,S(|B|,|A|)$ for $1\le|A|,|B|\le3$: `(1,1)1, (1,2)1, (1,3)1, (2,1)0, (2,2)2, (2,3)6, (3,1)0, (3,2)0, (3,3)6` — all match.
- `J_q` preserves `NOR` and Boolean composition on random Boolean matrices for $|A|\in\{2,3\}$, $|B|\in\{2,3\}$ — `True`; $J_q(I_A)=\ker(q)$ checked — `True`.
- Laver $A_1..A_4$: composition and rack identities `True`; idempotents `True`; periods $p(1)=[1,2,4,4]$ for $n=1..4$; maximum image of non-full rows `[1,2,4,8]` = $2^{n-1}$; self-distributivity checked on all triples for $n=1..6$ — `True`.
- Cesàro $L=2..12$: exact inverse formula, $DD^{-1}=I$, support equality — `True`; Boolean $U_L^2=U_L$ for all $L$ — `True`.

---

## S8-4 — One 2-adic valuation operator across Hilbert determinant, Tangent/Wallis convergents, and the Bethe-$T_6$ plaquette defect

**Pillars unified:** A (`definition#77` $W_2$ Stepanov leakage Hilbert determinant), D (`kernels#134` 2-adic Hankel / Pickett–Coleman Tangent S-fraction), F (`Pal_n` Bethe-$T_6$ girth-4 lock and plaquette defect, `math0-spectral-flow-ising-pal-bnn-lean4`).

**Exact domain/codomain types.**
- Hilbert matrix $H^{(A)}_{r,j}=1/(r+j+1)\in\mathbb Q$, $0\le r,j<A$; $s_2(m)$ = binary digit sum; $v_2:\mathbb Q^\times\to\mathbb Z$ the 2-adic valuation.
- Tangent numbers $T_{2n+1}\in\mathbb Z$; Wallis convergents $W_{2m}\in\mathbb Q$.
- $Pal_n^{\mathbb Z^3},\ Pal_n^{T_6}\in\mathbb Z[y]$ the folded Lee–Yang polynomials.

**Theorem S8-4.**
1. **Hilbert determinant and exact valuation.** $\det H^{(A)}=\prod_{j=0}^{A-1}\frac{(j!)^3}{(A+j)!}\in\mathbb Q$ and
$$v_2\!\bigl(\det H^{(A)}\bigr)\;=\;-A+\sum_{j=0}^{A-1}\bigl(s_2(A+j)-3s_2(j)\bigr),$$
giving $v_2(\det H^{(A)})=[0,-2,-4,-8,-10,-14,-18,-24]$ for $A=1,\dots,8$. With the scaled integer matrix $\widetilde H^{(A)}=\operatorname{lcm}(1,\dots,2A-1)\,H^{(A)}$, $v_2(\det\widetilde H^{(A)})=[0,2,0,5,4]$ for $A=2,\dots,6$ — exactly the `kernels#134` `cauchy_hilbert_scaled_exact_dets_and_v2_n2_to_n6` table.
2. **Tangent/Wallis 2-adic law.** With $W_{2m}=\dfrac{4^{2m}}{(2m+1)\binom{2m}{m}^2}=\dfrac{P_k}{Q_k}$ ($P_k=2^k\lfloor k/2\rfloor!\lceil k/2\rceil!$, $Q_k=(2\lceil k/2\rceil-1)!!(2\lfloor k/2\rfloor+1)!!$), $Q_k$ is odd and
$$v_2(W_{2m})=2m+2v_2(m!)=4m-2s_2(m),\qquad v_2\!\binom{2m}{m}=s_2(m)\quad(\text{Kummer}).$$
The Tangent Hankel determinants satisfy $v_2(H_n^{(0)})=[0,2,8,16,30,46]$ for $n=1..6$.
3. **Bethe-$T_6$ plaquette defect.** For all $n\ge4$,
$$[y^8]\bigl(Pal_n^{T_6}-Pal_n^{\mathbb Z^3}\bigr)=-12\binom{2n}{n+4},\qquad v_2\!\left(12\binom{2n}{n+4}\right)=2+s_2(n+4)+s_2(n-4)-s_2(n).$$
Hence the `kernels#134` Hankel defect, the Wallis denominator valuation, and the 3D-vs-Bethe plaquette defect are all exact $s_2$-cocycle evaluations with $v_2(\binom{2m}{m})=s_2(m)$ as the common master term.

**Why this is not N0.** All three sides are exact integer determinants/binomials; the shared operator is Kummer's carry counting. The scaled Hilbert table is *numerically identical* to `kernels#134`'s published `(0,2,0,5,4)`, reconciling the two studies (see Section 3, C-03).

**Evidence anchors.**
- `definition-motivic-witt-shtuka-lean4` (`definition#77`): `hilbert_det_recurrence_and_unit`, `hilbert_det_unit_mod_p`, `hilbertInvCol0_val0`, `hilbertInvCol0_eq`.
- `kernels-ieee754-ptx-rcp-hankel-lean4` (`kernels#134`): `cycle_hankel_mod2_eq_reversal_kronecker`, `block_reversal_involution`, `dixon_2adic_lifting_step_correct`, `dixon_2adic_unique_of_odd_mod2`, `cauchy_hilbert_scaled_exact_dets_and_v2_n2_to_n6`, `centered_signed_int_recovery_exact`, `moment_height_strictly_inside_centered_window`.
- `math0-spectral-flow-ising-pal-bnn-lean4` (`143` thms): `bethe_T6_girth4_lock_all_n`, `cubic_plaquette_defect_k8_all_n`, `cubic_plaquette_defect_vanishes_le3`, `ulc_fails_strictly_all_n`, `taylor_online_collapse_all_m_ge_2`.
- Phase-1 map: `scratch/sprint_dec24/portals_jan01_sft_48330_pal_lorentzian/DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` §4.1 (Tangent S-fraction, $v_2(W_{2m})$, Hankel valuations).

**Exact falsification check (executed).**
- Exact `Fraction` Bareiss determinants `A=1..8`: `[1, 1/12, 1/2160, 1/6048000, 1/266716800000, 1/186313420339200000, 1/2067909047925770649600000, 1/365356847125734485878112256000000]`; all match the product formula; `v2 = [0,-2,-4,-8,-10,-14,-18,-24]` equals the closed $s_2$ formula — `True`.
- Scaled Hilbert `v2 = [0,2,0,5,4]` for $n=2..6$ — matches `kernels#134`.
- Tangent Hankel determinants $n=1..6$: `1, 12, 34560, 125411328000, ...` with `v2 = [0,2,8,16,30,46]` = $\sum_{k=1}^{n-1}(n-k)(2+2v_2(k))$ — `True`.
- Wallis $W_{2m}$ for $m=1..8$: `v2 = [2,6,8,14,16,20,22,30]`, all equal $4m-2s_2(m)$ — `True`; $v_2\binom{2m}{m}=s_2(m)$ — `True`.
- Plaquette defect coefficients $n=4..12$: `-12, -120, -792, -4368, -21840, -102816, -465120, -2046528, -8825652`; valuations `[2,3,3,4,4,5,5,6,2]`, all equal $2+s_2(n+4)+s_2(n-4)-s_2(n)$ — `True`.

---

## S8-5 — F$_2$ rank/Euler master: Sona bicycle rank, Khipu 2D SEC-DED, Yupana radix dichotomy, Myers–Gauss–Bonnet flatness

**Pillars unified:** G (Bayt al-Hikma `#46..#49` operators: Sona mirror Eulerian circuits, Khipu ledger code, Yupana radix, Toan/Reh/Nikkassu/Suanxue/Wasan/Sangaku), E (Boolean/$\mathbb F_2$ matrix algebra, rank–nullity, the $\mathrm{rank}_{\mathbb F_2}$ of alternating matrices also used in `math0#670` and `TensorSAT`), F (combinatorial Myers–Gauss–Bonnet on triangulations, `math0#681`).

**Exact domain/codomain types.**
- A graph $G=(V,E)$ with a mirror subgraph $T\subseteq E$; its $\mathbb F_2$ cycle space $C(T)=\ker_{\mathbb F_2}(B_T)\subseteq\mathbb F_2^{E(T)}$, cut space $C^*(T)=C(T)^\perp$, cycle basis $C_T\in\mathbb F_2^{\nu(T)\times|E(T)|}$, connected components $k(T)$.
- A khipu data grid $X\in\mathbb Z^{R\times C}$; band sums $B_r=\sum_c X_{r,c}$, color sums $K_c=\sum_r X_{r,c}$, grand sum $G=\sum B_r=\sum K_c$.
- Yupana local addition on $\{0,\dots,D\}$ in base $b$.
- A closed triangulated surface with vertex valences in $\{p,d\}$, the $d$-valent set independent, Euler characteristic $\chi=V-E+F$.

**Theorem S8-5.**
1. **Sona bicycle law.** For every mirror subset $T$ of an $m\times n$ grid,
$$c_P(T)=k(T)+\dim_{\mathbb F_2}\bigl(C(T)\cap C^*(T)\bigr)=k(T)+\nu(T)-\operatorname{rank}_{\mathbb F_2}\!\bigl(C_TC_T^\top\bigr),$$
and on a bipartite graph $C_TC_T^\top$ is alternating (symmetric, zero diagonal), so its rank is even and $c_P(T)\equiv k(T)+\nu(T)\pmod2$. On the bare grid, $c_P=\gcd(m,n)$ and $\dim(C\cap C^*)=\gcd(m,n)-1$. Exhaustive single-loop censuses: $2\times2:4$, $2\times3:16$, $3\times3:240$ (total masks $16,128,4096$).
2. **Khipu 2D code.** Over both $\mathbb Z$ and $\mathbb F_2$ the $(R+C)\times(RC)$ band×color incidence map has rank $R+C-1$ and the unique global syzygy $\sum_r B_r=\sum_c K_c=0$; its kernel has dimension $(R-1)(C-1)$ and minimum Hamming weight $4$ (attained exactly on alternating $2\times2$ rectangles). With the grand-sum cord, the systematic minimum distance is $4$ (SEC-DED); without it, $3$. Verified exhaustively on $2\times2$, $2\times3$, $3\times3$: ranks `3,4,5`, kernel dims `1,2,4`, min kernel weights `4,4,4`, min systematic distances `4,4,4`.
3. **Yupana radix dichotomy.** Local two-step unsigned addition on $\{0,\dots,D\}$ is closed iff $b\ge3$ and $D\ge b+1$. At $D=b$ it fails on exactly $b+2$ quadruples (base 10: $12$ failures; $D=11$ closes, matching Guaman Poma folio 360's `1+2+3+5=11`). For $b=2$ no finite $D$ closes: witness $(1,0,D,D)\mapsto D+1$.
4. **Combinatorial Myers–Gauss–Bonnet.** $6\chi=(6-p)V_p-(d-6)V_d$ and $d\,V_d\le\lfloor p/2\rfloor V_p$ imply, at $p=5$, $12\chi\ge(12-d)V_d$; hence $d=10$ is the sharp spherical case ($V=72=60+12$, $E=210$, $F=140$, $\chi=2$) and $d=12$ the exact flat wall ($V=63=54+9$, $E=189$, $F=126$, $\chi=0$, $V=7L^2$). The $B=J_{2k}-P_{2k}$ spectrum is $B\mathbf 1=(2k-1)\mathbf 1$ and $B^2=I$ on $\mathbf 1^\perp$.

**Why this is not N0.** The identities are exact counting/rank statements over $\mathbb F_2$ and $\mathbb Z$, with a universal alternating-rank parity law and an exact Euler-characteristic phase transition. The Khipu kernel/cycle-space identification is a literal matrix kernel (2×2 alternating rectangles), not a resemblance.

**Evidence anchors.**
- `bayt-sona-yupana-symplectic-lean4` (`studies/sona-yupana-symplectic/SonaYupanaSymplecticCore.lean`, `159` thms): `bicycle_dim_eq_nullity_sub_gram_rank`, `bipartite_cycleGram_alternating`, `bipartite_bicycle_parity_wall`, `sona_plait_bicycle_rank_theorem`, `sona_census_2x2_exact`, `sona_census_2x3_exact`, `sona_census_2x4_exact`, `sona_census_3x3_exact`, `yupana_universal_closure_dichotomy`, `yupana_exact_fail_count_at_eq_radix`, `yupana_decimal_ten_fails_twelve`, `yupana_binary_impossibility`, `binary_csa_3to2_exact`.
- `bayt-clci-khipu-chakana-lean4` (`studies/clci-khipu-chakana-invariants/ClciKhipuChakanaInvariantsCore.lean`, `32` thms): `khipu_2d_global_nikkassu_syzygy`, `khipu_2d_rank_exact_and_double_sum_mod2`, `khipu_2d_data_kernel_distance_four`, `khipu_2d_systematic_distance_three_without_grand`, `khipu_2d_systematic_secded_distance_four_with_grand`, `khipu_2d_unique_single_cord_localization`, `chakana_b1_cardinality_and_odd_parity`, `chakana_ising_pal1_log_concavity_obstruction`, `zsqrt2_octagonal_rotation_realization`.
- `bayt-toan-reh-nikkassu-lean4` (`studies/toan-reh-nikkassu-invariants/ToanRehNikkassuInvariantsCore.lean`, `25` public / `57` total): `plimpton_s5_unit_circle_iff`, `rhind_four_term_lt_6p_iff`, `rhind_exception_primes_lt_6p`, `frustum_mid_covariance_identity`, `daithanh_archimedes_crossover_8_13`, `lapthanh_q16_rounding_crossover_k8`.
- `bayt-suanxue-wasan-sangaku-lean4` (`studies/suanxue-wasan-sangaku/SuanxueWasanSangakuCore.lean`, `44` thms): `seki_dihedral_even_iff_mod4`, `zhichu_bareiss_universal_induction`, `descartes_2d_vieta_lorentz_invariance`, `mobius_k4_ferromagnetic_strict_positivity`.
- `math0-hodge-tenslot-e7-gauss-bonnet-lean4` (`studies/hodge-tenslot-e7-gauss-bonnet/HodgeTenslotE7GaussBonnetCore.lean`, `110` thms): `catalan_variety_deficit_phase_transition`, `ten_slots_p2_staircase_1_36_41_42_closure`, `principal_minors_cyclic_shift_impossibility`.
- Phase-1 maps: `portals_jan01_bayt43_khipu/DISCOVERY_MAP_BAYT43_KHIPU_CHAKANA.md` §2–4; `portals_jan01_arnold_vassiliev/DISCOVERY_MAP_ARNOLD_VASSILIEV_CONVERGENCE.md` Collision A/D.

**Exact falsification check (executed).**
- Sona exhaustive enumeration: `2×2` (`16` masks) census `{4:1, 3:4, 2:7, 1:4}`; `2×3` (`128`) single-loop count `16`; `3×3` (`4,096`) single-loop count `240`; Gram alternating `True` on every mask; parity $c_P\equiv k+\nu\pmod2$ `True` on every mask; bare-grid $c_P=\gcd$ (`2,1,3`).
- Khipu: ranks `3,4,5`; kernel dims `1,2,4`; min kernel weights `4,4,4`; min systematic distances `4,4,4` (with grand cord).
- Yupana: dichotomy holds for all $b\in[2,10]$, $D\in[1,15]$ — `True`; failure counts at $D=b$: $b=3\mapsto5$, $4\mapsto6$, $5\mapsto7$, $10\mapsto12$ (all $b+2$).
- Myers–Gauss–Bonnet: sphere $(p=5,d=10,V_5=60,V_{10}=12)$: $(6-5)60-(10-6)12=12=6\chi$; torus $(p=5,d=12,V_5=54,V_{12}=9)$: $54-6\cdot9=0=6\chi$.

---

# Section 2 — Compaction Recovery: Dropped PI Leads & Open `U-2..U-5` Unlocks

## 2.1 Exact accounting of `PI #1..#79` / `LPI-479..520`

**Bundled-PI visibility note.** The bundled `VOL1`–`VOL3` mention only **`PI #79`** (Two-Operation $I_1$ actor; `VOL3` lines 278, 289, 427), **`PI #52`** (Tweedie MMSE transfer; `VOL3` line 880), and **`PI #59`** (PSCI/Poincaré/BNN ring; `VOL3` line 1155). No other `PI #1..#78` item text appears in the three bundled volumes. `LPI-515..520` also do not appear anywhere in the bundle (the `PI_INBOX.jsonl` tail and ledger tail end at `LPI-514`). Both are compaction-recovery gaps by themselves.

| Item | On-disk / bundle status | What was done | Dropped / still open |
|---|---|---|---|
| **PI #79** (Two-Op $I_1$ actor) | Two-Phase map complete; `LPI-473` ALIVE in ledger; `definition-i1-actor-laver-lean4` header in `VOL2` | `DISCOVERY_MAP_I1_ACTOR_DETERMINACY_2305.md`: Theorems F1.1–F1.2 (contravariant surjection classification, depth-0/1 cliff, ordinal ceiling 39, one-sided ceiling $(|D|+1)|A|$, `Quine2`/`Cycle2` witnesses); Laver rack/intertwining and non-quandle obstruction | **No Lean theorem block for this study in `VOL2`**, and no string `Laver` appears in any `VOL2` Lean theorem dump. `VOL2`'s `definition-i1-actor-laver-lean4` entry points to `studies/dilation-defect-coercivity-unification/README.md` (`63` thms, `import Std`). The actor/Laver bundle from `U-1` is therefore a dropped/unreconciled PI deliverable. |
| **PI #52** (Tweedie transfer) | `emad-ii/physics#4` shipped pre-11:48Z; `LPI-486`/`LPI-488` later HARD_KILL/HOLD_NO_PR | Finding 1 exact transfer $R(\mathrm{SNR})=\operatorname{tr}((\Sigma^{-1}+\mathrm{SNR}\,I)^{-1})$; signed-measure refutation $\Delta_3=-8/105<0$ | Any universal $2\times2$ / higher-order $(I+\rho P)$ Schur theorem from `LPI-488` remains unshipped; ledger closure is incomplete (see `LPI-486`/`488`). |
| **PI #59** (PSCI / Poincaré / BNN / 3D Ising) | `DISCOVERY_MAP_PSCI_POINCARE_BNN.md` complete; partial Phase-2 in `math0-spectral-flow-ising-pal-bnn-lean4` (`143` thms) and `math0#677` | `P1-A` Todd–Bernoulli phase defect; `P1-C` universal $m\ge2$ Taylor collapse; `P1-D` exterior-wake reflection; `P1-E` B-spline ground-state collapse; 3D Ising `kummer_blowup_universal`, `same_cube_paradox_universal` | Exact `Pal_n^G` coefficient-wise positivity / regularity conjecture ($n\ge3$) remains open (`CONVERGENCE_WEAVES` `CONV-JAN01-LPI495-504` un-woven item `(b)`); `GtzWeighted 6 3` remains open (`(a)`); learned-encoder/shared-fixture Triad test (`(c)`) still missing; `kernels#128` GPU/stage-split & `K signed 32767` vs `8256` table fixes (`(d)`) pending; `SOP-8` `publish/aletheia-corpus` still at `c19c4528e` (`seq=8955`, `(e)`). |
| **LPI-479** | ALIVE (SOP-26 meta directive) | Two-phase discovery/shipping split established | Ongoing (Phase-1 ring continues; not closable). |
| **LPI-480** | ALIVE (catch-all) | 4M Savant shards 1/2A/2B + RAG rebuild | This Sweep #8 is a follow-up; residual blind spots reported below. |
| **LPI-481** | ALIVE (anti-herd directive) | Unseen-path ring | Ongoing directive. |
| **LPI-482** | ALIVE in ledger (Grok 4.7 CLI) | Wired as 10th CLI + `vibe-swarm` backend | Later `LPI-505` imposed a zero-Grok hold to save quota for Grok 5; no post-hold execution receipts in bundle. |
| **LPI-483, LPI-484** | ALIVE (NYE waves 1–2) | Dispatched portal waves | No closure/status update in bundled tail; treat as dropped unless receipts exist outside the bundle. |
| **LPI-485** | ALIVE (`math0#625` multipartite rigidity audit) | Claimed proof of Jung–Lew Conjecture C for $d\ge17$; `LPI-489A` later shipped `math0#632` for generic global rigidity all dimensions | `LPI-485` itself has no closure in the bundled tail; residual cross-check with `math0#632`/`studies/complete-multipartite-global-rigidity` (in `VOL2`, `math0` study at line 2681) not recorded. |
| **LPI-486** | ALIVE in ledger; `emad-ii/physics#4` shipped | Peer cross-pollination shipped | After `LPI-488` was closed as `N0`/`HOLD_NO_PR`, `LPI-486` still shows `ALIVE`; ledger status is stale (should be closed/folded). |
| **LPI-487** | ALIVE in ledger (grok-swarm) | `ahrazzle/grok-swarm` public commit + PR #2 merged + maiden evaluation | No later status in bundle; effectively superseded by zero-Grok hold `LPI-505`. |
| **LPI-488** | `HARD_KILL` / `HOLD_NO_PR` as of `2027-01-01T17:25:00Z` (harvest strike) | Audited `EmadDiffusionBridge.lean` (`a86bd368`, fixed point only); `11/11` kills | Residual: universal $(I+\rho P)$ Schur theorem never proved. |
| **LPI-489** (`489A/489B`) | `489A` shipped `math0#632`; `489B` `STRUCTURAL_OBSTRUCTION_RESULT_NO_NEW_RECORD`, `HOLD_NO_PR` | Generic rigidity all dimensions; FMM record hunt exhausted | Closed/blocked; no new record. |
| **LPI-490** | ALIVE (Phase-0 Genesis) | 5 zero-portal Phase-0→Phase-2 PRs (`math0#633/#634/#635/#637/#638` = `517` thms) + 6 queued $N2$ breakthroughs | The 6 queued $N2$ items (Wave-3B numerical semigroups, Bochner–Forman rigidity, signed complete-complex torsion, Witt-carry vs secant-tangent lifting, even-$d$ parity wall, 2-adic escape-ray atlas) are only partly visible in `VOL2`; no closure receipt in bundled tail. |
| **LPI-491** | ALIVE (Buckmaster NS deep peel) | Buckmaster certificate audit/julia/NS READMEs included in `VOL2` | Upstream audit/julia repo receipts after `navier-stokes#30` not found in bundle; completion not evidenced. |
| **LPI-492** | ALIVE (Buckmaster PRs + priorities $U$-$1$/$2$/$3$) | `math0#651` streaming codec (`141.45 GB` / `7,643` tar headers), `math0#645` Mechanism-A, `math0#648` DSS transfer (`193` thms), `kernels#131` etc. | `mhd_dss_monodromy_engine.py` was explicitly excluded from `math0#648` pending exact rational eigensolver discrepancy (`rho=1.16157731` vs `0.943398113`); accessible U-1 certificate codec/HF usability still open; upstream `navier-stokes-certificate-audit`/`-julia` receipts not found. |
| **LPI-493** | Maps complete (PSCI, Trinkle, arXiv 2612.31314); Phase-2 partially shipped | PSCI spectral-flow/Taylor/Pal theorems shipped in `math0-spectral-flow-ising-pal-bnn-lean4`; `math0#677` covers related discrete math | `trinkle23897/beating-neural-nets` learned-encoder/u-3 vision strike not found as a shipped Lean study in `VOL2`; PSCI ellipse etc. open. |
| **LPI-494** | ALIVE / partially shipped | `bayt#44` (`23` thms), `bayt#47` (`159` thms), `bayt` clci-khipu (`32` thms), `weft-loom#105/#106/#107`, `kernels#130/#131/#133` | `kernels#103` full end-to-end CPU strike (one shared `#43` fixture, encode+core+residual+decode, ≥10 independent worlds) explicitly **STILL OPEN** (`DISCOVERY_MAP_BAYT43_KHIPU_CHAKANA.md` §6 line 2139); `weft-loom#104` learned-encoder/shared-fixture + physical energy meter (`RAPL non-root unreadable`) unmade. |
| **LPI-495** (Arnold/Vassiliev) | Maps complete; Phase-2 mostly shipped | `math0#679` (`W_8/4`/Sona Arf/Euler), `math0#675` (SDiff/su(3)), `arnold-vassiliev-sona-e8`; `W_8/4` anatomy in `#681`; Khayyām discriminant in `bayt#45` | `U-2` SDiff/Zeitlin curvature shipped; `U-4` Vassiliev–cyclotomic separation shipped; residual `openai/math` independent replay not done. |
| **LPI-496** (Bhāratīya Gaṇita) | Phase-1 partial; `HOLD_NO_PR` (harvest strike) | Crash bugs (infinite loop at `chakravala_cubic_probe.py:337`, `pi/4` scaling at `madhava_certified_bounds.py:575`) recovered; most finding `N0` duplicates of `math0#652` / `bayt#42`; Pāṇini *vivakṣā* axis residual | High-regulator Voronoi cubic `RE_ENTER_PORTAL` only; Pāṇini third minimal-pair axis unshipped; `chakravala`/`madhava` receipts exist only as `madhava_bounds_out.json` (`472e3fd4bd8e`) after recovery. |
| **LPI-497** (Riyāḍiyyāt) | Phase-2 shipped in `bayt#45` (`59` thms) | Base-$B$ circle rank, Khayyām conic pencil/resolvent, Thābit–Haytham duality | No closure line in bundled ledger tail; residual items not individually itemized in `VOL2`. |
| **LPI-498** (Suanxue/Wasan) | Phase-2 shipped in `bayt#46` (`44` thms) | Seki dihedral $D_n\le A_n\iff n\equiv1\pmod4$, *zhíchú* pivot law, Sangaku Lorentz quadrics/Möbius $K_4$ | No closure line in bundled tail; residual e.g. full Wada/Ajima *Enri* quadrature not visible. |
| **LPI-499** (Toán học) | Partially shipped (`bayt-toan-reh-nikkassu`, `25` public) | Plimpton 322, Rhind $2/p$, frustum/sagitta/Huygens/La Bàn table | Layer-2 modern Vietnamese operators (Hoàng Tụy $GTZ$, Lê Dũng Tráng, Ngô Bảo Châu, Vũ Hà Văn) not found as shipped studies in `VOL2`. |
| **LPI-500** (Rḥ / Nikkassu) | Shipped with `LPI-499` in `bayt-toan-reh-nikkassu` (`25` public) | Plimpton, Rhind nine-prime exception set, frustum covariance, `8/13` sagitta crossover | YBC 7289 / `BEDROCK_IDENTITIES` etc. not individually visible in the shipped theorem list. |
| **LPI-501** (Khipu/Yupana/Tupu–Chakana) | Shipped in `clci-khipu-chakana-invariants` (`32` thms), `sona-yupana-symplectic` (`159` thms), `bayt#45` | Locke bijection, 2D SEC-DED Khipu code, Tupu radon–nikodym, $B_1(k)$ Ising gap, $45^\circ$ $\mathbb Z[\sqrt2]$ ladder | "Khipu $b_4$ parity tree" mentioned in the prompt is **not** a theorem string in the `VOL2` Khipu study; the shipped Khipu content is the 2D band×color code + Locke codec. Unified ≥200-item shared fixture `U-1` still open. |
| **LPI-502** (Sona/Ḥisāb/Oware) | Sona shipped (`sona-yupana` 159; `arnold-vassiliev-sona-e8` 51); Ḥisāb shipped in `math0#655` | Symplectic bicycle rank, Sona census, Sona Arf, al-Kishnāwī mod-6 swizzle | Akan *Oware*/*Ayò*/*Tchoukaillon* non-abelian sowing operators have **no** shipped theorem dump in `VOL2`; treat as dropped. |
| **LPI-503** (Quadrivium) | Shipped in `bayt#45` (`59` thms) | Base-$B$ circle rank + Mersenne extinction, Khayyām pencil, Thābit–Haytham duality | Some Quadrivium sub-questions (e.g. Ptolemy/Plücker/cluster, Archimedes Cattle) not evidenced as shipped in `VOL2`. |
| **LPI-504** | Superseded by `LPI-505` (zero-Grok hold) | Grok blitz | No separate closure; operational supersession only. |
| **LPI-505** | Phase-1 maps done; many Phase-2 PRs shipped | 10-cluster wave: chrom7 `245,622` edges, Goldberg/Batzoglou, Teufel, Kreiss, Baez PM7, exact-dft, 2026-3697 AES-192 refutation, Pickett–Coleman, SFT, Tavis Rudd; `math0#676..#682`, `definition#77/#78`, etc. | Open `U` items from maps (see 2.2/2.3), notably `GtzWeighted 6 3`, full `Pal_n^G` positivity, `chrom7` independent replay, TensorSAT/ContinuumCoder upstream `HOLD_NO_PR`. |
| **LPI-506** | Maps done; several Phase-2 shipped | `kernels#130/#131/#133`, `math0#675` etc.; `ftlc` bugs; MoonEP/Kimi/Kestrel audits | `ftlc` IEEE-754 counterexample Lean formalization `U-1` not shipped in `VOL2`; MoonEP/PARL schedule bounds open; `beating-neural-nets` open. |
| **LPI-507** | Maps done; Bulka `HOLD_NO_PR`; ScalingPC/phase-attn partially shipped | `definition#77` collision; `kernels#130` PC phase/E8; `math0#675` PcDag?; ScalingPC Cesàro inverse theorem is in `DISCOVERY_MAP...` | Phase-attn upstream bugs remain `HOLD_NO_PR` (`SOP-23`); `U-4` non-normal spectral guard unification and `U-5` clean-room metric design not in shipped Lean. |
| **LPI-508** | Routing directive | Neon primary + Mistral 5 Flash secondary, minimal Astra, zero Grok | Policy active; no numeric deliverable. |
| **LPI-509** | Maps done; `math0#668` shipped; Zenodo `25865933` `HOLD_NO_PR` | FugueMax posets, ExceptionalCasesCore (`26` thms), `Spin(6)` label repaired to $D_6=\mathrm{Spin}(12)$, AES-192 refutation map | `arXiv:2305.00583` tombstone-anchor proof-necessity witness is in map only (not a theorem string in `VOL2`); `UAIntegrity`/`BeckerLowerBound` open. |
| **LPI-510** | `SHIPPED math0#672` (`267` thms) | TuringZipAlgebraCore: CRC-32 finite field, Sherman–Morrison, mod-5 bit-atom ceiling, bicyclic monoid | Upstream `anar-bastanov/turing-zip` `HOLD_NO_PR` pending PI; no closure for upstream. |
| **LPI-511** | Shipped `bayt#45`, `kernels#132`, `bayt#46` + later `bayt`/`math0` historical bundles | Historical math Phase-2 graduation | No single closure line in bundled tail; residual Oware, some Quadrivium, modern Vietnamese, etc. |
| **LPI-512** | `SHIPPED math0#671` (`23` thms) | Graph-canonical Gram rank drop $h^2-h+2$, SRG plateau, Sylow $\lfloor b^2/4\rfloor$ | Upstream `Graph-Canonical-Labeling` `HOLD_NO_PR`; full `YCL/YCZ` Lean audit (579 modules) not done. |
| **LPI-513** | `math0#673` (`59` thms) shipped; `513B` escalated | Char-$p$ $PGL_n$ rigidity, Hurwitz–Hopf metallic locks, conformal inertia $\beta=1/2$, 2-body violation; $D_4/E_8/F_3$ caps etc. | `513B` Phase-2 (`#9384`) has no closure receipt in bundle; no confirmation all four $N2$ pillars (B1–B4) shipped. |
| **LPI-514** | Maps complete; most 514A/B items shipped across `math0#676..#682`/`kernels#133` | Graham counterexample `D=53,N=7,412` (`77.87B×` smaller), q-Pochhammer, cyclotomic blindness, Newton majorant, comb scan; sedenion 16D ceiling, Safavi-Naeini ellipse, Duda null vector, RoPE DC-blindness | Not all items have per-item closure receipts in bundle; `openai`-style follow-ups remain. |
| **LPI-515..520** | **ABSENT from the bundled `VOL1`–`VOL3`** | — | Compaction gap: no ledger/inbox/map entries in the provided corpus. Cannot audit without the missing ledger tail. |

## 2.2 Highest-leverage open `U` unlocks, ranked for next dispatch

**U-0 (blocker, not a map item): repair/re-audit `Foundation-0/n0sys#1` Phase 1.** Unify `n0sys_phase1_work/` (08:15–08:35 hardened core, no `state.py`) with `n0sys_phase1_closure/` (`state.py`/`F8`, shipped live PR #3 but still vulnerable to `P0-6a/b`, `P0-7`, `P1-3..6`), then rerun `verify_phase1.py`, `mutate_phase1.py`, `independent_checks.py`, and a fresh zero-shared-code adversarial audit. Evidence: `scratch/sprint_dec24/portal_lpi436_n0sys_weft96/{N0SYS_PHASE1_RECEIPT.md,AUDIT_N0SYS_PHASE1_VERDICT.md}`, `scratch/sprint_dec24/savant_sweep_jan01_1615Z/SAVANT_4M_HARVEST_STRIKE.md` §2.

Ranked map-derived unlocks:

| Rank | Unlock | Source map / exact target | Why it is top leverage | Concrete falsification / acceptance gate |
|---|---|---|---|---|
| **U-1** | **Formalize the Two-Operation $I_1$ actor + Laver intertwining bundle (fills missing `definition#79` deliverable)** | `portals_jan01_i1_actor_determinacy/DISCOVERY_MAP_I1_ACTOR_DETERMINACY_2305.md` §1.2, §2.1, §7 `U-1`; `[REDACTED_SECRET:private_org_ref]` or `math0` | The theorem is completely algebraic and finite-checkable; `VOL2` has **zero** Laver theorem strings and no Lean block for the `i1-actor-laver` header, so the PI #79 deliverable is currently a compaction drop. | Pure-`Init` Lean 4.37.1 file proving `J_q` classifies homomorphisms, $|A|!S(|B|,|A|)$ counts, $P_bP_a=P_aP_{a*b}$, periods $p_n=[1,2,4,4,8,\dots]$; exhaustive oracle for $|A|,|B|\le3$ and $A_n$, $n\le5$. |
| **U-2** | **Close the $m=5$ ten-slot integral Hodge problem on arbitrary 10-slot Bruhat–Tits trees ($p^r$-torsion)** | `portals_jan01_hodge_exceptional_chrom7/DISCOVERY_MAP_HODGE_TENSORSAT_EXCEPTIONAL_CHROM7.md` §2.2 `U-2`; extends `math0#681` | Current shipped `ten_slots_p2_staircase_1_36_41_42_closure` proves the $1\to36\to41\to42$ staircase on the extremal $p=2$ family; the arbitrary-tree $\operatorname{codim}(\Pi_p\subset H_p)\le1$ and $p^r$ torsion closure is the only remaining step to Rudd's codim-5 Integral Hodge Theorem. | Prove $\operatorname{codim}(\Pi_p\subset H_p)\le1$ for arbitrary 10-slot saturated lattices over $\mathbb Z_p$ ($p\ge2$), then add one tree-aligned twisted quartic $\nu_4(y_1,\dots,y_{10})$; falsify on all 5 extremal topologies and $p\in\{2,3,5,11\}$; exact integer oracle. |
| **U-3** | **2-adic deflated Dixon solver for Stieltjes–Hankel (Tangent/Secant/Euler) + extend `kernels#134`** | `portals_jan01_sft_48330_pal_lorentzian/DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` §6 `U-3` | Directly bridges the exact $v_2(H_n^{(0)})=[0,2,8,16,30,46]$ / $H_n^{(1)}=[1,5,12,23,38,56]$ law to `kernels#134`'s `H mod 2 = J` Dixon lifter; it is the missing 2-adic analogue for any matrix family that is singular mod 2. | Add closed-form $2^{v_2(H_n)}$ row/column deflation before Dixon lifting; verify exact signed-integer recovery for Tangent/Secant/Euler Hankel systems $n\le6$ with 3-mode byte-identical stdout and zero floats. |
| **U-4** | **Explicit frustrated 2-site $S=2$ boundary screening Hamiltonian (realize $9\to1$ collapse)** | `.../DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` §6 `U-4`; Marshall/stoquastic no-go | Only remaining unformalized item of the $arXiv:2612.48330v1$ bundle; sharpens the exact minimal-range $n=2$ frustration threshold and gives an explicit finite chain certificate. | Construct $B_\ell=\lambda(\mathbf S_1\cdot\mathbf S_2-\alpha)^2$ with $SO(3)$ invariance; verify $S\otimes S\otimes S/2$ has exactly 1 singlet for every even $S\ge2$ and 0 for odd $S$ (already checked for $S=1..6$), and verify $k_0:9\to1$ on a finite open spin-2 chain; exact rational/Clebsch–Gordan arithmetic. |
| **U-5** | **Regularity Denormalized-Lorentzian Conjecture for $Pal_n^G$ (all $n\ge3$ on every $2d$-regular ferromagnetic graph) + audit whether the 2d-regular theorem is actually shipped** | `.../DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` §6 `U-1(a)`/`U-2`; `math0-spectral-flow-ising-pal-bnn-lean4` (`143` thms) | The 3D case is shipped (`ulc_fails_strictly_all_n`), and the map's universal $2d$-regular ULC ratio $\frac{(d-1)n-1}{(d-1)(n+1)}$ (or $\frac{n+1}{n+3}$ for $d=2$), the $n=1$ degree-tail theorem, and winding $W_3$/$K_{2,6}$ counterexamples appear only in `VOL3`, **not** as theorem strings in `VOL2`. This is both a mathematical conjecture and a potential compaction drop. | For all $2d$-regular graphs and $n\ge3$, prove ordinary log-concavity via the exact universal prefix; worst-case search at $n=5..8$ (triangle-dense graphs); assert exact `Windmill W_3` `[1,1/7,1/7]` and `K_{2,6}` `[1,1/4,1/4]` counterexamples for general graphs. |

## 2.3 Additional open `U` items left in the maps (full inventory)

| Map | Open items not in the top 5 |
|---|---|
| `DISCOVERY_MAP_HG_SELMER_SHTUKA_PM7.md` | `U-2` re-enter `elliptic-integral-hodge` / `sym5-fano-selmer` Appendix B/C; `U-3` Stratum randomized-bridge repair; `U-4` `Stratum-Research-Group/TensorSAT` / `EllipticCurveRiemannHypothesis`; `U-5` supersingular extension of ordinary Tamagawa Theorem 1.1 and $W_3$ $b_{21}$-analogues for 29-adic strict kernel $C_1$ on `176c2`. |
| `DISCOVERY_MAP_HODGE_TENSORSAT_EXCEPTIONAL_CHROM7.md` | `U-3` Lean bundle for D1–D4 (partly shipped: `math0#681` Hodge/TensorSAT/Myers–Gauss–Bonnet, `math0#677` caps; `W_8/4` Serre II anatomy); `U-4` independent `chrom7` `verify.sh` replay + `[34]` Haar rigidity audit; `U-5` strict `HOLD_NO_PR` on 4 upstream repos. |
| `DISCOVERY_MAP_I1_ACTOR_DETERMINACY_2305.md` | `U-2` unified FIPS-197 AES-256/AES-192 erratum package; `U-3` `V3Transfer/Becker.lean` `LowerBound W`; `U-4` exact asymptotic depth law $d^*(\mathbf n)$; `U-5` audit `openai/math@a2bbc6f` `RiemannZetaValues.lean` (`enable_nanoda:false`). |
| `DISCOVERY_MAP_KREISS_DFT_FTLC_TURINGZIP.md` | `U-1` `ftlc` IEEE-754 Lean counterexample bundle; `U-2` cyclic mod-2 Hankel + centered recovery (partly landed in `kernels#134`); `U-3` integer polynomial certificate $P_i(s)\in\mathbb Q_{\ge0}[s]$ for Strong Kreiss; `U-4` finite-field NTT circuit Pareto; `U-5` responsible disclosure hold on `ftlc` bugs. |
| `DISCOVERY_MAP_NVIDIA_NVLABS_BIONEMO_NEMO.md` | `P1–P5` Phase-2 candidates: `GatedDeltaNet-2` non-normal contractivity (partly landed in `diffusion#12`), `Emerging-Optimizers` `Muon("aol")` sign inversion (in `diffusion#12` `NvidiaMlOperatorObstructionsCore.lean`), `avgflow` matrix-Fisher chirality, `Model-Optimizer` MXFP4→NVFP4 lattice (in `diffusion#12` or kernels study), `FastGen` MeanFlow M-estimator. Several map items need repo landing confirmation. |
| `DISCOVERY_MAP_PEER_EMAD_1337_0THERNES.md` | `U-1` formalize Resolvent-Concavity & signed-gate GDN-2 (partly in `diffusion#12`/`#13`); `U-2` cyclic Fuglede density `<49` + lukewarm charged Kottler (Kottler not found in `VOL2` shipped list); `U-3` `erdos142-folded-seam` upgrade `2.5049→2.5048`; `U-4` offline notes to `emad-ii/physics#5/#7`; `U-5` re-enter `conway-99`/`pentagon-dissection`. |
| `DISCOVERY_MAP_PHASEATTN_PC_KESTREL_MITNC.md` | `U-2` architectural transfer to predictive coding/equilibrium inference; `U-3` zero-cost drop-in fixes for `phase-attn` (held); `U-4` non-normal spectral guard unification connecting $\rho^*=\phi^{-1}$ with `diffusion#13` GDN-2 transient growth; `U-5` clean-room metric design standard. |
| `DISCOVERY_MAP_PSCI_POINCARE_BNN.md` | `U-3` 2-hop cross-patch bilinear stream for vision architectures; `U-4` Padé/rational Stieltjes extrapolation replacing Taylor flows on `poincare-ecog`; `U-5` Todd–Bernoulli phase-curvature compensation integration. |
| `DISCOVERY_MAP_SFT_48330_PAL_LORENTZIAN.md` | `U-5` higher-order $O(1/m^k)$ Stieltjes–Wallis rational envelopes (remaining item beyond ranked `U-1..U-5`). |
| `DISCOVERY_MAP_MOTIVIC_WITT_SHTUKA.md` | `U-1` multi-prime non-CM isogeny certificate; `U-2` $W_e$ elliptic-curve Stepanov lift; `U-3` higher-length magic lifts over $W_3(\mathbb F_p)$; `U-4` non-diagonal `CoreBridge` upgrade; `U-5` abelian fourfolds & exotic Tate classes. |
| `DISCOVERY_MAP_BAYT43_KHIPU_CHAKANA.md` | `U-1` unified `bayt#43 → weft#104 → kernels#103` ≥200-item shared fixture; `U-2` 2D Khipu product codes → hardware/KV-cache integrity; `U-3` exact coarsening purity metric; `U-4` Tupu adaptive quantization bins; `U-5` octagonal $\mathbb Z[1/\sqrt2]$ shift-and-add rotations. |
| `DISCOVERY_MAP_DIFFUSION_CONVERGENCE.md` | Mostly shipped in `diffusion#12`/`#13` and `math0#675`/`#681`; remaining: `NVlabs/Sana` mass-defect norm-envelope rescue (upstream `HOLD_NO_PR`), `SoloSpec` selective residual gate (upstream `HOLD_NO_PR`), and `pact_sites` long-range Woodbury–Schur selector. |
| `DISCOVERY_MAP_ARNOLD_VASSILIEV_CONVERGENCE.md` | Mostly shipped via `math0#679/#675/#681`; residual: upstream `TensorSAT`/etc. strict hold, independent replay of `verify.sh` for `chrom7`. |
| `DISCOVERY_MAP_WEFT104_EMPIRICAL_ABLATION.md` | `U-3` pretrained subword anchor follow-up for loss L1/L3; plus open learned-encoder/shared-fixture/energy-meter test. |

---

# Section 3 — Cross-PR Tightening & Consistency Audit

## 3.1 Master operators that subsume theorems across two or more repos

| Master operator (exact) | Repos / studies unified | Exact subsumption | Status / exact numbers |
|---|---|---|---|
| **Characteristic-$p$ Hasse–Frobenius filtration** $D^{[k]}\circ\mathrm{Frob}^r=\mathbf 1_{p^r\mid k}\mathrm{Frob}^r\circ D^{[k/p^r]}$ | `definition#77`/`#78` (`MotivicWittHodgeShtukaCore`, `TamagawaB21DeltaEisensteinCore`), `math0#670` (`WittCarryPolarizationCore`), `math0#681` (`HodgeTenslotE7GaussBonnetCore`), `math0-spectral-flow-ising-pal-bnn-lean4` (`SpectralFlowIsingPalBnnCore`), `math0-sedenion-cavity-rope` (char-2 RoPE) | All char-$p$ jet vanishings / Babbage unit promotion / $W_2$ carries / $H_8$ weight divisibility by 4 are instances. | Verified: Bridge S8-1 `390` Stepanov cases, `78` $\Omega$ cases, `16` $f^4$ polynomials, $H_8$ enumerator. |
| **Walsh–Hadamard $W_8=H_2^{\otimes3}$ / Kronecker butterfly** $(I-tE)^{\otimes n}$ | `math0#675`/`#679`/`#681` ($W_8/4$ $E_8$ isometry, $E_7$ anatomy, $\mathrm{Cl}(0,6)$), `kernels#133` (`CliffordWedderburnZornCore`: $64$ blades, Gram $8I_{64}$, $L_1=8$), `math0#681` TensorSAT (`plucker_swap_n_bit_universal`, `kronecker_butterfly_eq_slices_universal`), `weft-loom` phase-attn $H_{64}$ | $W_8W_8^\top=8I$, $\det W_8=2^{12}$; $F=W_8/4$ gives $\det F=2^{-4}$, $G=W_8/2$ inverse; $H_{64}=H_8\otimes H_8$ left parity subgroup $(\mathbb Z_2^7)^8$ index 256. | Verified Bridge S8-2 + existing study counts (`kernels#133` `32` thms, `math0#681` `110` thms). |
| **2-adic Kummer/digit-sum valuation** | `kernels#134` (`Ieee754PtxRcpHankelDetCore`), `definition#77` (Cauchy–Hilbert leakage determinant), `math0#674` (metallic clock WSS), `portals_jan01_sft_48330_pal_lorentzian` map / `math0-spectral-flow-ising-pal-bnn-lean4` (Tangent S-fraction / Wallis / Pal defect) | $v_2\binom{2m}{m}=s_2(m)$ gives $v_2(W_{2m})=4m-2s_2(m)$; scaled Hilbert $v_2(\det\widetilde H^{(A)})=[0,2,0,5,4]$ for $A=2..6$ exactly matches `kernels#134`; Pal defect $2+s_2(n+4)+s_2(n-4)-s_2(n)$. | Verified Bridge S8-4; exact match to `cauchy_hilbert_scaled_exact_dets_and_v2_n2_to_n6`. |
| **Mitchell/quotient-fiber collision operator** $\Delta C_2 = \Delta W+\Delta G$, $C_2(\pi_*p)-C_2(p)=\mathcal I_{\mathrm{intra}}$ | `bayt-al-hikma#43/#44` (`ConceptualInvarianceCore`), `diffusion#12/#13` (`NvidiaMlOperatorObstructionsCore`, `DiffusionScheduleInvariants`), `weft-loom#104/#106/#107` (`Weft104AdaptiveResidualCore` collision-impurity gate $1-C_2(p)$) | Same exact quadratic purity decomposition; `diffusion#12` breakthrough 2 and `bayt` Pillar 1 are the same formula, and `weft-loom#104`'s gate is $1-C_2(p)$. | Verified in study texts: `c2_two_element_fiber_jump_cr`, `c2_conditional_fiber_cleared_int`, `coarsening_delta_conservation_law`, `coarsening_purity_reversal_iff`. |
| **Discrete Pontryagin adjoint** $(I-J)^\top p=\nabla\ell$ and skip-DAG conditioning | `math0#669` (`HorologyCovectorDualityCore`), `kernels#130` (`PcDagPhaseE8Core`), `weft-loom#105` (`RedaptGdnInvariants`), `diffusion#12`/`#13` | Direct transpose identity; `pc_conservation_norm_core` and `telescoping_skip_dag_same_function`; the `Math0#681` / `CESARO` inverse yields $L\le\kappa<9(1+\pi^2/6)L<23.81L$. | Verified in `VOL2` theorem names; Maple/sweep #7 Bridge B-1 additionally checked exact rank-1 Woodbury gate sensitivity and the `1849/1296` contractive-skip costate amplification. |
| **Rank-1 gated-delta / non-normal update** $M(\beta,p)=(I-\beta uu^\top)\operatorname{diag}(-1^k,1^{n-k})$ and $M=I-k(b\odot k)^\top$ | `diffusion#12/#13`, `math0#675` (rgbv), `emad-ii/physics#7`, `weft-loom#104` (4-chunk split-stream) | Exact `det = β-1`, `tr = β(2p-1)`; non-normal defect $-c^2s^2(b_0-b_1)^2$; split-stream 4-chunk $m_4=-(k_0+k_1)$ and `-7/4` witness. | Verified Bridge S8-2; study theorem `split_rope_gdn_4chunk_universal_closed_form` in `Weft104AdaptiveResidualCore.lean`. |
| **$W_2(\mathbb F_p)$ carry $S_1$** | `math0#670`, `math0#674` (`MetallicWittWallSunSunCore`), `definition#77`/`#78`, `math0#676`? and `SpectralFlowIsingPalBnn` | $S_1(2;X,Y)=-XY$; Harmonic–Lucas $S_1(\alpha,\beta)\equiv\sum_{j=1}^{(p-1)/2}L_{p-2j}(m)/j\pmod p$; Wall–Sun–Sun equivalence $\pi_m(p^2)=\pi_m(p)\iff \delta_p(m)+S_1\equiv0\pmod p$; balanced Radon defect $1+W_p+2q_p(2)\pmod p$. | `math0#674` `38` thms; `VL1` Sweep #7 B-2 `528/528` pairs + `157/157` lifts; `definition#78` 11/11 pairs. |
| **$\mathbb F_2$ alternating-rank parity** | `bayt-sona-yupana-symplectic` (Sona $C_TC_T^\top$), `math0#670` (char-2 polarization $\operatorname{rank}(J_a-I_a)=2\lfloor a/2\rfloor$), `math0` Khipu 2D (rank $R+C-1$) | Every alternating matrix over $\mathbb F_2$ has even rank (Darboux), so Sona bicycle dim $\equiv\nu\pmod2$; Khipu kernel is exactly the $2\times2$ rectangle cycle space with $d_{\min}=4$. | Verified Bridge S8-5: `16+128+4096` Sona masks all alternation/parity `True`; Khipu ranks `3,4,5` and min weights `4`. |

## 3.2 Contradictions, supersessions, and corrections

| ID | Finding | Exact evidence | Severity / action |
|---|---|---|---|
| **S8-C1 (UNRESOLVED, carries prior C-01)** | `n0sys#1` Phase 1 has a green receipt (`29/29` checks, `29/29` mutants, `27/27` independent, R4 RC=0) and an independent `FAIL \| P0:7 \| P1:7 \| P2:5` audit; harvest strike says live PR #3 ships unpatched Phase-0 core vulnerable to `P0-6a/b`, `P0-7`, `P1-3..6`, while the remediated `n0sys_phase1_work` lacks `state.py`/`F8`. No closure receipt in `VOL2`. | `VOL1` lines 722, 823, 855–877; `AUDIT_LOG.md:13134` vs `AUDIT_N0SYS_PHASE1_VERDICT.md` | **CRITICAL.** Do not merge PR #2/#3; unify trees, refresh receipt, re-audit. |
| **S8-C2 (RESOLVED in bundle)** | `math0#668` `Spin(6)` label was wrong; should be $D_6=\mathrm{Spin}(12)$ (half-spin `32`). `VOL3` grep shows only `3` remaining `Spin(6)` strings, all correctly referring to rank-3 $D_3=\mathrm{Spin}(6)\cong SU(4)$ in `math0#661/#666` contexts (`VOL3` lines 3176, 3562, 3596). | `VOL2` `math0-continuumcoder-exceptional-cases/README.md`; `VOL3` lines 3176, 3562, 3596; `VOL1` C-02 | **RESOLVED** in this bundle; no stale `Spin(6)` for `#668` found. |
| **S8-C3 (RECONCILED)** | `kernels#134` reports `cauchy_hilbert_scaled_exact_dets_and_v2_n2_to_n6` valuations `(0,2,0,5,4)`; `definition#77` proves $\det H^{(A)}=\prod(j!)^3/(A+j)!$. These are not contradictory: `kernels#134`'s table is for the integer-scaled matrix $\operatorname{lcm}(1,\dots,2A-1)H^{(A)}$, whose valuations equal `[0,2,0,5,4]` for $A=2..6$; unscaled values are `[0,-2,-4,-8,-10,-14,...]`. | `VOL2` `Ieee754PtxRcpHankelDetCore.lean` README; `MotivicWittHodgeShtukaCore.lean` README; Python check in S8-4 | **RESOLVED / exact master formula.** Add the closed-form $v_2$ expression to both study READMEs. |
| **S8-C4 (TIGHTENED / SUPERSEDED)** | `Pal_n` 3D ULC failure ratio `(2n-1)/(2n+2)` in `SpectralFlowIsingPalBnnCore.lean` (`ulc_fails_strictly_all_n`) is the $d=3$ case of the later universal $2d$-regular formula $\frac{(d-1)n-1}{(d-1)(n+1)}$ ($d\ge3$), with $d=2$ ratio $\frac{n+1}{n+3}$; the universal formula specializes exactly at $d=3$: $(2n-1)/(2n+2)$. The $n=1$ degree-tail theorem and `Windmill W_3`/`K_{2,6}` counterexamples are in `VOL3` only. | `VOL2` `SpectralFlowIsingPalBnnCore.lean`; `VOL3` lines 1318–1340; Search for `Windmill`/`Degree-Tail`/`2d-regular` found `0` hits in `VOL2` | **MEDIUM / compaction gap.** The later general formula is stricter; verify whether the universal theorem was shipped in `math0#680/#682` outside the bundled signature list or is still Phase-1-only. |
| **S8-C5 (TIGHTENED)** | `math0#674` proves the exact metallic-clock mod-$p^2$ matrix law and 4-way Wall–Sun–Sun equivalence, confirming Sweep #7's `B-2` conjecture and explicitly refuting the naive `(M_m-I)^p/p` lift (`det(M_m-I)=-m`). Algebraically the shipped scalar/matrix carry law `2(m²+4)M_m^n ≡ 2(m²+4)εI + 2(L_p-m)(2M_m-mI) mod p²` is identical to Sweep #7's `M_m^{p-ε} ≡ εI + p·2(δ_p+S_1)/(m²+4)·(M_m - m/2 I)`, since $L_p-m=p(\delta_p+S_1)$. | `VOL2` `MetallicWittWallSunSunCore.lean` README (`38` thms); `VOL1` lines 915–923 | **CONSISTENT / shipped.** |
| **S8-C6 (TIGHTENED)** | `kernels#133` (`Moissanite-Labs/kernels`, `32` thms) extends the RNS pool from `kernels#131`'s `53` odd prime powers (`354.83` bits) to `54` pairwise-coprime maximal prime powers including $2^8=256$ (`>2^362` bits, exact `2,027,025×` over `256 + 53 odd primes` = `341` bits and `259,459,200×` over `54` primes = `334` bits); `math0#655` independently has $\log_2\operatorname{lcm}(1..256)=362.83$ bits. The `354.83`/`362.83` gap is exactly the 8 bits of the $2^8=256$ channel. | `VOL2` `CliffordWedderburnZornCore.lean` README; `QuatRnsE8FusedCore.lean` README; `VOL3` line 777 (Sweep #7) | **CONSISTENT / tightened.** Keep the exact distinction "odd pool `354.83` bits" vs "maximal-power pool `362.83` bits". |
| **S8-C7 (CONSISTENT)** | `bayt#45` universal Mersenne circle extinction (`universal_mersenne_circle_extinction`, `gaussian_frobenius_inert`) and `math0#674` Mersenne inertness (`(2^r-1)%4=3`, no $p\equiv3\pmod4$ divides $a^2+1$, no Mersenne prime splits in $\mathbb Z[i]$ or divides $2^{2k}+1$) prove the same number-theoretic obstruction from two independent directions. | `VOL2` `QuadriviumRiyaziyatDualityCore.lean` README and `MetallicWittWallSunSunCore.lean` README | **CONSISTENT**, mutually reinforcing; no bound weakened. |
| **S8-C8 (TIGHTENED)** | `math0-chromatic7-v3becker-cores` improves the six-colorability lower bound to `245,622` edges (vs baseline `245,510`, `+112`), and `math0#681` proves the sharp $(p,d)$ Gauss–Bonnet wall `p=5: 12χ ≥ (12-d)V_d` with `d=10` sphere `V=72` and `d=12` torus `V=63`; both are consistent. | `VOL2` `Chromatic7FiniteCore.lean` README; `HodgeTenslotE7GaussBonnetCore.lean` README | **CONSISTENT / tightened.** |
| **S8-C9 (CONVENTION, not contradiction)** | `math0-hodge-tenslot-e7-gauss-bonnet` README says "*all 240 `E_8` roots map integrally to norm-4 vectors*" while `math0-arnold-vassiliev-sona-e8` says `D_8^+` (`112+128`) maps onto $\Lambda(H_8)$. Under the standard $E_8$ root normalization ($\|\cdot\|^2=2$) $F=W_8/4$ maps roots to norm-$1$ vectors; under the doubled root normalization ($\|\cdot\|^2=8$, e.g. $v_{\mathrm{cut}}=(0^6,2,2)$) it maps to norm-$4$. Both are exact isometries up to the overall factor `2`. | Python check: standard roots norm² `{1}`; doubled roots norm² `{4}`, `240` distinct, `112→(0,112)`, `128→(16,112)` | **LOW.** Document "roots scaled by 2" to prevent a false contradiction when cross-reading the two studies. |
| **S8-C10 (CORPUS / BUNDLE, not math)** | `VOL2` contains **three headers pointing to the same `studies/rgbv-apollonian-jordan-horizon/RgbvApollonianJordanHorizonCore.lean (35 thms)`**: `math0-pal-lorentzian-aklt-hankel-lean4` (line 19954), `math0-rgbv-apollonian-jordan-lean4` (line 20321), and `math0-tweedie-kottler-e8-fuglede-lean4` (line 21225). Meanwhile `definition-i1-actor-laver-lean4` (line 17300) points to `studies/dilation-defect-coercivity-unification/README.md` (`63` thms) and has no Lean theorem block; `VOL2` contains `0` occurrences of `Laver` in theorem signatures. | `VOL2` headers lines 19954, 20321, 21225, 17300; `grep -ic laver VOL2` = `1` (the header line only) | **MEDIUM.** Do not count those three 35-theorem blocks as `105` theorems; the "Pal/AKLT/Hankel" and "Tweedie/Kottler/E8/Fuglede" names are mismatched with the Apollonian README. Reconcile the `5,272` theorem total and the missing Laver deliverable. |
| **S8-C11 (open, carried C-10)** | `math0#669`/`#670` public vs total counts: `#669` has `30` public + `19` private; `#670` has `66` top-level public / `129` total incl. `CR`/`FLD`. `VOL2` block header says `129 thms` for `WittCarryPolarizationCore.lean`. | `VOL2` line 21351; `VOL1` line 731 | **LOW.** Always quote public vs total. |
| **S8-C12 (open, carried)** | `M6_FLASH_TANGENTIAL_LPI01_02` refuted claims (`A7` `29/18` & `233/144`, `A5` even-`m` stride `s=2`, `B1` non-autonomous `H≡0`) are not in the bundled `VOL3` (only the Discovery Maps are bundled, not the `M6_FLASH_TANGENTIAL` file). Harvest strike says the banner was added to the file at `scratch/sprint_dec24/portals_jan01_lpi509/M6_FLASH_TANGENTIAL_LPI01_02.md`; it cannot be re-verified from `VOL1`–`VOL3`. | `VOL1` lines 724, 885; `grep` in `VOL3` finds no `Post-Audit Correction` banner | **LOW / bundle boundary.** Treat the audit `AUDIT_M6_TANGENTIAL_LPI01_02.md` as authoritative; do not quote `M6_FLASH` `A7/A5/B1` without it. |
| **S8-C13 (open, NEW)** | `VOL2` has no entry for `LPI-515..520` or any `PI #1..#78` beyond `PI #52/#59/#79`. `PI_INBOX.jsonl` tail ends at `LPI-514` (`2027-01-01T17:04:22Z`). If later ledger entries exist they were not consolidated into the 3 files. | `VOL1` lines 326–424; `VOL3` grep for `PI #` only hits `#52`, `#79` | **MEDIUM (compaction).** Re-export `PI_IDEAS_LEDGER.md` / `PI_INBOX.jsonl` tails beyond `LPI-514` before declaring the `11:48Z→20:25Z` sweep complete. |
| **S8-C14 (NEW exact check)** | Bridge S8-3: the Laver/Two-Op collision is genuinely an obstruction, not an embedding: `|A_n|` for $n\ge1$ contains non-bijective left translations $|\mathrm{im}L_a|\le 2^{n-1}$, while finite `NOR`+`·` actors are exactly permutation conjugations (bijective). Verified for $A_1..A_6$ (max non-full image = $2^{n-1}$, periods $p_n=[1,2,4,4,8,8]$). | Python Bridge S8-3 output | **N2 confirmed.** |

## 3.3 Reading boundaries (explicit)

- I did **not** open the upstream T0 README dumps in `VOL2` lines 1–16,335 (upstream repo READMEs under `aletheia-corpus`); I read all `36` Jan 1 study headers/READMEs and all non-`aletheia-corpus` Lean signature block headers/counts from line 16,336 onward, and inspected selected theorem-name lists. I did not read every Lean theorem signature line in full.
- I did **not** read every `VOL3` map line-by-line; I read the executive/verdict/theorem/unlock sections of the H&G/Selmer, Hodge/TensorSAT/Exceptional/chrom7, I1-actor/Laver, PSCI/Poincaré, Pal/AKLT/Hankel, Arnold/Vassiliev, bayt43/khipu, diffusion convergence, and PhaseAttn/PC maps, plus searched all `U-1..U-5` lines across `VOL3`.
- PR-number-to-study attribution after the bundled `VOL1` tail (`3,509` theorems at `17:25Z`) is taken from the `VOL2` study names, `VOL3` map references, and the prompt; no `gh`/network verification was run (strict read-only rule). Where a PR number is not directly evidenced I quote the study path instead.
- All Python checks were executed read-only via standard input with exact `int`/`Fraction` arithmetic; no script file was written (only this deliverable).

---

## SAVANT_SWEEP8_RECEIPT

```text
MODEL: opencode-go/subq-savant-1.5 --sweep-4m
SWEEP_ID: SAVANT-4M-SWEEP-8
WINDOW: post-2027-01-01T11:48Z (bundled corpus through ~20:25Z Jan 1)
WORKSPACE_RELATIVE_DELIVERABLE: scratch/savant_sweep8_corpus/SAVANT_SWEEP8_RAW_OUTPUT.md
WRITER_VIOLATIONS: none (only this file written; no git/gh/leanchecker/Mathlib/repo edits)

INPUTS_READ:
  - scratch/savant_sweep8_corpus/VOL1_LEDGER_AND_SWEEP7.md (full: 924 lines)
  - scratch/savant_sweep8_corpus/VOL2_SHIPPED_STUDIES_7REPOS.md (Jan 1 study READMEs + Lean signature headers/counts; lines 16336-21814 read in full for study metadata; upstream T0 dumps lines 1-16335 not opened in full)
  - scratch/savant_sweep8_corpus/VOL3_PHASE1_DISCOVERY_MAPS.md (headings + selected maps: HG/Selmer, Hodge/TensorSAT/Exceptional/chrom7, I1 actor/Laver, PSCI/Poincare, Pal/AKLT/Hankel, Arnold/Vassiliev, bayt43/khipu, diffusion convergence, phaseattn/PC, NVIDIA)
  - exact Python oracle runs executed via stdin only (no files written)

SECTION_1_BRIDGES (5):
  S8-1 [A,B,D] Hasse-Frobenius 4th-power silence = H_8 weight enumerator = W_2(F_2) carry: VERIFIED (16 f's x k<=16, 390 Stepanov cases p=2,3,5,7, 78 Omega cases, H8 dist {0:1,4:14,8:1})
  S8-2 [B,C] GDN-2 M(beta,p) x W_8/4 E_8 isometry x A_2 Coxeter/A_2 order 3-6 x H_64 parity index 256: VERIFIED (det W8=4096, F det=1/16, G det=16, 240 roots, 112->0+112, 128->16+112, E7 126->8+118, C_swap^3=I, M_flip order 6 det=-1)
  S8-3 [C,E] NOR+· actor Hom ≃ Surj(B,A), |A|!S(|B|,|A|), Laver rack P_bP_a=P_aP_{a*b}, Cesaro support U_L idempotent: VERIFIED (counts for |A|,|B|<=3; Laver A_1..A_4 all True; Cesaro L=2..12 exact)
  S8-4 [A,D,F] 2-adic s_2 master: Hilbert v2 formula, scaled [0,2,0,5,4], Tangent Hankel [0,2,8,16,30,46], v2(W_2m)=4m-2s2(m), Pal defect 2+s2(n+4)+s2(n-4)-s2(n): VERIFIED
  S8-5 [E,F,G] F2 rank/Euler: Sona bicycle c_P=k+nu-rank(C C^T), census 4/16/240, Khipu rank R+C-1 / d_ker=4 / d_sys=4, Yupana iff b>=3 & D>=b+1, Myers-Gauss-Bonnet p=5 d=10/12: VERIFIED

SECTION_2_RECOVERY:
  PI/LPI table: LPI-479..514 accounted; PI #52/#59/#79 only PI items present in bundle; LPI-515..520 absent from bundle; definition-i1-actor-laver has no Laver Lean block in VOL2
  Ranked U: U-1 Two-Op I1/Laver bundle; U-2 ten-slot m=5 arbitrary-tree p^r closure; U-3 2-adic deflated Dixon solver; U-4 frustrated 2-site S=2 projector; U-5 Pal_n regularity conjecture + verify 2d-regular Lean shipping
  Blocker U-0: n0sys Phase-1 green receipt vs FAIL audit (P0:7,P1:7,P2:5), live PR #3 vulnerable, unmet F8 state.py

SECTION_3_AUDIT:
  - n0sys contradiction UNRESOLVED (CRITICAL)
  - Spin(6) for math0#668 resolved to D_6=Spin(12) in VOL3
  - kernels#134 (0,2,0,5,4) reconciled exactly with definition#77 Hilbert det via lcm scaling
  - Pal_n 3D ratio (2n-1)/(2n+2) is d=3 of 2d-regular formula; 2d-regular/degree-tail theorems absent from VOL2 Lean dumps
  - math0#674 confirms/tightens Sweep #7 W_2 metallic law; Mersenne inertness consistent with bayt#45
  - VOL2 duplicate headers: 3 x 35-thm Apollonian file; 0 Laver theorem strings

CONTRADICTION_OR_WEAKENING_FOUND: yes (n0sys; VOL2 theorem-total/duplication and missing Laver block; 2d-regular map-only theorems; LPI-515..520 absent)
FINAL_RECEIPT_STATUS: SAVANT_SWEEP8_COMPLETE_WITH_OPEN_BLOCKERS
```
