# EXCAVATION_BRIEF — Portal Batch `dec27_b` (Lossless T0, `SOP-18/19`, 0 GPU)

- **Artifacts:** `raw_t0/kintali/{index.html,NEXP.pdf,NEXP.tex,hexagon-2612.08020v1-source.zip}` (44p, `2026-12-25`, 0 Lean/code, `hexagon:2612.08020v1`) & `raw_t0/scaled_kannan/scaled-kannan.pdf` (3p, `2026-12-26`, no author printed inside PDF; hosted on Bjørn Kjos-Hanssen's directory). Full DAG: `LINK_DAG.md`.
- **Novelty/Provenance (`Law 4`):** `NEXP.pdf` is `uncompiled_source` (AI-generated mix: Codex/GPT 5.5–6.3 Astra; "Human understanding: some parts"; radical claims on homepage incl. `ETH.pdf`, `QRH.pdf`, alongside real `arXiv:2611.05356` QGC). Default `N0` until independent full line-by-line / Lean audit. `scaled-kannan.pdf` explicitly labels itself folklore.
- **Kintali Exact Theorems (`NEXP.tex`):**
  - **Thm 1.1:** $\mathrm{NEXP} \not\subseteq \mathrm{TC}^0_{\mathrm{nu}}$ (poly-size, const-depth, unbounded MAJ/AND/OR/NOT).
  - **Thm 1.2:** $\mathrm{NSUBEXP} \not\subseteq \mathrm{NC}^1_{\mathrm{nu}}$, where $\mathrm{NSUBEXP}=\bigcap_{\varepsilon>0}\mathrm{NTIME}(2^{n^\varepsilon})$ (also rules out poly-size formulas & poly-length width-5 BPs via Barrington).
  - **Thm 6.1 (Engine):** Deterministic multitape exact `#SAT` in $2^{n-\lfloor\sqrt{n}\rfloor}\mathrm{poly}(n)$ for $\mathrm{TC}^0_{\mathrm{nu}}$ (size $\le(n+1)^A$, depth $\le H$) and fan-in-2 depth-$O(\log n)$ poly-size circuits.
- **Kintali Proof Chain & Bare Operators (`Stage A -> B`):**
  1. **Lem 2.1–2.3 (Short bilinear maps / Referee identity):** $\mathbb{F}_2$ bilinear $A,A'$ ($\le\lambda U$, $U=n^{o(1)}$) via $j$-sections, formal $\partial^S$, char-2 det shift $P(Z+\mu)$, linear-code degree reduction $\implies [x,y]\subseteq H_0+\sum_{i=1}^k H_i$.
  2. **Lem 3.1 (NOF transcript):** $T=2^{\lfloor(\log n)/64\rfloor}$ players, $p\le n^{1/3}$ public bits, local checks $Y_i(x_{-i},z,\pi)\in\{0,1\}$ s.t. $\sum_\pi\prod_i Y_i = F(x,z)$ over $\mathbb{Z}$; uses §3.2 short-list splitting + §3.3 gate-level recursion.
  3. **Lem 4.1–4.3 (Disjoint matching identity):** Colored matching complex $K(j,N)$ fills through $s$ ($N\ge rj+s+1$) $\implies$ $\exists g_M\in\mathbb{F}_2$ ($\kappa=rD+D-1$) with $G((z_S+\sigma\alpha_S)_S,\alpha)+G(z,\alpha)=\sigma\alpha_{[\kappa]}$.
  4. **Lem 5.1 (Exact table sum):** Word-pairing ($K\to K/2$), admissible selectors $\mathcal{C}$ hitting all $W_\mu\setminus W_\lambda$, suffix permutations $B_C$, ranked subset conv over $\mathbb{Z}/M_0\mathbb{Z}$ (Zeta/Möbius), recursive $C_1\ne C_2$ correction; $2^{TL}\mathrm{poly}(TL,\log M_0)$ for $L\ge 2^{16}T^{11}b$ ($5Q_0$ size recurrence).
  5. **§6–9:** 3-to-2 carry-save MAJ$\to\mathrm{NC}^1$ + wide tree grouping (`g=⌊(log n)/10⌋`) $\to$ IP=PSPACE circuit prover + STV/NW reconstruction + Hensel lifting root-finder + easy witness (`Lem 7.1–7.3`) $\to$ Beneš network trace check (`Lem 8.1`) $\to$ delayed diagonalization (`Lem 8.3`). §9 adds computable cutoff $H(k)$ (`Lem 9.1`), subexp clock $J(n),a(n)$ (`§9.2`), padded strategy circuits (`Lem 9.2`).
- **Classical Barriers:** Non-relativizing (white-box tree grouping, IP=PSPACE, IKW), bypasses Natural Proofs (Williams algorithmic indirect diagonalization), non-algebrizing (NOF topology + subset convolution).
- **0-Shared-Code Checks Executed (ALL PASS):**
  - `Lem 2.1`: $\mathbb{F}_2$ product rule (30/30 random polys), $\partial_i^2=0$, $\binom{i}{N-1}\equiv 1\pmod 2 \iff \{N-1,2N-1\}$ ($N=2,4,8$).
  - `Lem 4.1`: $(r,D)=(1,2)$ exhaustive (128), $(1,4)$ (5120), $(2,2)$ solved $5/15$ matchings (1280).
  - `Lem 5.1`: toy $d=6$ ranked conv minus 8 non-trivial $C_1\ne C_2$ terms == target mod 17; $5Q_0$ identity; $s_i/a_i\ge 2^{14}$ recurrence; §6 margin `63/64-43/64=5/16`.
  - `scaled-kannan`: `n=256` $\implies m=128\le 256$, $s=2^{64}$, $s^2>s(2\log s+4)$.
- **Scaled-Kannan Exact Theorems (`scaled-kannan.pdf`):**
  - **Thm 1:** $\mathrm{P}=\mathrm{NP}\implies\exists L\in\mathrm{DTIME}(n^{O(\log n)})$ with $L_n$ needing circuit size $>2^{\lceil\log n\rceil^2}\ge n^{\log n}$ for **all** $n\ge 256$ (a.e.).
  - **Cor 2 / Rem 8–9:** $\mathrm{P}=\mathrm{NP}\implies \mathrm{QP}\not\subseteq\mathrm{P/poly}\implies \mathrm{SUBEXP}\not\subseteq\mathrm{P/poly}\implies \mathrm{NSUBEXP}\not\subseteq\mathrm{NC}^1_{\mathrm{nu}}$; contrapositive $\mathrm{NSUBEXP}\subseteq\mathrm{NC}^1_{\mathrm{nu}}\implies \mathrm{P}\ne\mathrm{NP}$; unconditional: $L\in\mathrm{QP}^{\Sigma_2^p}$ (prefix search on `Ext ∈ Σ₂ᵖ`).
  - **Crucial Cross-Check:** `P=NP` does **NOT** contradict Kintali's Thm 1.2 — it *implies* it!
- **Load-Bearing Lemmas & Residual Audit Risks (NO fatal bug found yet; NOT yet Lean-verified):**
  1. `Lem 2.1` section induction indexing ($E_{j,S}$, $\deg < 2^b < N$, $\Gamma_a$ support family) + `Lem 2.2` code-distance union bound.
  2. `§3.2` short-list splitting: `y_i = Z_i^\circ = v_\tau\cdot C` visibility on misses vs visible monomials + intermediate list growth across `L_*` merges.
  3. `§3.3` projected teams `(\theta(c)_\beta=l, f_j(Y,\beta)=s_j(c,Y))` + `2^{J_0 m^{1/10}}` indicator blowup vs `m \ge H(k)`.
  4. `Lem 5.1` fixed-tape batch-sort width / `K=1` variable-`S_\lambda` Möbius aggregation & `Lem 9.1` explicit computability of `H(k)` with zero hidden non-uniform constants + `Lem 9.2` `B_n` exponent absorption.
- **SOP-19 Interposition (`2/7` pillars hit; `interpose_hits.json`):**
  - `pure_math_formal` (`math0/studies/selectors-walks-majority/SELECTORS.md:7` — exact neighbor: disjoint-matching parity sign reversal!; `point-charges` ALREADY credits Kintali Aug 2026 `n=8` counterexample `N1`).
  - `architecture_silicon` (`HoloSphereSpinorBarrington.lean` `#47` — Barrington width-5 BP = `NC¹_nu`; `FWHT` vs Zeta/Möbius **obstruction**: XOR-group character vs $\subseteq$-poset incidence, NOT identical!).
  - `definition/verge/silic0n/weft-loom/SiliQuant/Bayt al-Hikma`: no direct exact-operator hit beyond standard carry-save 3-to-2 & Beneš routing (record N/A; 0 smuggling).
- **Top 3 Astra / Opus 5.6 Ping-Pong Strikes:**
  1. **S1 (`Lem 4.1–4.3` + `Lem 5.1` Lean 4.36):** Formalize the colored matching complex filling identity & the core pairing+admissible-selector+ranked-conv+correction identity (completely self-contained, directly bridges `math0/SELECTORS.md`).
  2. **S2 (Adversarial line-by-line audit of `§2.1 + §3.2 + §3.3 + §9.1`):** Hunt for any hidden degree/visibility/cutoff bug in the referee section induction, `y_i = v_\tau\cdot C` substitution across merges, projected-team player counts, or `H(k)` uniformity (the real make-or-break seams of `NEXP.pdf`).
  3. **S3 (Algorithmic harvest & `scaled-kannan` Lean check):** Formalize `scaled-kannan.pdf` (tiny 3p proof $\to$ `QP^{Σ₂ᵖ} ⊈ P/poly` & `P=NP ⇒ NSUBEXP ⊈ NC¹_nu`) and test whether Kintali's **disjoint-matching NOF identity** or **carry-save / Beneš** yields a concrete `SiliQuant`/`HoloEmit` exact-gadget win.
