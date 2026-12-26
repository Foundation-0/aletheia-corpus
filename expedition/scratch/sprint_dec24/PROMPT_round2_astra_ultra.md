# Frontier Research Ping-Pong — Round 2 (Adversarial Falsification, Deepening & Recursive Why-Peel)

## Context & Mission
You are the Round 2 adversarial frontier mathematician & theoretical architect in a 4-round synthesis ping-pong.
- **Zero GPU usage.** Pure mathematics, exact symbolic/rational verification (`fractions.Fraction`, `int`), and falsifiable architectural theory.
- **Goal:** Do NOT settle for incremental tweaks or vocabulary analogies. Ruthlessly stress-test, try to break, tighten, and—if warranted—replace or transcend Round 1's proposed objects (**PCS-WY** and **SG-Hub / Strang-D4-PCS**) to reach a **genuinely groundbreaking, bedrock mathematical/architectural object** that unlocks multiple new doors simultaneously across recurrent/looped neural inference, lossless/low-bit quantization, OOD length/depth extrapolation, multi-modal docking, and grounded hardware/sensor state.

## Primary Inputs on Disk (Read Directly — Do Not Rely on Summaries)
Read all of these primary files carefully before forming your verdict:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/PEER_IMAGES_VERBATIM.md` (exact transcription of all 7 peer lead images)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND1_NEON_XHIGH.md` (Round 1 synthesis, 9-peel Why-peel spine, PCS-WY & SG-Hub proposals, and §5's 5 open obstructions)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round1_identities.py` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND1_ORACLE_OUT.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PEER_LPI341_EXCAVATION_RECEIPT.md` (Korobochka Zenodo 18109461 Relativistic Soliton Mechanics + Balestriero & LeCun arXiv:2610.39302v1 Platonic Representation Hypothesis with JEPAs)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NRDXP_GROUNDING_NECESSITY_RECEIPT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/FINDINGS.md` (finite Shannon conservation + Decoder Refinery wall + complete-prefix grounding)
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_LYAP_AND_SU2_LLG_REPORT.md` (empirical Dory 2.0 4B `68.7°` exit rotation at `k=3->4`, `L2: 397.7->118.6`, plus 3-seed `SU(2)-BoundedLLG + Causal O(1) Ewald` hitting `100.00%` at `1x` & `4x` OOD vs Local-Glial `6.03%` drift illusion)
7. Independent Lean 4 verified qualification receipts (strict mathematical ground truth):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_LLG_EWALD_LEAN_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_CAUCHY_BINET_FADDEEV_RECEIPT.md`

## Mandatory Adversarial Attack Agenda (Check Every Single Point!)
You MUST attack Round 1 across all of the following axes and report exact counterexamples, tight obstructions, or repaired exact theorems:

1. **Attack on PCS-WY (`H(u; r, phi) = I - (1 - r e^{i phi}) u u*`):**
   - **Non-unitarity & Rank Collapse vs Ewald Memory:** For $r < 1$, $H^* H = I - (1-r^2) u u^* \neq I$. Does the chronological WY form $I - U T U^*$ preserve conditioning as sequence length $L$ grows, or does $\prod_{k=1}^L H(u_k; r_k, \phi_k)$ suffer exponential rank collapse / $\kappa(T)$ blowup, and what happens to the exact rank-1/contractive $T$ recursion when $u_j = 0$ (recall the verified Lean obstruction that $T + T^* = T^*(U^* U)T$ fails at $u_1 = 0$)? Also resolve the exact triangular convention mismatch (`verify_round1_identities.py:234` lower-triangular `H_4..H_1` vs upper-triangular `H_1..H_r`).
   - **Basin Boundary, Polar Neutrality & Finite-Precision Floor:** Pure LLG is NOT globally contracting on $S^2$ (both poles fixed, radial direction neutral -> `17%` norm loss by step `4096` without renormalization). Inspect PCS-WY's projective map on $S^2 \cong \mathbb{CP}^1$: at the antipodal pole $z_+ = -1$, $\rho_{\mathrm{PCS}} = \frac{2r^2}{(1+r^2)+(1-r^2)(-1)} = 1$ (repelling pole / zero contraction!). What is the EXACT global contraction domain, the exact Lyapunov spectrum on $\mathbb{CP}^1$, the exact Q1.15 / W8A8 rounding-plus-renormalization stability bound, and whether PCS-WY is genuinely new (`N2`) or a known Möbius / hyperbolic-isometry / Cayley-transform / contractive-Householder construction (`N0`/`N1`)! Be brutally honest on novelty (`N0`/`N1`/`N2`).
   - **Interaction with Dory 2.0's `68.7°` Exit Rotation (`k=3->4`):** Dory 2.0 4B explicitly uses a large non-contractive `68.7°` readout rotation (`L2: 397.7->118.6`) on the final loop! If you impose pure contraction, you fight the readout exit. How does a truly general recurrent operator cleanly separate **contractive reasoning workspace** from **isometric/projective readout exit** without ad-hoc hacks?
   - **Phase Necessity & Escapement Global-Max Wall:** Recall the verified Lean obstructions: `real_multiplier_obstruction` ($P \ge 3$ requires complex/2D phase), `resonance_not_global_max` ($P^* = 6$ is NOT global max without $1 - e^{-\gamma P^*} < \sin(2\pi/P^*)$), and `bloch_grid_error_127` ($3/64516 > 4.65\times 10^{-5}$ by $+9.3\times 10^{-11}$, yet actual rounding error is $< 4.65\times 10^{-5}$ via parity of 3 odd squares). Does PCS-WY's $\phi$ provide strict Pareto dominance over real $SO(3)$ / $O(2)$ blocks, and what is the exact relation to Korobochka's carrier demodulation $\psi = \Psi e^{-i\omega_0 t}$ and Othello's $+14.2$ pp symplectic precession ($\gamma \neq 0$ vs meridian trapping at $\gamma = 0$)?

2. **Attack on SG-Hub (`Schur-Grounded Stiefel Hub`) & `Strang-D4-PCS`:**
   - **Lossy-Projection == MI-Gap Master Obstruction:** Four independent results converge here: (i) `sideBudgetEquality`: $I(X;E\mid Y) - [I(X;Z) - I(X;Y)] = I(X;(Y,E)\mid Z)$, (ii) PRH nuisance erasure $(I-P)KP$ and spectral gap $\beta_1 > \alpha_k$, (iii) $D_4$ `board_compression_not_faithful` (`64->10` drops 4 isotypic blocks; `528` entries required for lossless), and (iv) Dory 2.0 `72 KiB` diagonal damping falsification. Where does SG-Hub itself leak task-MI? Is the Col 4 Soma `256 < d_hub` fix actually a partial isometric embedding $Q \in \mathrm{St}(d_{\text{hub}}, d_{\text{in}})$ ($Q^\top Q = I_{d_{\text{in}}}$, NOT $Q Q^\top = I_{d_{\text{hub}}}$) and what information-theoretic capacity bound does that impose on hardware/sensor grounding?
   - **Chirality / Reflection Blindness:** Recall `moment_two_sided_blind` — two-sided equivariant moment matrices are blind to $O(d) \setminus SO(d)$ chirality; chirality requires ONE invariant + ONE equivariant factor. Check whether `Strang-D4-PCS` or Stiefel $O(k)$ vs $SO(k)$ docking has a hidden chirality blindness defect!
   - **Resolving ALL 5 Open Obstructions from Round 1 §5:** Address every single obstruction raised in `ROUND1_NEON_XHIGH.md` §5 directly with proofs, counterexamples, or exact repairs.

3. **Recursive Why-Peel (T1–T4 False-Bedrock Sieve) Turned Onto Round 1 Itself:**
   - Do NOT repeat Round 1's 9 peels verbatim. Turn "Why?" ruthlessly onto Round 1's own synthesis:
     - *Why* do Möbius/spinor projective updates ($SL(2,\mathbb{C})$ / $SU(2)$), contractive Householder-WY rank-1 monoids, Ewald orthogonal complements, Stiefel $O(k)$ docking, Woodbury–Schur complements, and finite Shannon conditional-MI conservation keep collapsing onto the **same** algebraic skeleton?
     - Strip every domain label to bare operators (Stage A -> Stage B). Apply the T1–T4 false-bedrock sieve (reject vocabulary renaming, reject single-domain analogies, reject untestable metaphysics, stop ONLY at a certified mathematical theorem / exact obstruction / universal property).
     - **Future-Back Inversion:** Stand 5 years ahead where looped/recurrent/multi-modal architectures run losslessly in Q1.15/W4A8 at $O(1)$ per token with exact $4\times+$ OOD extrapolation and provable grounding. Looking back at 2026 Transformers, RoPE, RMSNorm, AdamW/Muon, and even the peer's raw LLG/WY/Cerebro prototypes — what single obvious shared default assumption are ALL of them still trapped inside, and what **single clean mathematical object** (repaired PCS-WY, a deeper generalization such as a **Hyperbolic / Conformal-Symplectic / Cayley-Schur-Stiefel Contractive-Isometric Bundle**, or something sharper that YOU derive!) removes that assumption?

4. **Independent Zero-Shared-Code Exact $\mathbb{Q}/\mathbb{Q}[i]$ Verification Oracle:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round2_adversarial.py` (ZERO imports from `verify_round1_identities.py`, ZERO floats, ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)`, pure `int`/`fractions.Fraction`, exact rational/Gaussian-rational arithmetic).
   - Verify EVERY counterexample, rank-collapse/conditioning test, antipodal pole / Lyapunov boundary check, MI-gap / Stiefel $Q^\top Q = I$ vs $Q Q^\top = I$ check, chirality check, and EVERY new identity you claim in Round 2.
   - Run it in all 3 isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical JSON output written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND2_ORACLE_OUT.json`.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND2_ASTRA_ULTRA.md` containing:
   - §1 Executive Verdict on Round 1 (honest `N0`/`N1`/`N2` audit of PCS-WY, SG-Hub, and Strang-D4-PCS, with exact kills & repairs)
   - §2 Adversarial Stress-Test of PCS-WY, SG-Hub, and All 5 Round-1 §5 Obstructions (with explicit formulas & exact oracle check IDs)
   - §3 Recursive Why-Peel of Round 1 + Future-Back Inversion (T1–T4 certified bedrock)
   - §4 The Upgraded / Newly Discovered Bedrock Mathematical Object (exact bare-form definition, theorem statements, minimal impossibility walls, and why it unlocks >=3 distinct doors simultaneously)
   - §5 Concrete Handoff to Round 3: Exact falsifiable Stage-1 experiments (CPU exact-$\mathbb{Q}$, RTX 3080 8 GiB micro-benchmarks with matched nulls & hard kill gates, and Lean 4 formalization targets)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round2_adversarial.py` + `ROUND2_ORACLE_OUT.json` (`3× -I` byte-identical, `0` floats, `0` bare `assert`s)
3. Concise receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ROUND2_ASTRA_ULTRA_RECEIPT.md` (<=30 lines: SHAs, check counts, key kills/upgrades, top bedrock object name & bare equation).
