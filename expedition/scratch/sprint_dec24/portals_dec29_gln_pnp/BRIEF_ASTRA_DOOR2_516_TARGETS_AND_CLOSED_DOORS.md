# Codex Astra Frontier Strike — Door 2: Full 516-Target Consequence Harvest & Beyond-`gln` Long-Closed Doors Map

**Objective:** Perform a systematic, adversarial, programmatic audit of ALL 516 comparator targets inside `constantterm/gln`, check the live MIT verification status, audit spec faithfulness (`Trap A–D`) on the major classical conjectures NOT yet audited in Round 1A/1B, AND map the **highest-impact long-closed mathematical doors BEYOND `constantterm/gln`** (SOP-22 Unlock Horizon `U-1..U-5`), with exact standalone sub-theorems we can prove independently right now!

**Strict Ground Rules (Laws 1–5):**
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door2_closed_doors/` (create it).
- `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`. Do NOT clone the 18M-line repo onto disk (`/home` ~24G free); use local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/{mit_gln_challenge.lean,mit_gln_comparator.json}` + Round 1A/1B reports + targeted small HTTP/`gh api` fetches as needed!
- ZERO hype, ZERO title-memory: every claim must cite verbatim Lean lines & pass explicit Trap A–D checks.

## Required Deliverables
1. **Live MIT Verification Scoreboard & Trust-Boundary Delta Check:**
   - Fetch `https://math.mit.edu/~drew/gln/` right now and record the exact status of all 8 verifiers (`comparator`, `Lean paranoid`, `nanoda`, `con-leche`, etc.) + timestamp.
   - Check if `constantterm/gln` has any new commits, open issues, PRs, or `patch.diff` explanations since 2026-12-29T06:34Z.
2. **Programmatic Census of ALL 516 Comparator Targets (`classify_516_targets.py`, R4 3/3):**
   - Parse `raw/mit_gln_comparator.json` and `raw/mit_gln_challenge.lean` to extract all 516 targets with exact name, module/namespace, kind (`theorem`/`lemma`/`instance`), statement signature, and dependency layer (Foundations / Combinatorics / World / Theta / Curves / Hecke / Shtuka / Results).
   - Output full machine-readable index `targets_516_catalog.json` + clean grouped summary table.
3. **Deep Trap A–D Faithfulness Audit on ALL Unaudited Major Classical Conjectures in `Results`:**
   - Round 1A/1B verified `_root_.RiemannHypothesis`, `grandRiemann`, `ramanujan`, `eigenvalueOneQuarter`, `galois_to_automorphic`, `automorphic_to_galois`, `p_curvature_theorem`, `arthurForm`, `genericTempered`.
   - NOW audit EVERY remaining blockbuster theorem in `Results` (verbatim Lean lines + unfolding every custom def to Mathlib primitives!):
     - `AbcConjecture` (is it effective or ineffective? Does it hit standard radical $\operatorname{rad}(abc)$ and coprime $a+b=c$?)
     - `ZilberPink` (exact statement vs standard Pink/Zilber conjecture)
     - `functoriality_all_representations` & Langlands functoriality clauses (what groups? $GL_n$ only, or general reductive groups? Compare directly with `jihaoliu 2612.0205`!)
     - `section_conjecture_theorem` (every single clause!) & `hasse_weil_smooth_proper` (every single clause!)
     - Any BSD / Tate / Hodge / Sato–Tate / Artin / Langlands–Tunnell / Gross–Zagier / Deligne / Ramanujan–Selberg / Dirichlet / Prime Number Theorem / Pair Correlation / Katz–Sarnak theorems present in `Results`!
   - Flag ANY vacuity, hidden hypothesis, unfaithful wrapper, or subtle weakening brutally honestly!
4. **THE LONG-CLOSED DOORS BEYOND `constantterm/gln` (SOP-22 `U-1..U-5` Unlock Horizon):**
   - Systematically map **8 concrete long-closed mathematical doors** opened if the `World L` + `ShtukaTheory` (modifications at legs) + `WeilBound` + `Cube.hasVolumes` + `Seed.claim` engine works — explicitly separating:
     - **Class I (Direct Conditional Corollaries of `gln` headlines):** What collapses in 1 page from RH + GRH + Ramanujan + Functoriality + ABC + Zilber–Pink + Section Conjecture (e.g., Artin primitive roots, ternary Goldbach / Linnik / Chebyshev bias / effective Chebotarev / effective Mordell–Faltings / Hall's conjecture / Pillai / Wieferich)?
     - **Class II (Structural Engine Unlocks — Using `World L` + Absolute Shtukas at Legs for Problems `gln` DID NOT SOLVE):**
       1. Montgomery Pair Correlation & Linear Independence (LI) of zeta zeros (`PointsAreZeros` + `CatZeroCone` curvature!),
       2. Birch and Swinnerton-Dyer (BSD) & Gross–Zagier / Beilinson–Bloch heights via leg-modified absolute shtukas,
       3. Effective ABC (turning an ineffective `World L` ultraproduct argument into an explicit constant — where does the ultraproduct lose effectiveness, and can finite-rank `Seed.claim` bounds recover an effective bound?!),
       4. Function-Field ↔ Number-Field bridge with `jihaoliu 2612.0205` (general reductive groups $G_2, F_4, E_6, E_7, E_8$ over number fields via moving Hecke modifications at legs!),
       5. Stark conjectures / Brumer–Stark / Hilbert's 12th problem via explicit leg modifications,
       6. Riemann–Roch on `Spec ℤ` (`Curve X`) -> Arakelov geometry & lattice-packing / Minkowski / sphere-packing bounds (`Foundation-0/math0` & `incentre-lattices`!).
     - **Class III (IMMEDIATELY PROVABLE STANDALONE `N1`/`N2` THEOREMS — ZERO DEPENDENCY ON 18.2M-LINE VERIFICATION!):**
       Pick the **Top 3 highest-EV concrete standalone theorems** inspired by this door that we can prove from scratch in Lean 4 / `Foundation-0/math0` RIGHT NOW, with exact statement, proof sketch, and falsifiable kill gate!
5. **Output:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door2_closed_doors/DOOR2_516_TARGETS_AND_CLOSED_DOORS_REPORT.md` ending with `# VERDICT: DOOR2_HARVEST_AND_UNLOCK_MAP_COMPLETE`.
