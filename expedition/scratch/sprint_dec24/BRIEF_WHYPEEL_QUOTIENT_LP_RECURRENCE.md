# Deep SOP-27 Recursive Why-Peel: Why Does Our Research Keep Linking Back to `Foundation-0/quotient-lp-bounds`? (`LPI-326`)

## Raz's Question
"i find it curious that our work keeps linking back to quotient lp bounds so why peel the nature of that recurring link pleace"

## Strict Anti-Smuggling & Honesty Mandate (`Law 4`, `Law 5`, `SOP-27` T1-T4)
Do NOT hand-wave "everything is convex optimization!" Run a rigorous, self-critical **SOP-27 Recursive Why-Peel** applying ALL FOUR tests of the False-Bedrock Sieve (**T1–T4**), explicitly measuring **how much is researcher/lens bias (`T1`) vs how much is genuine mathematical universality (`T4`)**, AND proving **explicit negative controls where `quotient-lp-bounds` FAILS HARD**!

## Required Audit & Exact-`Q` Boundary Oracle (`scratch/sprint_dec24/whypeel_quotient_lp_recurrence/`)
1. **Inventory Every Real Recurring Hit (and Separate Genuine Exact Transfers from Loose Analogies):**
   Inspect our actual verified receipts on disk (read-only):
   - `Foundation-0/quotient-lp-bounds` (`#26`, `#28`, `#29` — incomplete correlation matrices, PSD elliptope duals `Z`, `L_2` Frobenius repair),
   - `scratch/sprint_dec24/strike3b_chirality_and_eq/SOP27_WHY_PEEL_STRIKE3B.md` & `verify_sos_2sat_bridge.py` (discrete `2-SAT` UNSAT violation lower bounds, Book-of-`T`-Triangles `sup = 8` sharpness, exact `L_inf` equality `k* >= -<Z, I+H> / (4 max|Z_e|)`),
   - `scratch/sprint_dec24/KAIZEN_DELTA_2_REPORT.md` Convergence #2 (reverse Holder `(L_1, L_inf)` transfer back to continuous elliptopes `C_4, C_5, K_{3,3}\M` hitting `96.6-98.1%` of exact!),
   - `Foundation-0/continuum#70` (`HWI-471.1` Thomson/DtN) & `SchurEig` (`SOP27_WHY_PEEL_PARTA_PARTB.md`),
   - `LiftedConeDefect` / `Clebsch 1/32 Cut` / `incentre-lattices` / `SiliQuant` minimax bounds (check via `portal_ingest_interpose.py` over `epistemic_rag.sqlite` to see exact grounded hits vs misses!).
2. **Peel Through All 4 Layers (T1 -> T2 -> T3 -> T4):**
   - **T1 (Selection & Confirmation Bias Check):** Honestly diagnose how our own methodology (preferring exact pure-`Q` finite certificates, `Foundation-0` problem choices, RAG retrieval over prior duals) inflates the apparent frequency of `quotient-lp-bounds` links.
   - **T2 (Representation / Basis Check):** Strip ALL domain names (`Stage A -> B`) — what is the **exact bare operator** shared by every genuine transfer? (Show that "quotient LP" is actually a **3-part machine**: (i) **Symmetry Quotienting** via Reynolds averaging `Z_bar = (1/|G|) sum_{g in G} g Z g^T` collapsing high-dim search to tiny orbit variables, (ii) **Conic Farkas/Slater Separation** `<Z, M> < 0` with `Z in K^*`, and (iii) **Universal Dual-Norm Hölder Engine** `0 <= <Z, M> + <Z, X - M>` automatically turning ONE dual witness `Z` into simultaneous `L_1`, `L_2`, `L_inf`, AND discrete Hamming/violation lower bounds!)
   - **T3 (Dual / Inversion Flip):** Flip the lens: instead of asking "why do problems look like quotient-LP?", ask **"what classes of problems are MATHEMATICALLY BLIND to quotient-LP / conic-dual certificates?"**
   - **T4 (True Bedrock + Exact Verified Positive AND Negative Controls):**
     Write **`verify_qlp_recurrence_boundary.py`** (pure stdlib `fractions.Fraction` / exact integer arithmetic, `0` floats, `0` bare `assert`s, 3-mode R4 bit-identical stdout, `>=6` planted faults):
     - **Positive Theorem 1 (Reynolds Symmetry Reduction):** Prove explicitly on `C_4`, `C_5`, and `K_{3,3}\M` that averaging ANY asymmetric feasible dual `Z` over `Aut(G)` produces an exact orbit-quotient dual `Z_bar` with identical or tighter certification objective (why the "quotient" in `quotient-lp-bounds` is exact, zero-loss compression!).
     - **Positive Theorem 2 (Exact Universal Hölder Transfer `L_1 / L_2 / L_inf / Discrete 2-SAT`):** Verify to `0/1` exact rationals that the **SINGLE unchanged dual `Z`** from `quotient-lp-bounds#29` simultaneously certifies:
       - Continuous `L_2` Frobenius lower bound,
       - Continuous `L_1` total entrywise repair (`C_4: 1/6`, `C_5: 11/96`, `K_{3,3}\M: 2/15`),
       - Continuous `L_inf` minimax entry repair (`C_4: 1/24` vs exact `3/4 - 1/sqrt(2)`, `C_5: 11/468`, `K_{3,3}\M: 1/45` vs exact `3/5 - 1/sqrt(3)` — verify exact rational tightness ratios `>96.6%` without floats using squared inequalities!),
       - Discrete `2-SAT` UNSAT clause violation count `k*`!
     - **Negative Control 1 (Non-Conic Chirality Blind Spot — `Part B` `S_5 -> SL_4`):** Prove explicitly that Reynolds averaging / positive-cone duals CANNOT certify orientation/determinant obstructions (`det = -1` cancels under convex averaging — e.g. `1/2 (I + (-I)) = 0` destroys invertibility/determinant; the group `SL_4(K)` is non-convex!).
     - **Negative Control 2 (Strict Integrality Gap / Non-Convex Discrete Gap):** Exhibit an exact finite graph/CSP instance where the basic LP/SDP quotient relaxation gives a strictly loose bound (explicit exact rational gap, e.g., `K_3` / Odd-Cycle / `MAX-CUT` / `Chvatal-Gomory` fractional vertex vs integer optimum!) proving that quotient-LP/SDP hits a sharp T4 ceiling whenever discrete integrality or higher-order tensor/group structure cannot be separated by low-degree cones!
     - **Negative Control 3 (Non-Quadratic / Data-Dependent Posterior — `Part A` T4b):** Show why conic static duals do not replace non-convex dynamical barriers (`U'' = -4` bimodal double-well).
3. **Output Deliverables:**
   - `scratch/sprint_dec24/whypeel_quotient_lp_recurrence/verify_qlp_recurrence_boundary.py` (3-mode R4 PASS, `>=6` faults caught).
   - `scratch/sprint_dec24/whypeel_quotient_lp_recurrence/SOP27_WHY_PEEL_QUOTIENT_LP_RECURRENCE.md` (`<=115L`, starting with a **<=15L plain-English jargon-free intuition** for Raz, followed by T1–T4 table, verified positive & negative control witnesses, and concrete portfolio unlocks — including whether the `Holder (L_1, L_inf)` lemma belongs in `quotient-lp-bounds` / `exact-obstructions`!).
   - Post `[done]` (`<=8L`) + `swarm_wait`.
