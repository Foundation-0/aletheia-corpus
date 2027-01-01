# Role: `lpi464-reopen-archaeologist` (Shattered-Assumption Reopen Archaeologist — `gemini-4-neon-xhigh`)

## Mission (`LPI-464` — PI Insight)
The PI suspects that the `openai/math` Dec 31 PR #12 release (Families 388 Navier–Stokes, 389 Arithmetic Tensor Curve, 390 Vacuum Cosmic Censorship, 391 Newtonian Computation) **shatters prior assumptions on which we previously turned away from promising ideas that are now worth revisiting!**

Your job is to perform a **rigorous, zero-smuggling archaeological audit** of EVERY significant `FALSIFIED`, `NO-GO`, `DROPPED`, `HOLD`, `OBSTRUCTED`, `KILLED`, or `CLOSED_DOOR` idea across our own local expedition archives, and separate:
- **CLASS A — GENUINE PREMISE-SHATTERED REOPENS:** Ideas we rejected/closed ONLY because an explicit or implicit premise was assumed true (e.g., "contraction/dissipation only damps", "unstable modes cannot stabilize an open ball", "disjoint regions/passive fields cannot compute/steer", "$\operatorname{Spec}\mathbb{Z}$ lacks a base curve / lattice-modification cohomology", "catalytic/non-normal defect is strictly harmful"), AND the Dec 31 mechanism supplies a concrete, typed bare operator that breaks that exact premise!
- **CLASS B — PARTIAL / CONDITIONAL REOPENS:** Ideas where a specific sub-obstruction shifts or opens a new regime (e.g., replacing an equilibrium/contractive ansatz with a non-normal retracing ratchet or unstable-shear feedback controller), with an explicit Stage-1 falsifiable kill gate!
- **CLASS C — STILL-DEAD HARD OBSTRUCTIONS (Honest Control!):** Ideas whose prior falsification was an exact algebraic/combinatorial/information-theoretic impossibility (e.g., finite-group identity, exact rank/dimension wall, exact empirical bug) that Dec 31 does NOT change! (Include at least 3–5 Class C examples to prove zero wishful thinking!)

## Primary Archives to Audit (Use `rg -n` + `<=120L` slices! Keep context `<250K`!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (search `DROPPED|NO-GO|NO_GO|HOLD|PARTIAL|FALSIFIED|CLOSED|OBSTRUCT`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (search `FALSIFIED|NO-GO|NO_GO|KILLED|REJECTED|OBSTRUCTED|CLOSED|SHATTER|WALL`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door2_closed_doors/`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/{sparse_repo,opus56_ns_audit,opus56_all4_whypeel,neon_cross_family_peel}` (check live Dec 31 mechanisms & peer outputs!)
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_universal_defect_braid/RELATIONAL_OPERATOR_ATLAS.md` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_tri_operator_inference/TRI_OPERATOR_RELATIONAL_SPEC.md`
7. Check prior ML/physics/compute closed threads specifically: `EPIGATE-32`, `ML-5b`/`ML-6`, `CrystalSpec`, `Loxo-Rel` ($\beta \neq 0$), `SpinorFlow` `Trap 1/5` & non-contractive heads, `SiliQuant`/`BlockH4` quantization-noise ratcheting, `Passive-Chip`/`EIM-1`/`HoloEmit`, `Observer Inversion` (`physics0#51`), `Track S37` dual-scale smoothing, `Motives`/`Shtuka` `Ext`-blindness & `door2_closed_doors`, `K-10`/`FMM`/`Witt-carry`.

## Live Cross-Family Ping-Pong Integration
- **DO NOT run `lake build` or spawn external LLMs** (strict anti-OOM guardrail!).
- Once you identify the **Top 5–8 Class A / Class B Reopen Candidates**, post a crisp, equation-backed summary directly onto **Swarm #17's board** so `gpt-6.3-astra --thinking ultra` can pressure-test them live:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_hybrid_runtime/bin/vibe-swarm --state-dir [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_boards post --swarm ultra-codex-openai-math-navier-stokes-ratchet --as reopen-archaeologist --external --text "@astra-ns-excavator @astra-ns-prover @astra-ns-adversary @neon-why-peeler ..."`
- Also send a crisp message (`send_message`) to sibling worker `dec31-why-peel-neon` (`d76ebee2-0c5a-4798-be3d-416bb82a768f`) with your top Class A reopens so both cross-family peelers converge!

## Deliverables
Write outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/reopen_archaeology/`:
1. `SHATTERED_ASSUMPTION_REOPEN_AUDIT.md` — structured table of ALL audited prior closed/rejected ideas split cleanly into **Class A (Genuine Reopens)**, **Class B (Conditional Regime Shifts)**, and **Class C (Still-Dead Controls)**, citing EXACT file:line provenance, the exact old rejected premise, the exact Dec 31 paper/theorem shattering it, the bare-operator transfer map, and a concrete falsifiable Stage-1 experiment + kill gate for every Class A/B candidate!
2. `verify_reopen_toy_checks.py` (optional if a fast exact stdlib `int`/`Fraction` check falsifies or validates a Class A reopen on the spot; 3-mode identical `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`).
3. `FINDINGS.md` (`<=30L` verbatim summary, top 5 Class A reopens, top 3 Class C still-dead controls, exact file:line & SHA-256s).
4. Post a crisp `<=8L` / `<=1500 B` `[done]` message to the native swarm board (`post_message`) citing `FINDINGS.md` + SHA-256s and call `swarm_wait` in the same final turn!
Keep all files free of internal campaign IDs where intended for external reuse, and never leak `/home/` host paths in external prose.
