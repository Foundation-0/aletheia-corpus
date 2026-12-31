# SOP-27 Why-Peel — Savant 4M Sweep #12 (False-Bedrock Peel of HA-1..HA-5 and R-4 / R-7 / R-10 / R-14 / C-3)

**Protocol:** strict 4-step SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peeling with the
mandatory **T1–T4 False-Bedrock Sieve**:
- **T1** (Numeric/Empirical Parameter) — accidental constants, sample sizes, hardware/seed limits.
- **T2** (Implementation/Representation Choice) — coordinate conventions, batching, hash scopes, fixed architectures.
- **T3** (Proven Structural/Algebraic Obstruction) — exact theorem / counterexample / lower bound. **STOP here.**
- **T4** (Open Frontier Boundary) — unproved conjecture or missing oracle, tagged explicitly, zero metaphysics.

**Trigger cleared:** `[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER]` from
`SAVANT_4M_SWEEP_12_REPORT.md` (SHA-256 `b5d9622d73ba03e7633c99ec7bb30aeeecc333b33cbc4e42322959c85dedf69b`,
receipt `SAVANT_4M_SWEEP_12_RECEIPT.md`) — cleared by this document.
**Provenance discipline:** every `file:line` cited below was re-read directly from disk on 2026-12-31 before
assertion; the `R-4` peel additionally rests on the independent exact replay receipt
`pure_math_physics/opus64_j3o_g9_octonionic_mubs/NORM_AUDIT_CHECK.md` (42/42 exact checks PASS,
script `scratch/sprint_dec24/norm_audit_replay_r4.py`, SHA-256 `e548d78f7623c78d60e78c8699323b094037feb5ef9d7ec138ac43d83fdb402b`).
Paths are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition` unless absolute. Mode: read-only; zero git push,
zero GitHub API write, zero network.

---

## Peel 1 — HA-1: "An edge/claim's status is a local function of its endpoints and its own sentence."

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption (sweep report §2 HA-1): *"`label = f(src, dst, text)`; therefore better local features or
query-time local re-ranking can fix graph memory."* Counterexample on disk:
`scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SOP27_WHY_PEEL_LPI436.md:109-113` —
"### T4 Certificate β — Pairwise Classifier Impossibility … **Minimal counterexample (3 nodes, 2 edges):**"
(G1: `A→B` binding; G2 adds `C→A` "C retracts A" so `A→B` becomes nonbinding; pairwise feature tuple
identical, labels differ), machine-verified by `verify_sop27_lpi436.py` (`Overall: PASS`,
`local_feature_space_size: 18`, `global_context_space_size: 512`). Live empirical wall:
`ASTRA76_SEMCAL_NOISECANCEL_REPORT.md:3,34` — 72/72 contested choices resolved yet only 20/72 DOC queries
completed, all 52 failures dropping a required uncontested singleton write.

**2. Future-Back Inversion.** Standing in the solved future (n0sys Phase 1 fixtures live, the `kernels#103`
wall broken by global-closure adjudication), the invisible default we carried was that *status is a property
of the edge token* — that the graph around the edge is noise rather than signal.

**3. Recursive Why-peel.**
- **Why 1 (T2):** the feature vector `(src, dst, text)` is a *representation choice* — it deterministically
  drops all global context (upstream retractions, competing claims, promotion references).
- **Why 2 (T3):** Certificate β is an exact minimal counterexample: for `n=3, k=2` the local feature space
  (18) is smaller than the global context space (512), and the G1/G2 pair has identical pairwise features
  with opposite labels, so **every** deterministic pairwise classifier errs on at least one of `{G1, G2}`.
  This is a proven pigeonhole obstruction, not an empirical shortfall.

**4. Stop.** **T3 proven bedrock** (Certificate β, machine-verified). The claim "better local features fix
graph memory" is **FALSE_BEDROCK**. (T4 residue, explicitly tagged: whether *any* learned local head can
approximate global closure well enough on real 512K corpora is an open empirical question — no oracle exists yet.)

**5. Next falsifiable experiment + kill gate.** Encode G1/G2 as n0sys Phase 1 fixture F6: any candidate
local classifier receives identical features on G1/G2 and must fail; the global adjudicator must classify
G1 binding / G2 nonbinding and propagate a later `retracts` edge to all descendants. **Kill gate:** any
pairwise-only arm passing F6, or any failure of transitive retraction propagation (already tested in F2).

---

## Peel 2 — HA-2: "One global confidence threshold can both admit valid singletons and reject invalid competitors."

**1. Observed surprise / naive assumption (verbatim, with provenance).**
`scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot/ASTRA77_WEFT96_REPORT.md:138`
(verified on disk): *"For a closure-valid singleton scored 1/4, an invalid competitor scored 1/2 and the true
winner scored 3/4, no threshold accepting scores at or above it gives the exact desired admission set.
Rejecting the competitor drops the singleton. … In a constructed 72-case analogue with 52 weak and 20 strong
singletons, threshold 3/4 gets 72 choices and 20 complete chains. Splitting the decisions gets 72 of each
while still rejecting revoked singletons."* Machine record `THEORY_LEDGER.json` `T3`
(`"contest_and_complete": [[72,20],[72,72]]`). Live: ASTRA-76 solved 72/72 isolated competing choices yet
completed only 20/72 DOC queries (`ASTRA76…:3`).

**2. Future-Back Inversion.** In the solved future, *admission* and *contested arbitration* are two separate
gates with separate scores. The invisible default carried was that one scalar score plus one threshold can
serve two logically distinct decisions ("is this record eligible at all?" vs "which competitor wins?").

**3. Recursive Why-peel.**
- **Why 1 (T2):** single-threshold scoring is an *implementation choice* that conflates eligibility with
  arbitration — two different decision problems forced through one scalar.
- **Why 2 (T3):** exact witness `1/4 < 1/2 < 3/4`: no threshold separates `{singleton, winner}` from
  `{competitor}`; the 72-case analogue proves the split protocol strictly dominates (72/72 vs 72/20).
  Proven by direct construction, not by measurement.

**4. Stop.** **T3 proven bedrock** (threshold impossibility + split-protocol dominance, exact rational
scores). T4 residue (tagged): the split protocol "assumes reliable eligibility" (ASTRA77:138's own caveat) —
building a reliable eligibility oracle on real data is open.

**5. Next falsifiable experiment + kill gate.** n0sys Phase 1 fixtures F5 (52-weak/20-strong singleton
analogue) and F7 (the `1/4<1/2<3/4` witness): require 100% complete chains and 0 false admissions from the
split arm. **Kill gate:** any single-global-threshold policy passing F5/F7; on the live `kernels#103` model,
uncontested genuine-write retention < 90%, nonbinding rejection < 90%, or false additions > 1%.

---

## Peel 3 — HA-3: "Learned wiring / more interconnect freedom is the source of compositional gain, and a pairwise/marginal rank score can find it."

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Sweep §2 HA-3 bare assumption: *"Changing the execution graph (or choosing its ports by marginal/local rank)
adds expressivity beyond a fixed schedule or matched fixed bus."* Counter-evidence on disk:
`ASTRA77_WEFT96_REPORT.md:111-115` (verified) — the operator-law table over all 625 assignments:
`(2,2)` non-assoc+comm gives 13 term classes vs 12 fold classes with **0** matching orders (Certificate α's
conditions **not necessary**), and `(2,4)` gives **2** matching fold orders (**not sufficient**);
`:35,75` — learned wiring `512/512` ties matched fixed-interconnect MoE `512/512` via exact fixed-bus
emulation with coefficient vectors `(a,0,1),(0,a,1),(a,1,0),(1,a,0)`; `:123-132` — `LR`/`LRG` bilinear
greedy-rank synergy gap `2`, and any ≤2-probe selector succeeds in at most `1/4` of four worlds.

**2. Future-Back Inversion.** In the solved future, topology advantages are decided by exact finite criteria
(`T \ L` truth-table separation) *before* any GPU spend. The invisible default carried was that "more
degrees of freedom" implies "more expressivity" — when a fixed bus can already realize every routing.

**3. Recursive Why-peel.**
- **Why 1 (T2):** architecture search space and marginal-rank feature scores are *representation choices*;
  a pairwise/marginal score cannot see 3-way synergy (the `LR`/`LRG` gap-2 witness).
- **Why 2 (T3):** exact computation over all 625 assignments of the candidate law: a DAG separates from
  every fold iff its truth table lies in `T \ L`; the fixed-bus vectors realize all routings, so wiring is
  not identifiable from behavior; non-assoc+non-comm is not sufficient for separation (`(2,4)` row).

**4. Stop.** **T3 proven bedrock** for the finite criteria (`T \ L`, fixed-bus emulation, 4-world `≤1/4`
bound, greedy-rank gap). **T4 open boundary (tagged):** whether *some* architecture on *some* law class can
beat every fixed schedule at scale — no general oracle exists; each claim needs its own `T \ L` computation.

**5. Next falsifiable experiment + kill gate.** For any candidate operator law, compute `T \ L` over all
assignments; if empty, the architecture cannot separate — kill the claim. Run the 4-world family with
≤2-probe selectors (must succeed in ≤ 1/4 of worlds). For `J₃(𝕆)`: exhibit the minimal 3-leaf octonion
associator witness and `G8 ≠ 0` on `J₃(𝕆)` while `G8 = 0` on special algebras. **Kill gate:** any
learned-wiring claim that ties a matched fixed-bus MoE at equal parameters/tokens/FLOPs on unseen
out-of-template compositions.

---

## Peel 4 — HA-4: "Mean shortest path or node count predicts the fabric win, and equal-split peak load reflects the topology's value."

**1. Observed surprise / naive assumption (verbatim, with provenance).**
`scratch/sprint_dec24/portal_lpi437_brainstorm5/raw/siliconcordat_loom_15.md:26-29` (verified on disk):
"| Cayley | 4.951276 | 711.333 | 775.5 | / | Kautz | 4.941781 | 709.969 | 1151.5 |" followed by
"Cayley has 32.65% lower peak load under this particular routing rule, **not** lower mean hops or measured
throughput." — i.e. on matched 432-node degree-3 diameter-6 graphs the Cayley graph has *higher* mean hops
(`4.951276 > 4.941781`) and *higher* mean arc load (`711.333 > 709.969`), yet 32.65% lower *peak* load
under equal-split shortest-path routing. `loom#15` also states the `336→432` (`28.57%`) is vertex count,
"not measured throughput", and that the 972-node standard Kautz already attains degree 3 / diameter 6.

**2. Future-Back Inversion.** In the solved future, fabric evaluation is routing-aware and spectral: the
winner is decided by the declared operator's `m/M` and by optimized routing, not by mean hops. The invisible
default carried was that *one routing rule's peak load is a topology property* and that mean hops is the
metric that matters.

**3. Recursive Why-peel.**
- **Why 1 (T1):** the numbers come from one witness export (`d_3_6.json`), one equal-split shortest-path
  routing rule, one traffic model — sample and routing parameters, not invariants.
- **Why 2 (T2):** equal-split shortest-path routing (and the choice not to declare a symmetrization of the
  directed graph) is an *implementation choice*; optimized load-balanced routing can redistribute load.
- **Why 3 (T3):** Door 62 proves an exact spectral criterion — for a symmetric graph with `m = λ₂`,
  `M = λ_max`, inertia beats optimized diffusion **iff `m/M < 3−2√2`**
  (`DOOR62_OBSERVER_FLOCK_REPORT.md:52-58`); vertex count and mean hops provably do not decide the
  dynamics winner. Random graphs with `m/M ≈ 0.14–0.17` (below crossover) still did not repay the heavier
  update (`:165`).

**4. Stop.** **T3 proven bedrock** for the Door-62 spectral identity and for "mean hops ≠ fabric win" as a
general inference (**FALSE_BEDROCK**). **T4 open boundary (tagged):** the actual fabric win of AGL(2,3)
Cayley vs matched Kautz/torus/RRG under optimized routing — no simulator run or hardware measurement exists
yet; zero metaphysics attached.

**5. Next falsifiable experiment + kill gate.** (i) Independently replay `d_3_6.json` BFS: must reproduce
layers `(1,3,9,26,75,173,145)`, `mean = 2134/431`, `expansion_lower = 24/83`, `bisection_lower = 63`,
`arc_min = 669`, `arc_max = 747` (all fields verified present on disk). (ii) Declare the symmetrization
(symmetrized adjacency or bipartite double cover), compute exact `m/M`, apply `m/M < 3−2√2`. (iii) Re-run
peak load under **optimized load-balanced routing** with skewed MoE traces at matched area/wiring.
**Kill gate:** BFS mismatch kills the export; `m/M ≥ 3−2√2` kills any inertia-beats-diffusion claim; the
32.65% peak-load advantage collapsing below 10% under optimized routing, or any p99 regression, kills
promotion; any mismatched node-count comparison without explicit labeling is killed.

---

## Peel 5 — HA-5: "Context subtraction cancels additive framing noise; a physically constrained observer beats a blind equal-storage adapter; damping/diffusion choice is universal."

**1. Observed surprise / naive assumption (verbatim, with provenance).**
`ASTRA76_SEMCAL_NOISECANCEL_REPORT.md:44` (verified on disk): *"the range of the three genre means for the
assertion channel went from 2.147 contextual logit units to 2.351 after subtraction. For nonbinding it went
from 2.205 to 2.620, and for revocation it fell from 2.464 to 1.656."* — subtraction *widened* two genre
spreads. `DOOR62_OBSERVER_FLOCK_REPORT.md:7` (verified): *"The phase-constrained observer recovered 5.40 dB
against raw INT8 propagation on average. Yet an equally sized blind complex adapter achieved higher final
SNR and lower KL on every one of the 60 paired trials."* `AUDIT_FLASH_GPU_STRIKE11_VERDICT.md:49`
(verified): *"The package's own experimental verdict is 0/3 preregistered hypotheses passed"* (audit
itself PASS, `:10`).

**2. Future-Back Inversion.** In the solved future, every calibration mechanism is identified by an exact
risk identity before it is trusted. The invisible defaults carried were (a) that context effects are
additive and hence subtractable componentwise, and (b) that a strong physical prior cannot be dominated by
blind equal-storage learning.

**3. Recursive Why-peel.**
- **Why 1 (T1):** frozen `Qwen2.5-1.5B` logits, specific genres, specific batch shapes — empirical sample
  parameters (compounded by R-14's batch-size flip).
- **Why 2 (T2):** componentwise subtraction `Δφ = φ(p,c) − φ(∅,c)` is a *representation choice* that
  assumes an additive decomposition the frozen model never promised.
- **Why 3 (T3):** Door 62's exact risk identity `R_W/R_I = 1 − ‖(I−W)S^{1/2}‖²_F / tr(P+S−C−Cᵀ)` proves
  strict improvement **iff `C ≠ S`** (`:46-48`) — a proven structural condition, plus the measured
  falsifications above (60/60 blind wins; 0/3 preregistered hypotheses; genre spreads widening).

**4. Stop.** **T3 proven bedrock** for the Wiener–Schur risk identity (`C ≠ S` criterion) and for the
falsity of the universal claims (measured counterexamples). **T4 open boundary (tagged):** whether *any*
context-subtraction variant helps on *any* genre of the frozen model — open until `C` and `S` are estimated
on held-out logits.

**5. Next falsifiable experiment + kill gate.** Estimate `C` and `S` on synthetic validation / held-out
logits; require `C ≠ S` to predict the *sign* of the `Δφ` gain per genre. Always include the blind
equal-storage pair-adapter control; report the raw `σ²_s0/σ²_sK` ratio next to `W_mem`'s `37.2×` gate.
**Kill gate:** reject additive subtraction on any genre where variance increases or where predicted risk
ratio `< 1` yet measured loss increases; reject any observer claim without the blind-pair control.

---

## Peel 6 — R-4: `G8` normalization conflict between two shipped studies (`math0#519` vs `math0#521` vs `math0#523` controls)

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption: *"two shipped verifiers that both pass their own exact checks must agree on what `G8` is."*
Reality (all lines verified on disk): `opus63_glennie_g8_j3o_global/verify_glennie_global_j3o.py:560,692,1564`
uses `G8_128` and asserts `ip(G8_128,C) == q*3` (i.e. `Q = ⅓⟨G8,C⟩`, matching its `MANUSCRIPT.md:5,25,27`);
`opus64_j3o_g9_octonionic_mubs/verify_j3o_g9_mubs.py:421,434,1284-1287,1342-1345` uses `G8x64`, labels
`⟨G8,C⟩ = 6_Q8` at `:1287`, and takes `g8 = scal(F(1,64), G8x64(...))` at `:1342` with
`‖g8‖² = 32/81` at `:1344`; `MANUSCRIPT.md:9,23,207,210` (byte-identical to
`OPUS64_J3O_G9_MUBS_REPORT.md`, SHA-256 `c5f70d12…e8842dfd`) claims `⟨G₈,C⟩ = 6Q₈` and
`sup‖G₈‖² = 32/81`. The `math0#523` issue controls
(`portal_lpi437_brainstorm5/raw/foundation-0_math0_523.md`) state unnormalized `Q=−4, ‖G₈‖²=72` →
normalized `Q=−4/27, ‖G₈‖²=8/81`, and `Q=0, ‖G₈‖²=40` → `5/729`.

**2. Future-Back Inversion.** Standing in the solved future (`math0#523` launched with correct controls,
`OPUS-68/69` citing consistent norms), the invisible default carried was that "`G8`" is a uniquely
normalized object across studies — when each study had silently carried its own `{x,y}`-slot convention.

**3. Recursive Why-peel.**
- **Why 1 (T2):** *representation choice* — math0#519 `MANUSCRIPT.md:25` defines
  `H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y)` with **undoubled** `X∘Y` in the last slot, while
  math0#521 `MANUSCRIPT.md:9` uses McCrimmon's `{x,y} = xy+yx = 2(X∘Y)` in that same slot ("so that
  ⟨G₈,C⟩ = 6Q₈"). That single factor-2 in the slot doubles `H8`, hence `G8`.
- **Why 2 (T2):** *naming* — the raw vector is called `G8_128` in opus63 and `G8x64` in opus64 while being
  the **same 27-vector**; the divergent names invited divergent divisions (`/128` vs `/64`).
- **Why 3 (T3):** *exact algebraic fact, now machine-verified* by the independent first-principles replay
  (`NORM_AUDIT_CHECK.md`, 42/42 PASS): `V := m63.G8_128 = m64.G8x64 = m64.grad128 = 128·G8_std`
  componentwise on random dense triples and both control triples; `G8_std = ∇_C Q8` (cubic-extraction
  identity verified in all 27 directions); both `math0#523` controls reproduced exactly from raw Fano
  octonions in exact `Q(√2,√3)` arithmetic (`Q=−4, ‖G8‖²=72` → `−4/27, 8/81`; `Q=0, ‖G8‖²=40` → `5/729`);
  m64's scale gives `‖V/64‖² = 288 = 4×72` and `⟨V/64,C⟩ = 6Q`. Additionally m64's own Banach arithmetic
  (`verify_j3o_g9_mubs.py:1346`) computes `grad2 = 8/81` — the *standard* bound — and only `:1347-1348`
  multiplies by 4 for the doubled headline.

**4. Stop.** **T3 proven bedrock** (exact scale relations, componentwise, machine-verified). Verdict:
**m64's `G8` = 2× the standard `G8` of the math0#519 pinned manuscript / math0#523 controls (4× in
`‖G8‖²`)**; m64's Banach argument, rescaled, already proves the standard sharp `sup‖G8_std‖² = 8/81`
(attained at the canonical triple). No T4 residue on the scale question itself.

**5. Next falsifiable experiment + kill gate.** Apply the surgical patch plan (`NORM_AUDIT_CHECK.md` §6:
relabel `G8x64`→`G8x128`, fix the `:1287` label/assertion scale mismatch, add the standard-scale twin
checks `‖G8x128/128‖² = 8/81`, `⟨·,C⟩ = 3Q`, add the `canonical(1)` cross-check `Q128=512, ‖G8/128‖²=72,
⟨G8/128,C⟩=12=3Q` to both verifiers, annotate `MANUSCRIPT.md:9,21,23,152,207,210,257`), and inject the
10-line amendment into `BRIEF_OPUS69_MATH0_523.md` (§6b). **Kill gate:** any `G8`/`G9` norm or contraction
quoted from `math0#521` without the 2× (vector) / 4× (norm²) rescale; any claimed standard-`G8` bound
below `8/81`; any `OPUS-68/69` deliverable citing `32/81` as the standard supremum.

---

## Peel 7 — R-7: n0sys `dependency_closure_hash` is not an adjudication-context hash (stale-cache risk vs retraction state)

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption: *"the stored `dependency_closure_hash` identifies the adjudication context, so it can key
a cache or trust gate."* On disk: `n0sys_phase0_work/docs/PHASE0_SCHEMA.md:55-57` (verified) —
"`dependency_closure_hash` = `sha256_hex(canonical_json(sorted(node_ids)))` over the transitive upstream
proof-dependency closure of `src_id` **including `src_id` itself**, computed **pre-insertion**";
`n0sys/schema.py:30-31` (verified) — `PROOF_DEPENDENCY_KINDS = ("depends_on", "supports")` and
`CONFLICT_KINDS = ("refutes", "retracts")`; `n0sys/adjudicate.py:200` (verified) —
`def dependency_closure(graph, node_id):` recomputed at query time; `n0sys/graph.py:588-590` (verified) —
`verify_integrity()` replays seq order against the stored hash.

**2. Future-Back Inversion.** In the solved future, adjudication always happens at query time and the stored
hash is treated as a provenance receipt, never as a cache key. The invisible default carried was that the
hash *covers everything that can change a node's status*.

**3. Recursive Why-peel.**
- **Why 1 (T2):** *hash scope* is an implementation choice — it covers only proof-dependency kinds
  (`depends_on`/`supports`), is computed pre-insertion, and **excludes** `refutes`/`retracts`.
- **Why 2 (T3):** *proven structural fact* — appending a `retracts` edge after insertion leaves the stored
  `dependency_closure_hash` unchanged while query-time `adjudicate_node` flips the status to `refuted`;
  `verify_integrity` (graph.py:588-590) replays seq order, so post-insertion conflict edges never
  invalidate an older edge's stored hash. A cache keyed on the stored hash is therefore provably stale
  after any retraction. This is a demonstrated hazard, not a conjecture.

**4. Stop.** **T3 proven bedrock** (hash-scope exclusion + query-time recomputation semantics, read
directly from the shipped code). T4 residue (tagged): none on the mechanics; the Phase 1 question of
whether typed closure beats retrieval at scale remains open (README:20 "Research proposal, not implemented
or validated yet").

**5. Next falsifiable experiment + kill gate.** Phase 1 fixture (Sweep-12 Strike 1, action 2): insert a
node, record its `dependency_closure_hash`, append a `retracts` edge from a new node, then assert
(a) adjudication flips to refuted and (b) the stored hash is unchanged — documenting the stale-cache window.
**Kill gate:** any cache or trust gate keyed on `dependency_closure_hash` without query-time
re-adjudication; any design that lets a post-insertion retraction leave a cached "verified" status live.

---

## Peel 8 — R-10: LFM3/Dory fused-LUT relabel residual `207/64` vs oracle `−207/128`, plus the single-lineage veto

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption: *"a fused PTX LUT relabel is a faithful implementation of the CPU forward/oracle — sign
and magnitude are preserved."* On disk, `portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md`:
`:1` "# VERDICT: DEFECT_FOUND"; `:24` table row "Fused PTX relabeled LUT, BF16 basis output | — |
**207/64** | 16/16 modeled outputs differ from the oracle"; `:26` "CPU forward and the oracle return
`−207/128`. The fused lookup yields `+207/128`."; `:21` "Gaussian quantize–decode oddness at midpoint |
10647/2048 | … | 63/64 codes fail complementation"; `:47` "LFM3 has **3/3 qualifying corpus roots** …
**1/3 study lineages** (`vetoed_single_lineage`) … Dory also gives 3 roots and 1 study lineage …
prospective applicability is `inapplicable`." (Hygiene note: the report itself carries `207/64` in the
`:24` table and `+207/128` in the `:26` prose — residual vs output quantities; both are quoted verbatim
here and the discrepancy is flagged for the report's owner.)

**2. Future-Back Inversion.** In the solved future, every decode-fiber release is gated on a relabel test
and a lineage check before any KL gain is cited. The invisible default carried was that *kernel fusion
preserves semantics* and that *corpus-root acceptance implies study validity*.

**3. Recursive Why-peel.**
- **Why 1 (T2):** the fused kernel's relabel/carry path is an *implementation choice* — the release
  dispatch omits the LUT buffer (`:26`), so the relabeled code's centroid is not carried along.
- **Why 2 (T3):** *proven defect* — 16/16 modeled outputs differ from the oracle; the fused residual has
  the opposite sign and different magnitude vs the CPU/oracle value; the Gaussian midpoint breaks
  complementation in 63/64 codes (residual `10647/2048`). Exact arithmetic, no interpretation needed.
- **Why 3 (T3):** *proven provenance obstruction* — 3/3 qualifying corpus roots but only 1/3 study
  lineages triggers `vetoed_single_lineage` for LFM3, and Dory's prospective applicability is
  `inapplicable`; any KL-gain citation resting on these lineages is vetoed by construction.

**4. Stop.** **T3 proven bedrock** (the relabel defect arithmetic and the lineage veto are exact recorded
facts). T4 residue (tagged): whether a *fixed* fused LUT can recover packed parity — open until the
relabel test passes.

**5. Next falsifiable experiment + kill gate.** Re-run the relabel test on the fixed dispatch (LUT buffer
supplied, centroid carried); require 16/16 modeled outputs to match the oracle exactly and complementation
to hold in 64/64 codes. **Kill gate:** any LUT4/deconv release citing LFM3/Dory KL gains without the
lineage veto attached; any packed-parity claim before the relabel test passes; any Gaussian
quantize–decode release with midpoint complementation failures unaddressed.

---

## Peel 9 — R-14: batch-size-dependent logits flip gate answers (`+0.083` → `−0.181`)

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption: *"a frozen model's logit for an identical input is a deterministic function of the input
alone."* On disk, `ASTRA76_SEMCAL_NOISECANCEL_REPORT.md:67` (verified): *"[Order diagnostics](ORDER76.json)
traced both primary answer flips to seed 24043, trials 2 and 3, offset 2889. Reversal moved an identical
input from a batch of 27 prompts to a batch of nine. The observed write-minus-nonbinding margin changed
from +0.083 to −0.181. Both answers became NONE."*

**2. Future-Back Inversion.** In the solved future, every batched evaluation declares its batch shape and
passes a batch-size invariance test before any gate is scored. The invisible default carried was that
*batching is semantics-preserving* for a frozen model.

**3. Recursive Why-peel.**
- **Why 1 (T1):** BF16/SDPA batched matmul reduction order is a *numeric/hardware parameter* — floating-point
  non-associativity makes logits depend on batch composition.
- **Why 2 (T2):** batch shape is an *implementation choice* that leaks into the observed logits; the eval
  harness, not the model, moved the answer.
- **Why 3 (T3):** *measured counterexample* — an identical input changed margin `+0.083 → −0.181` and both
  end-to-end answers flipped to NONE (ORDER76.json, exact seed/trial/offset recorded); ASTRA-77 deliberately
  uses batch-size-invariant CPU replay as its control, confirming the confound is avoidable by construction.

**4. Stop.** **T3 proven bedrock** for "batched BF16 logits are not batch-invariant" (exact recorded
counterexample). **T4 open boundary (tagged):** the size of the effect at 512K context scale and across
kernels/hardware — unmeasured; no metaphysics attached.

**5. Next falsifiable experiment + kill gate.** Add a batch-size invariance test to every batched
BF16/SDPA eval (fixed batch shape, or explicit invariance check across ≥2 batch shapes); report batch shape
as a confounder in any ASTRA-75/76-derived calibration conclusion. **Kill gate:** any gate answer or
calibration claim drawn from a single batch shape without an invariance test; any cross-run comparison that
mixes batch shapes silently.

---

## Peel 10 — C-3: Cayley vs Kautz — mean hops `4.951276` vs `4.941781`, peak load `775.5` vs `1151.5` (and the Door-62 eligibility question)

**1. Observed surprise / naive assumption (verbatim, with provenance).**
Naive assumption: *"the AGL(2,3) Cayley fabric wins on the metrics that matter, and its peak-load advantage
is a topology property."* On disk, `portal_lpi437_brainstorm5/raw/siliconcordat_loom_15.md:26-29`
(verified): Cayley mean hops `4.951276`, mean arc load `711.333`, peak `775.5`; Kautz `4.941781`,
`709.969`, `1151.5` — Cayley is *worse* on mean hops and mean load, *better* on peak load (32.65%) under
equal-split shortest-path routing only; Kautz has 8 reciprocal pairs, Cayley 0; both survive any
single-node deletion at worst-case diameter 7; the 972-node standard Kautz attains degree 3 / diameter 6
without vertex symmetry. Witness export `portal_lpi437_brainstorm5/sources/d_3_6.json` (verified fields):
`construction = "AGL(2,3)"`, `n = 432`, `d = 3`, `D = 6`, `layers = (1,3,9,26,75,173,145)`,
`mean = "2134/431"`, `arc_min = 669`, `arc_max = 747`, `expansion_lower = "24/83"`,
`bisection_lower = 63`, `undirected = false`.

**2. Future-Back Inversion.** In the solved future, the fabric question is settled in a fixed order:
exact BFS replay → declared symmetrization → exact `m/M` → Door-62 eligibility → optimized-routing
peak-load comparison → only then simulator spend. The invisible defaults carried were that *mean hops is
the deciding metric* and that *one routing rule's peak load is a topology invariant*.

**3. Recursive Why-peel.**
- **Why 1 (T1):** one witness export, one equal-split routing rule, one traffic model — sample parameters.
- **Why 2 (T2):** the routing rule and the (undeclared) symmetrization of the *directed* Cayley graph are
  implementation choices; Door 62's criterion applies to symmetric operators only.
- **Why 3 (T3):** Door 62's exact spectral criterion — disagreement radii `1/(1+s)` (critical damping) vs
  `(1−s²)/(1+s²)` (optimized diffusion) with `s = √(m/M)`; inertia has the smaller radius **iff
  `m/M < 3−2√2`** (`DOOR62_OBSERVER_FLOCK_REPORT.md:52-58`) — proves the dynamics winner is decided by the
  declared operator's spectrum, not by vertex count or mean hops; and the measured table itself proves mean
  hops and peak load can rank two graphs in *opposite* orders.

**4. Stop.** **T3 proven bedrock** for the spectral criterion and for "mean hops ≠ fabric win"
(**FALSE_BEDROCK** as a general inference). **T4 open boundary (tagged, zero metaphysics):** whether the
432-node AGL(2,3) fabric actually beats matched Kautz/torus/RRG/336-VSD under optimized routing and skewed
MoE traces at matched hardware budget — no simulator run or hardware measurement exists; `loom#15` itself
states `336→432` is "not measured throughput".

**5. Next falsifiable experiment + kill gate.** (i) Exact BFS replay of `d_3_6.json` (must reproduce
`(1,3,9,26,75,173,145)`, `2134/431`, `24/83`, `63`, `669`, `747`). (ii) Declare the symmetrization
(symmetrized adjacency or bipartite double cover) and compute exact `λ₂/λ_max`; apply `m/M < 3−2√2`.
(iii) Compare 432 Cayley vs 432 generalized Kautz (`x → (−3x−i) mod 432`) vs 432 torus vs 432 directed
3-regular random vs 336 VSD under **optimized load-balanced routing** and skewed expert traces, keeping the
972-node standard Kautz in the table. **Kill gate:** BFS mismatch kills the export; `m/M ≥ 3−2√2` kills any
inertia-beats-diffusion claim on that graph; peak-load advantage collapsing below 10% under optimized
routing, or any p99 latency regression, kills promotion; any application-speedup claim from the `336→432`
vertex-count improvement (`28.57%`) is killed outright.

---

## Summary table — bedrock tags

| Peel | Item | Stop tag | False-bedrock claim killed |
|---|---|---|---|
| 1 | HA-1 local status | **T3** (Certificate β) | "better local features fix graph memory" |
| 2 | HA-2 one threshold | **T3** (1/4<1/2<3/4 witness) | "one threshold admits + arbitrates" |
| 3 | HA-3 wiring freedom | **T3** (`T\L`, fixed-bus, 4-world ≤1/4); T4 residue tagged | "topology alone wins" / "marginal rank finds it" |
| 4 | HA-4 mean hops | **T3** (Door-62 `m/M<3−2√2`); T4 residue tagged | "mean hops/node count = fabric win" |
| 5 | HA-5 subtraction/observer | **T3** (risk identity `C≠S` + measured falsifications); T4 residue tagged | "subtraction cancels noise" / "prior beats blind adapter" / "universal damping winner" |
| 6 | R-4 `G8` scale | **T3** (machine-verified exact scale relations) | "shipped verifiers agree on `G8`"; m64 `G8` = **2×** standard (4× in `‖G8‖²`); standard sharp bound **8/81** already proved by m64's Banach argument rescaled |
| 7 | R-7 closure hash | **T3** (hash scope excludes conflicts; query-time recompute) | "stored hash keys adjudication context" |
| 8 | R-10 fused LUT | **T3** (16/16 differ; lineage veto) | "fusion preserves semantics" / "corpus roots imply validity" |
| 9 | R-14 batch flip | **T3** (recorded `+0.083→−0.181` flip); T4 residue tagged | "frozen logits are batch-invariant" |
| 10 | C-3 Cayley/Kautz | **T3** (spectral criterion + opposite rankings); T4 residue tagged | "Cayley wins on mean hops" / "peak load is a topology property" |

*End of SOP-27 Why-Peel, Savant Sweep #12. All peels stop cleanly at T3 proven bedrock or explicitly
tagged T4 open boundaries; no peel asserts unproved conjecture as fact.*
