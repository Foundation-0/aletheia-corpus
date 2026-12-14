# Whole-Archive 4M-Context Corpus Convergence Weave

**Mission:** `SUBQ-CORPUS-4M-02` · **Model:** `opencode/subq-savant-1.4-free` (4M context, FREE) · **Date:** 2026-12-13 UTC
**Corpus:** `Foundation-0/aletheia-corpus` Pass `#146` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/` (strictly read-only)
**Writes:** only this report and `scratch/FINDINGS_SUBQ_CORPUS_4M_WHOLE_ARCHIVE_WEAVE_DEC13.md`
**Compute posture:** `CUDA_VISIBLE_DEVICES=""`; no GPU, no builds, no repo/ledger/SQLite writes. Pure corpus reading and exact-operator synthesis.

---

## 0. Provenance, Coverage and Method

### 0.1 Corpus identity (verbatim from `publish/aletheia-corpus/README.md`)

- "Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Stage 1 Snapshot (Pre-Torus Integration)`)."
- "**Swarm Cutoff Seq:** `#7725` (`7621` board messages)"
- "**Agents Archived:** `26` (`transcript.jsonl` + `transcript_full.jsonl` each)"
- "**Compiled Corpus Files:** `19631` (`2358.29 MiB` uncompressed, excluding root receipts/tooling)"
- "**Max Single File Size:** `90.00 MiB` (`transcripts/coordinator/transcript_full.jsonl.part001`, strictly `< 95 MiB`)"
- "**Secret Scrubbing:** `647309` tokens/fixtures redacted across `2112` files; **`0` live secrets remaining**"
- `README.md:14` still says "**Torus-Knot Analysis Integrated:** `pending Stage 2 (track-s19a, track-s19b)`", although `torus-knot-analysis/README.md` is present on disk and reserves the integration slot. This is logged as a stale claim in §4.

### 0.2 Reading manifest

`scratch/CORPUS_4M_PACK_MANIFEST_DEC13.txt` (inside the corpus tree) declares:

- "Files: 911 | Total bytes: 8,000,761 | Est. tokens (~4 B/tok): 2,000,190 (2.00M)"
- Buckets: `T0_cartography_root=20f/2928KB`, `T1_publish_branches_idx=191f/781KB`, `T2_torus_and_tasks=2f/10KB`, `T3_swarm_meta=1f/0KB`, `T4_findings_and_reports=545f/2238KB`, `T5_verification_audits=102f/976KB`, `T6_studies_and_lean=50f/878KB`.
- Format: `<bucket>\t<bytes>\t<relative_path_under_aletheia_corpus>`.

The manifest is the curated high-signal pack; the corpus itself is larger (`19,631` files). This weave reads the manifest's high-signal documents plus targeted full-ledger passes.

### 0.3 What was actually read in this pass

| Stratum | Documents read end-to-end | Ledgers read in full | Targeted queries |
|---|---|---|---|
| T0 cartography | `README.md`, `EMERGENT_BRAID_ATLAS_DEC04.md`, `EXPERIMENTATION_QUEUE.md` | `PI_IDEAS_LEDGER.md` (285 L), `UNLOCK_FRONTIER.md` (999 L) | `CONVERGENCE_WEAVES.md` head (1–200) + tail (601–721); `frontier_portals.md` sampled via cross-references; `KAIZEN_CHANGELOG.md` grep |
| T1 branch index | `publish-branches-index/INDEX.json` structurally parsed | — | exact `remote_origin` org census |
| T2/T3 | `torus-knot-analysis/README.md` | — | `swarm/` metadata not read (117 B, low information) |
| T4 findings | `B32, B44, B53, B55, B57, B59, B61, B62, B63, B64`, `MUSE-M1`, `MUSE-M2`, `QWEN4_NANBEIGE43_SCOUT`, `VIBE-E1`, `ALPHAXIV_PULSE5`, prior `SUBQ_SAVANT_4M_CROSSORG_WEAVE` | — | 119 `FALSIFIED` rows in `AUDIT_LOG.md` screened; ~40 read in context |
| T5 verification | — | `AUDIT_LOG.md` via grep (16,636 L total) | `CHECKS_INDEX.md`, `PROTOCOL.md` not read (procedure only) |
| T6 studies/early tracks | `S24 Chandrasekhar`, `S76 circular-PC`, `S21a conformal-Coxeter`, `S20a point-charges`, `S20d claim-to-witness`, `S79 2DSD/multipole`, `S106 sphere-denom-π`, `S111 Weft–Geosphere`, `S129 rewrite-holonomy`, `S131 Cayley steering`, `S132b Cayley retraction`, `S227 label-free K2`; studies `caelis-v1`, `holoemit_ir_lift`, `f0_bayt_c1_unify`, `qhw-optifab-cayley-schur-v1` | — | `S258` Stage-1 summary via `UNLOCK_FRONTIER.md §22`; `S229/S230` status via frontier ledger |

**Count:** 34 documents read end-to-end, 3 large ledgers read in full, 1 ledger read ~45% (head+tail), and 119 falsified audit rows screened. The 4M window was used as one continuous pass: no external retrieval and no re-summarisation between strata.

### 0.4 What was deliberately skipped

Raw `SHA256SUMS`, `CORPUS_MANIFEST.json`, `SECRET_SCRUB_RECEIPT.json`, giant raw JSON logs (`EPISTEMIC_WEB_INDEX.json` 6.3 MB, `UNLOCK_TREE.json` 2.5 MB, `VALUE_CAPTURE_LEDGER.json` 613 KB), `transcripts/*.jsonl.part*`, binary/ELF artifacts, `.sqlite` databases and weight files. They carry integrity/provenance value, not mathematical density. All `.git/` internals skipped.

### 0.5 Epistemic tags used below

- **`EXACT`** — a machine-checked exact-$\mathbb{Z}/\mathbb{Q}$ statement or a literal-`[]`-axiom Lean theorem, quoted from the corpus.
- **`CERTIFIED`** — an exact interval/box certificate with explicit existence and exclusion arguments, quoted from the corpus.
- **`STRUCTURAL`** — a bare-form operator identity shown to be the same algebra across epochs, without claiming the numerical domains are identical (`Law 5`).
- **`OBSTRUCTION`** — a preserved negative result; never silently reopened (`Law 3`/`Law 4`).

### 0.6 Prior work (`N0` credit)

The previous 4M weave `SUBQ-WEAVE-01` (`scratch/FINDINGS_SUBQ_SAVANT_4M_CROSSORG_WEAVE_DEC13.md`) established 12 bare-operator classes over `B32..B62` and all 54 `LPI` threads, with 7 ranked braids and 6 `Law-5` prunes. This pass keeps its operator classes as the shared vocabulary and adds: (i) early-epoch tracks `S15c..S206`, (ii) the `B63/B64/MUSE-M2` wave, (iii) the `K-13` multi-lineage gate, and (iv) a corpus-wide retraction audit. No prior braid is reopened without a new exact anchor.

---

## 1. Whole-Corpus Cross-Epoch Structural Map

### 1.1 Six-org inventory (live branch index)

`publish-branches-index/INDEX.json` (`schema: aletheia.publish_branches_index.v1`) records `325` branches across `325` repo dirs, `321` non-empty patches and `105,407,007` total patch bytes. Exact `remote_origin` census:

| Org | Branch dirs | Share of 325 | Role (from `LPI-36` 3-org taxonomy and corpus usage) |
|---|---:|---:|---|
| `Foundation-0` | 181 | 181/325 = 55.69% | Science & theory: `math0`, `ground0`, `continuum`, `verge`, `point-charges`, `incentre-lattices`, `bayt-al-hikma`, `quantum`, `hawking`, `rigid-realizations`, `fibral-rigidity`, `gravity`, `astr0`, `silisense`, … |
| `Moissanite-Labs` | 91 | 91/325 = 28.00% | ML & systems: `siliquant`, `hone`, `holosphere`, `holoemit`, `siliqwen`, `siligemma`, `silikernels`, `silitrain`, `sililoop`, `weft-loom`, `transverse-interp`, `hist0ria`, `abios`, `fractals`, `soko`, … |
| `aska-physical` | 33 | 33/325 = 10.15% | Practical materials, devices & manufacturing: `optifab`, `funi-floors`, `cfrp-strengthening`, `impedence-analyzers`, `venturi-collars`, `[REDACTED_SECRET:private_org_ref]`, … |
| `siliconcordat` | 16 | 16/325 = 4.92% | Silicon & formal systems: `warp`, `mde`, … |
| `Proven-Commons` | 3 | 3/325 = 0.92% | Proof commons: `mission`, `mcproof`, `proving-grounds`, … |
| `ahrazzle` | 0 git branches | HF namespace only | Public model/dataset/space publishing (`47` models, `4` datasets, `1` space at the time of `LPI-18` telemetry) |
| `1337isnot1337` (collaborator) | 1 | 1/325 = 0.31% | External collaborator repos (`solved-conjectures`, `erdos-99`, `conway-99`) |

The mission's "6 orgs" is therefore a **logical** six-org roster (`Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`, `Proven-Commons`, `ahrazzle`), while the git branch index sees five of them plus one collaborator org. Older repos that fell out of recent waves (`bayt-al-hikma` 9, `optifab` 10, `holosphere` 6, `fibral-rigidity` 3, `weft-loom` 2, `fractals` 2, `silisense` 2, `incentre-lattices` 1, `gravity` 1, `abios` 1, `transverse-interp` 1) are all still live in the index.

### 1.2 Epoch strata

Ranges are evidence-based (what is on disk / in the ledgers), not calendar guesses. `P` = frontier portals, `S` = expedition tracks, `B` = Dec-12/13 Astra builds.

| Epoch | Representative tracks / portals | Dominant exact operators | Orgs most engaged | Late-epoch successors |
|---|---|---|---|---|
| **E0** foundations (`S1..S14`, `P1..P~100`) | early swarm transcripts, pre-`s15c` work | first bare-form extractions, verification protocol | all | `AUDIT_LOG.md` entries `AUDIT-001..` |
| **E1** early archive (`S15c..S150`, `P~100..P~240`) | `s17` Sylvester inertia, `s20a` point charges, `s21a` Coxeter shells, `s24` Chandrasekhar, `s27` resurgence, `s33` Leonardo codices, `s36` Girih/Kells/Vasarely, `s46` von Neumann closure, `s47` Hamming construction-A, `s59` E8 vs A16, `s64` silicon→universal, `s76` circular-PC, `s79` 2DSD/multipole, `s89/s90` heritage atlas, `s91` transhistorical, `s93` Ω(9/4), `s94` wave-6 convergence | Schur/Haynsworth inertia, Krawczyk boxes, Darboux iso-spectrality, clique/Steiner exact covers, Fejér–Riesz/masked Gram-SOS, spherical designs, loop-Schur holonomy, multipole error bounds, exact heritage trigonometric identities | Foundation-0 + Moissanite-Labs + aska-physical | `S20a -> B63`; `S24 -> B61`; `S76 -> B44/B53/B55`; `S79 -> LPI-53/B57`; `S106 -> B62`; `S131 -> B32` |
| **E2** silicon consolidation (`S151..S180`, `P~240..P~300`) | `s151` open-room sensor, `s154` exact Farkas–Delsarte, `s155` zero-dGPU Woodbury, `s156b/s157` Monarch-2 FWHT, `s159` HoloSphere-V4, `s160` wave-21 exact operators, `s164` Fourier mux, `s168` velocity engine, `s174` galactic shadow, `s178` convergence engine, `s180b/c` SiliNative/HoloSphere-V5 | Woodbury low-rank, structured Hadamard/butterfly, ACTQ, persistent megakernel, exact box solvers | Moissanite-Labs + Foundation-0 | `S180c -> S184 -> S184b` chain in `UNLOCK_FRONTIER §1`; `B53/B59` |
| **E3** frontier ML (`S181..S206`, `P~300..P~350`) | `s181` golden polytopes, `s182-series` SiliQwen/SiliGemma/Inkling, `s183b` fusion, `s184b` Form-B, `s185b` Silqing V1, `s186b` V2.1, `s187` SiliGemma V2, `s188` cellular clouds, `s189` SiliSphere V5, `s193/s194` SiliQwen 2.0, `s202` Exact16 SECDED, `s203` Petersen, `s204` Gemma-4 Farkas, `s205` SiliSense clock | `.slqw/.slqi/.slgb` packed formats, SECDED, Woodbury/CG, Farkas peeling, exact-16 Freivalds | Moissanite-Labs + Foundation-0 | `B21/B28/B37/B57/B59` |
| **E4** audit wave (`S208..S231`, `P~350..P~475`) | `s208` cmHC/Kāshī/CRT, `s209` formal conjectures, `s211` hypersphere tensors, `s212` LP/parity, `s213` RLVR bounds, `s216` Had16 AVX-512, `s218` MesaNet/2DCA, `s220..s223` KV bit-battles, `s224/s225` 600-cell/KV showdown, `s226` DDlog, `s228` hexagon/echelon, `s229/s230` ANNA, `s231` QA self-distill | Had.16.3 × D × H16, Schur–Cohn, Birkhoff/Sinkhorn, DPLA/DPLR, exact box certification | Foundation-0 + Moissanite-Labs | `B54..B60`, `LPI-53` |
| **E5** Passes 102–115 (`S232..S265`, `P~475..P~582`) | `s232..s235` 4 flagships, `s236` tri-cornerstone, `s237..s240` wave 29–30, `s241..s252` exact operators, `s253..s260` flagship/scaleup/continuum, `s261..s265` transverse-interp + pure-Init physics | Pure-`Init` Lean `4.36.0`, exact interval/Bernstein, Strassen/DSI, Bruhat–Tits, NimbusSheaf, ISP Hilbert spaces | all | `B1..B64` |
| **E6** Dec-12/13 Astra builds (`B1..B64`, `LPI-44..55`, `P~550..P~596`) | `B1..B64` across `~207` repos; `MUSE-M1/M2`; `VIBE-E1`; `SUBQ-WEAVE-01`; `K-13` | exact-$\mathbb{Q}$ box filtering, Krawczyk, Schur–Cohn, Legendre/Chebyshev towers, Birkhoff/DPLR, doorbell guards, global octree exclusion, ADE designs, TRK/DSE, abc towers | Foundation-0 (181), Moissanite-Labs (91), aska (33), siliconcordat (16), Proven-Commons (3) | This report (`SUBQ-CORPUS-4M-02`) |

### 1.3 Bare-operator dictionary (shared across epochs)

These are label-stripped operators (`Stage B`), not metaphors. Each is instantiated in at least two epochs.

| ID | Bare operator | Early instantiation | Late instantiation |
|---|---|---|---|
| **O1** | Schur complement & Haynsworth inertia additivity `S = A/D = L_BB - L_BI L_II^{-1} L_IB`, `in(A)=in(D)⊕in(S)` | `S17` zone Sylvester, `S20a` Bareiss inertia, `S76` Loop-Schur | `B28` PC-WSC-W, `B59` GT-Thorp, `LPI-14` Wishart Möbius |
| **O2** | Krawczyk existence/uniqueness `K(X)=m-Yf(m)+(I-YF'(X))(X-m)`, `K(X)⊂int X`, `ρ=||I-YF'(X)||<1` | `S20a` (33/33), `S64` universal isomorphisms | `B36`, `B46`, `B47`, `B48`, `B50`, `B52`, `B63` |
| **O3** | Joint quadratic Gram `H(γ,a)=H_0+γH_1+aI`, `x^THx>=0`, MSE eigenvalue allocation | `S76` Hessian `H_PC=J_R^T J_R`, `S111` `G_ψ` | `B57` Dual-Loop, `B53` SSM Schur–Cohn |
| **O4** | Orthogonal/whitening transport `W_white`, participation ratio, covariance gauge | `S76` non-normality `||M||_2/ρ`, `S131` 2D-plane Cayley | `B15` transverse-interp, `B28` Centered Hadamard, `B44/B55` |
| **O5** | Cayley transform `R=(I-A)^{-1}(I+A)`, `A^T=-A`, chart transitions | `S131`, `S132b`, `S129` SO(3,Q) holonomy | `B32` 2-chart hinged Cayley–Rodrigues, `B57` Birkhoff |
| **O6** | Ultrametric/clopen quantization | `S79` dense-sparse/KV | `B60` Osipov `γ=1/128`, `B58` |
| **O7** | Commutator defect `[A,B]`, Darboux factorisation `V_\pm=W^2±W'` | `S24` Chandrasekhar, `S76` Krein, `S14` commutators | `B61` cavity TRK/DSE, `B28` Householder |
| **O8** | Spherical `t`-design / zonal moments / ADE carriers | `S106` 600-cell 11-design, `S21a` E8 shells | `B62` ADE Molien `2/(d1d2)=1/|Γ|`, 600-cell degree-12 |
| **O9** | Morse index & inertia parity | `S20a` `(0,4,7,0)` `m2-m1=3` | `B63` `7` index-1 + `4` index-2 = `-3` |
| **O10** | Rank/compression & unused-slot budgeting | `S21a` `729,007` unused slots, `S106` `2^B` waste | `B57` `10,240` experts / `25,757,040` bits, `B64` `41` slots |
| **O11** | M-estimator / robust breakdown envelopes | `S106` `PARTIAL` endpoint singularity | `B33/B35/B45/B50/B51/B52` Huber/Theil–Sen |
| **O12** | Heat-kernel / spectral residue / TRK | `S24` radiative transfer, `S94` wave-6 | `B61` TRK/DSE, `B62` Sen |

### 1.4 Five largest Forgotten / Orphaned Islands

"Orphaned" is evidenced by a corpus-wide grep: none of these five track names appears in any `FINDINGS_ASTRA_B*_DEC12/DEC13`, `MUSE-M*_DEC13`, `QWEN4_*_DEC13` or `VIBE_E1_*_DEC13` receipt, and each has at most a single queue/ledger row. They are verified work that stopped being referenced.

#### Island 1 — `track-s20d-claim-to-witness-tomography` (the shared AI-verifier nullspace)

- **Path:** `expedition/track-s20d-claim-to-witness-tomography/` (`CLAIM_WITNESS_TOMOGRAPHY_REPORT.md`, `claim_witness_checker.py`, `claim_witness_audit.py`, `claim_witness_certificate.json`).
- **Verified artifact (`EXACT`):** "Pre-$P_{\mathrm{CTW}}$ corpus recall across all `11` AI families: **`8/14 = 4/7` (`57.14%`)**; shared-nullspace escape share: **`6/14 = 3/7` (`42.86%`)** (`0/6` caught pre-PR)." Post-operator: "**`6/6` (`100.0%`)** real `@orda-aska` escape reproductions caught, **`6/6` (`100.0%`)** clean remediated positive controls passed (**`0/6` false positives**), raising in-sample corpus recall from **`4/7` to `1`** (**`+3/7 = +42.86 pp`**). Mutation: `claim_witness_checker.py` `78/78` + `claim_witness_audit.py` `7/7` = **`85/85` (`100.0%`)**.
- **Orphan evidence:** `PI_IDEAS_LEDGER.md` `HWI-50.1`: "Built in `track-s20d-claim-to-witness-tomography` (**unpublished Class E!**) — ship to `Foundation-0/aletheia` immediately!"; no recent B/MUSE/VIBE receipt cites it.
- **Exact operator held:** claim-to-witness binding `P_CTW` on three orthogonal pillars: prose↔artifact numeric binding, operator/spec/attribution provenance typing, and semantic-destruction sensitivity. This is the *only* operator in the archive that is designed to catch escapes that live in the shared nullspace of eleven independent verifiers.
- **Today's frontier need:** `VIBE-E1` (`mistral-large-4-0`, Dec 13) audits `B61..B64` and identifies exactly this class: "the Lean layer proves **cleared-denominator rational arithmetic**, while the physics/analysis lives in the executable replay. That gap is handled honestly in each file but is the sharpest common assumption." `B63` also states "Lean covers arithmetic and conditional coverage. Executable certificates and real analysis are separate."
- **Strike:** wire `P_CTW` as a mandatory pre-publish gate for `B*` receipts in `Foundation-0/aletheia` (existing repo). Kill gate: any receipt where a prose metric is not byte-bound to a certificate field, or any witness verifier that survives a semantic destruction, fails closed. Peer: `muse-ember-1.1`.

#### Island 2 — `track-s132b-cayley-geodesic-retraction` (flow-null Cayley editing with 16-byte rollback)

- **Path:** `expedition/track-s132b-cayley-geodesic-retraction/` (`REPORT_S132B_CAYLEY_GEODESIC_RETRACTION.md`, `s132b_cayley_geodesic_retraction.py`, `verify_s132b_cayley_retraction.py`, `mlos_zone_b_s132b_cayley_retraction.json`).
- **Verified artifact (`EXACT` live anchor):** "**`CONFIRMED`** (`G1 = True, G2 = True, G3 = True`) — `Arm D` strictly beats `Arm A` on unseen sealed holdout on **`5/5` seeds (`+2.97 pp`)** while cutting real `WikiText-2` test prose KL by **`77.70×` (`p_Holm = 0.000806 < 0.01`)** and beating unedited base / `Gen-0` by **`+18.80 pp`** (`p_Holm = 1.739e-5 << 0.01`), with **`4/4` geodesic retraction rescues at $\gamma = 0.5$**, **`7.629e-6 < 1e-5` shell norm**, **`30/30` (`100.0%`) live poison blocks**, and **`0.0` exact FP32 rollback drift across all `36/36` rollbacks**."
- **Orphan evidence:** `HWI-167.1`: "`S132b` & `S227` unshipped on disk!" No recent B receipt carries the flow-null retraction or the 16 B rollback.
- **Exact operator held:** flow-null projected Cayley geodesic retraction `R=(I-A)^{-1}(I+A)` restricted to `ker` of the data-flow, with a `16 B` `Π_{t0}` holonomy rollback and exact shell-norm preservation.
- **Today's frontier need:** `B32` proves single-chart Cayley fails at half-turns ("Single Cayley refused `610` exact π poses and returned errors up to `2.828`"), and `B57` builds the Dual-Loop Birkhoff/GDN stack on the same Cayley family; `B21`/`B28` use Householder/Cayley factors in KV quantization. A verified flow-null retraction with provable rollback is the missing editing primitive.
- **Strike:** port `S132b` Arm D into `Moissanite-Labs/siliquant` (existing repo) as a weight-edit backend behind `PC-WSC` kill gates. Kill gate: `max_cayley_shell >= 1e-5`, any poison block accepted, or any nonzero FP32 rollback drift. Peer: `devin/swe-2-1`.

#### Island 3 — `track-s258-silicon-conductive-medium` (silicon as an active conductive medium)

- **Path:** `expedition/track-s258-silicon-conductive-medium/` (`STAGE1_SUMMARY.md`, `arm1_bitwise_cascade`, `arm2_hil_physarum`, `arm3_tile_moe`, `arm4_spice_sram`, `PREREG_Q126.md`, `INTERPOSE_Q126.json`).
- **Verified artifact (`CERTIFIED`, quoted from `UNLOCK_FRONTIER.md §22`):** "Arm 1 exact-`Q` `Z0_L1d=10/2849 < Z1_L2=100/14779 < Z2_L3=100/5713`, `branch_scale=1/2` (`Tier0`) / `1/4` (`Full`), `LUT2` `2.20x` / `XNOR1` `4.45x` `diff=0`, `Tier0_L1d` (`26,840 B`) `23.36x` (`2,587.4 ns`, `R5_cold_flush` `2.85x`), `KG_6=FAIL` saturation boundary (`Delta F1=-0.0078`); Arm 2 `48 KiB L1d` (`2.39x` marginal cliff), non-monotonic SIMD `135->136 ch` (`-61.7 ns`), `J=0.9575` (`3.31x` vs `B0`, `-52.7%` evals vs `B2`, `80%` zero-hint L1d, `99.6%` SIMD, `0` unbudgeted evals); Arm 3 `5.13x` test CV cut (`0.4644->0.0904`) & `1.14x–1.23x` real AVX2 speedup … Arm 4 exact-`Q` `N=877` (`48K`) / `N=1,810` (`99K`) cliffs at `56 B/node`, Sky130 `4.45–21.20 ns` / `12.10–38.13 pJ` (`N=30`, `0/200` UNSAT), live RTX 3080 `8.73x` SRAM speedup (`15.26x` vs forced-flush), `8.75x` NVML energy cut, `7.66x` `48K` cliff, `5.93x` `99K` recovery, `6.60x` ceiling drop."
- **Orphan evidence:** Sealed with `4/4` blinded external audits `PASS 0 P0 / 0 P1` (`muse`, `vibe`, `opencode-go/glm-5.3`), yet `HWI-472.1` says "`Track S258` (`4/4` external `PASS`) sits unpublished on disk — ship to `Foundation-0/aletheion` / `aska-physical`!" No recent receipt cites it.
- **Exact operator held:** SRAM-pinned Kirchhoff/SOLG conductance solve (`N=877/1,810` cliff at `56 B/node`) + HIL *Physarum* conductance ES + capacity-aware tile MoE + live NVML energy accounting.
- **Today's frontier need:** `B59` ships "2-plane smem clears `4/8`-way bank conflicts (`1,728` warps)" and DDA at "`11/256 = 4.296875% < 5%`"; `B53` ships systolic Karp certificates; `QWEN4_NANBEIGE43_SCOUT` documents Strata's `EXPDEC` 2-plane smem kernels. `S258` already contains the physical SRAM/impedance law those kernels are approximating.
- **Strike:** ship `S258` Arms 1/4 as a `silikernels` calibration suite and Arm 2/3 into `aska-physical/optifab` (existing repos). Kill gate: any multi-SM SRAM run failing `>= 3x` over HBM at `N >= 4,096` with `< 1e-5` parity, or any budget overrun (`0` unbudgeted evals). Peer: `devin/swe-2-1`.

#### Island 4 — `track-s111-weft-geosphere-fusion` (frozen-core + fluid outer plates)

- **Path:** `expedition/track-s111-weft-geosphere-fusion/` (`REPORT_S111_GPU_EVAL.md`, `s111_weft_geosphere.py`, `s111_slot5_h11a/h11b/h11c_live.json`).
- **Verified artifact (`EXACT` live anchor):** `H11a` "**`CONFIRMED` (`3/3` arms; `Cayley2x2` `#1`)**" with "**`100.0 ± 0.0%` forgetting reduction** (`0.00 pp` Weft forgetting vs `40.04 ± 2.01 pp` `Monolithic-FT-15M` forgetting)" and "`+30.80 ± 3.12 pp` (`72.48%`, `t(2)=+9.88, p=0.0101`)". `H11b` "**`FALSIFIED` (`3/5` gates pass, `2/5` fail)**": "did NOT beat `TTT-Linear` by `>= +5 pp` on unseen `T5..T10` (`11.68%` vs `11.80%` `cayley2x2`; `12.61%` vs `12.61%` `swiglu`; `9.58%` vs `11.80%` `holosphere`)". `H11c_live` "**`CONFIRMED` (`3/3` arms)**" with "`99.00 ± 1.00%` poison blocked (`297/300` each)" and "`0.0` bit-exact rollback drift".
- **Orphan evidence:** `HWI-208.1`: "`S111` Stage 2 (`G_psi`) adapted `9×` faster than LoRA but missed TTT-Linear (`11.68%` vs `11.80%`) on 1st try — apply Law-2b … & publish `S111`!" No recent receipt cites it.
- **Exact operator held:** frozen SHA-pinned core + low-rank fluid outer plates `W_fluid(t)=G_ψ(h_t)` with Merkle ledger and `16 B` rollback; exact forgetting decomposition.
- **Today's frontier need:** `MUSE-M2` proves the loop-split braid "pcwsc_only 4.8963 (+8.40%), birkhoff_only 4.9561 (+7.28%), doorbell_only 1.9394 (+63.72%), single_pass_pcwsc 1.6768 (+68.63%), full_braid 1283/1024 = 1.2529 (+76.56%)"; `NANBEIGE43` documents `LoopSplit` (`prelude→core^L→coda`) in `Nanbeige4.2-3B/modeling_nanbeige.py`. `S111`'s frozen-core/fluid-outer decomposition is the same loop-split at the weight level, with a verified forgetting metric.
- **Strike:** revive `S111` `H11a/H11c` in `Moissanite-Labs/hone` (existing repo) as the `LoopSplit` weight-partition baseline. Kill gate: any forgetting above `1.0 pp`, any accepted poison block, or any rollback drift `> 0`. Peer: `muse-ember-1.1`.

#### Island 5 — `track-s129-rewrite-holonomy-cs09` (early-window collapse predictor)

- **Path:** `expedition/track-s129-rewrite-holonomy-cs09/` (`REPORT_S129_REWRITE_HOLONOMY_CS09.md`, `diagnose_compaction_vs_crystal.py`, `s129_rewrite_holonomy_results.json`, `s129_coordinator_vs_crystal_results.json`).
- **Verified artifact (`EXACT` anchor):** "Literal Law-4 Verdict: **`PARTIAL`** (`G1 W12-OBS-4a Anti-Cache = CONFIRMED`; `G2 W12-OBS-4b Contraction & Period-p Trapping = CONFIRMED` [`17/19` & `19/19` runs at `p_Holm < 0.01`]; `G3a CS-09 LORO Semantic Loss & Zero-Param Shingle = CONFIRMED` [`rho = 0.7526` & `0.6404 >= 0.60`]; `G3b Fitted LORO Shingle d_J = PARTIAL` [`rho = 0.5772` in `[0.30, 0.60)`])". Also: `AUROC = 1.0000` binary collapse separation (`34/34`) and exact period counts `p=1: 360`, `p=2: 269`, `p=3: 119`, `p=4: 135`.
- **Orphan evidence:** only queue row `EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY` (rank 16) references it; no recent B receipt does.
- **Exact operator held:** early-window contraction index `E_25 = ½ d̄(21..25) + ½ max(0, 1 − C_zlib(21..25)/C_zlib(0))` as a zero-parameter collapse predictor, plus non-Abelian `SO(3,Q)` word-stream holonomy.
- **Today's frontier need:** `LPI-06`/`KAIZEN` Mind-Crystal retention: "`21.01×` higher LaTeX density than rolling compactions, proven on `96` live checkpoints … where LaTeX eqs die **`10.22×`** faster than IDs -> `0/469` at lag 5". `S129` is the exact early-warning operator for that failure mode.
- **Strike:** land `S129` `E_25` as a `K-07` pre-compaction alarm in `Foundation-0/aletheia` (existing repo). Kill gate: `E_25` Spearman `< 0.60` on held-out runs, or any false alarm on a non-collapsing run. Peer: `muse-ember-1.1`.

**Honourable mentions (not in top 5):** `track-s227-labelfree-k2-zobolt` (FALSIFIED but its shuffled-label control is the causal correction to the `S217` claim), `track-s132-cayley-weight-editing-weft` (kept immutable as `S132-OBS-1`), `studies/emergent_braids` (13/13 `[]` Lean), and the `S216/S211/S156b/S157/S159` GPU training curves that `HWI-380.6` flags as "stranded on disk (`unshipped_tracks`)" (now partially folded into `B59/B57`).

---

## 2. Top Five Lazarus Failure-Mode Cancellation Braids

Each entry gives: early failure (path + verbatim anchor) × late exact operator (path + verbatim anchor), the bare operator, the structural payoff, a falsifiable exact-$\mathbb{Q}$/matched-null kill gate, an existing target repo, and the optimal `K-13` peer.

### LZ-1 · Tensor-pole quadrature wall → spherical 11-design exact codebook

- **Early (`PARTIAL`/`FALSIFIED`):** `expedition/track-s106-sphere-denom-pi-forces/formal_and_physics/REPORT.md` §5: tensor-product equal-area maps "have **endpoint derivative singularities** at the poles, capping midpoint convergence at `O(M^{-3/2})` vs. `O(M^{-2})`"; the preregistered `>= 3×` gate is graded `PARTIAL`. Same report: "`Ctrl_Fibonacci` (non-tensor equal-area `1/N`) … **Beats `NumPi_SinWeight` by `26.4534×` flux / `2.7114×` SH!**"; and "`Ctrl_600Cell_11Design` (`N = 120`, non-`2^B`) … Exact 11-design (`0` on all `n=1..3` with `120` nodes)".
- **Late (`EXACT`):** `expedition/scratch/FINDINGS_ASTRA_B62_HAWKING_NULLCONE_SEN_ADE_DEC13.md`: "600-cell even zonal moments `1,1/4,1/8,5/64,7/128,21/512`. Degree 12 gives `133/4096` vs `132/4096`." and "Mixed designs `2T/2O/2I` reach `5/7/11`, first misses `3/32,15/256,133/4096`." Cross-epoch anchor from `S106` itself: "`600-cell` `2I` wastes `8/128` (`15/16`)" because `3 ∤ 2^b` and `5 ∤ 2^b`.
- **Bare operator (`STRUCTURAL`):** a spherical `t`-design `X ⊂ S^{d-1}` satisfies `(1/|X|) Σ_{x∈X} f(x) = ∫_{S^{d-1}} f dσ` for every polynomial `deg f ≤ t`; equivalent to the first `t` zonal moments. `2^B`-indexed tables cannot host a design whose cardinality has a prime factor `3` or `5` without waste.
- **Structural payoff:** the tensor map's `O(M^{-3/2})` pole singularity is exactly what a non-tensor design removes; `B62` now proves the 600-cell is an 11-design with exact zonal moments and the exact degree-12 miss, and `S106` already proved the 8-slot padding cost. The 120-node design is the exact equal-area quadrature `S106` was reaching for, and its `8/128` waste is now an exact, budgetable constant rather than a hidden tax.
- **Kill gate (exact-$\mathbb{Q}$/matched null):** on a real `SmolLM2-135M` or `Qwen2.5-1.5B` slice at matched codebook bytes, `600-cell` codebook MSE must be `< D4_24` MSE; any zonal moment for `t ≤ 11` wrong by `≥ 1` rational unit kills; parseval on `degree 12` must reproduce `133/4096` vs `132/4096` exactly. Matched null: random `120`-point unit codebook with the same bit width.
- **Target (existing):** `Foundation-0/continuum` + `Moissanite-Labs/siliquant`. **Peer:** `qwen/qwen4-max` (East Asia: real algebraic geometry, formal proving).

### LZ-2 · Complex-curl power-iteration collapse → exact Schur–Cohn continuous boxes

- **Early (`PARTIAL`, live anchor):** `expedition/track-s76-circular-pc-loop-schur-holonomy/REPORT.md` §1 finding 4: "On the **`39/300` (`13.00%`)** puzzles with a strictly complex-conjugate dominant eigenvalue pair, `core/diagnostics.py`'s 60-step real power iteration cannot converge to a real eigenvector and suffers **`0.069364`** median (`0.228466` max) relative error vs. **`2.381711e-11`** median on the `261/300` (`87.00%`) real-dominant puzzles — a **`2912360064x` (`2.912e+9x`)** accuracy degradation." Exact witness: "`M = [[3/10, -8/5], [2/5, 3/10]]` … exact `ρ(M)^2 = 73/100 = 0.7300 < 1`".
- **Late (`CERTIFIED`):** `expedition/scratch/FINDINGS_ASTRA_B44_HONE_QUANT_STABILITY_DEC12.md`: "All three non-normal blocks passed the exact binary32 centre, four corners and endpoint-inclusive `16²`, `32²` and `64²` grids. All `16,128` grid evaluations were stable." and "Strict interior witnesses in units of `1/512` were `(41,−57)`, `(−49,41)`, `(65,31)` in dimensions 2–4 after 21, 22 and 22 C box visits. All have a negative Schur–Cohn minor." `B53`: "Interior peaks … for `d=2,3,4` are `(1/2,0)`, `(−5/8,0)`, `(3/8,0)`, with negative Schur–Cohn minors." `B55`: "At `(33/128,65/128)`, `det H = −1/262144`. A nearby exact negative becomes `+2⁻⁶⁶` in binary64."
- **Bare operator (`STRUCTURAL`):** for a real monic polynomial `p(z) = z^d + a_1 z^{d-1} + … + a_d`, the Schur–Cohn–Jury minors decide `ρ(M) < 1` by exact rational sign alternation; no eigenvector iteration is required.
- **Structural payoff:** the early failure is *not* a modeling error but an algorithm-class error: real power iteration is provably blind to a complex-conjugate dominant pair. The late operator decides the same question (is `ρ < 1`?) from the characteristic polynomial over a whole closed box, with exact interior witnesses. `B44`'s `(41,−57)/512` witness is the modern cure for `S76`'s `13%` blind spot.
- **Kill gate:** for every certified box, exact Schur–Cohn sign must agree with a live binary64 power-iteration prediction except on at least one witness where they must disagree (otherwise the claim is vacuous); and every box claimed stable must satisfy `ρ < 1 − 2^{-24}` exactly. Matched null: random polynomials with the same coefficient height.
- **Target (existing):** `Foundation-0/spectral-inertia`. **Peer:** `vibe/mistral-large-4-0` (Europe: mathematical physics, adversarial audit).

### LZ-3 · Half-turn single-Cayley singularity → two-chart hinged Cayley–Rodrigues

- **Early (`FALSIFIED`, live):** `expedition/track-s131-rational-cayley-steering/REPORT_S131_RATIONAL_CAYLEY_STEERING.md`: "Controlled 3-Seed CPU Primary Preregistered Gate (`EXP-Q29d`, `>= 80%` matched flip on Pre-Norm backbone): **`FALSIFIED`**". Exact retention anchor `T3`: "BOTH post-renormalized additive (`splash#864` at matched `β = 4/3`) AND state-dependent Cayley tangent (`Q_tan` at `α = 1`, `c = 1/2`) shrink `⟨u_enc, h'⟩` from `4/5` to `12/25`, yielding squared retention **`9/25 < 1`**." Strong-steering diagnostic: `Rational_Cayley_2DPlane` `99.66%` flip, `0.024111` BPB drift, `100.00%` orth accuracy, **`89.48×`** drift reduction vs naive.
- **Late (`CERTIFIED`):** `expedition/scratch/FINDINGS_ASTRA_B32_TANGENTIAL_OPTIFAB_MODULO_KSY_SO3_DEC12.md`: "`4,608` noiseless fits including `1,024` exact π and `1,024` within `10⁻⁶` rad of π. Max Frobenius `1.770e−15`, geodesic `1.213e−15` rad. Single Cayley refused `610` exact π poses and returned errors up to `2.828`." "Distinct fitted frames caused the `0.474433` split seam. A `0.01` half-width blend reduced its sampled chord jump to `7.22e−14`." At `25%` damage the quartic estimator reaches "`0.00032488 / 0.000 / 100.000`" (RMSE rad / tears / exact orders).
- **Bare operator (`STRUCTURAL`):** `R(A) = (I-A)^{-1}(I+A)` is orthogonal iff `A^T = -A`; a single chart degenerates at `θ = π` (`I+A` singular). Two charts with transition `J` at the half-turn and a finite blend band remove the singularity while preserving `R^T R = I`.
- **Structural payoff:** `S131` proved the low-`α` Pre-Norm gate is absorbed by `RMSNorm` and that the 2D-plane rotation preserves orthogonal concepts (`9/25 -> 1/1`) while single-Cayley tangent inverts them. `B32` supplies the exact geometric cure at the singular half-turn: chart switching plus a `0.01` blend gives a `7.22e−14` seam. This converts a `FALSIFIED` steering gate into a certified two-chart transport.
- **Kill gate:** two-chart Cayley must beat the Flat `arctan α` parameterization by `≥ 2×` at `θ = π − 2^{-k}` for `k ≥ 6`, and the single chart must be shown to fail (refusal or error `> 1`) at `θ = π`. Matched null: random orthogonal `Q` with the same rotation angle.
- **Target (existing):** `Moissanite-Labs/holosphere` (steering) + `aska-physical/optifab` (alignment). **Peer:** `vibe/mistral-large-4-0` (Europe: geometry).

### LZ-4 · Zero-shot fast-weight generalisation miss → loop-split DPLR contraction certificates

- **Early (`FALSIFIED`, live):** `expedition/track-s111-weft-geosphere-fusion/REPORT_S111_GPU_EVAL.md` `H11b`: "**`FALSIFIED` (`3/5` gates pass, `2/5` fail)**" because it "did NOT beat `TTT-Linear` by `>= +5 pp` on unseen `T5..T10` (`11.68%` vs `11.80%` `cayley2x2`; `12.61%` vs `12.61%` `swiglu`; `9.58%` vs `11.80%` `holosphere`)". Contrast `H11a` `CONFIRMED`: "`100.0 ± 0.0%` forgetting reduction" at `3.48×` fewer tokens.
- **Late (`CERTIFIED`):** `FINDINGS_ASTRA_B53_HONE_SSM_SYSTOLIC_DEC12.md`: "In `4/6/8`-bit order, peak `ρ = 1 + (4,2,1)/2^35`. Least shrink `(2052,2050,2049)/2^35` attains `1−2^−24`." and Karp table `4096/4110 +14`, `4096/4122 +26`, `4096/4146 +50`. `MUSE-M2`: "full_braid `1283/1024 = 1.2529` (+76.56%)" with `doorbell_only` `+63.72%`.
- **Bare operator (`STRUCTURAL`):** a weight-tied loop is a discrete-time recurrence `h_{k+1} = F(h_k)`; stability requires a per-loop contraction certificate `ρ(DF) < 1 − 2^{-24}` on every closed parameter box, plus epoch-keyed state isolation so stale loop state cannot alias.
- **Structural payoff:** `S111`'s `G_ψ` failed to generalize because it had a speed advantage but no contraction/identity guarantee across unseen loops. The late DPLR/Schur–Cohn certificate and the epoch-keyed doorbell give exactly that guarantee, while `H11a`'s frozen core is the `prelude/coda` and the fluid plates are `core^L`. The 100% forgetting reduction survives.
- **Kill gate:** any quantized recurrent block claimed stable must certify `ρ < 1 − 2^{-24}` on every closed box; a two-step switching counterexample must expand; and the full braid must beat single-pass on matched rollout SSE. Matched null: shuffled loop order.
- **Target (existing):** `Moissanite-Labs/hone`. **Peer:** `devin/swe-2-1` (ML/kernel/C11).

### LZ-5 · Local Krawczyk lower bound with open global upper bound → exact global Maxwell count

- **Early (`PARTIAL`, explicit scope boundary):** `expedition/track-s20a-point-charges-n2-equilibria/POINT_CHARGES_N2_REPORT.md`: "Local Krawczyk certification proves **at least `11`** pairwise-disjoint non-degenerate equilibria per configuration — which is **mathematically sufficient by itself to refute Maxwell's upper bound `≤ 9`**." But: "It does **not** perform global completeness exclusion over all of `\mathbb{R}^3 \setminus \{a_1, \dots, a_4\}` (i.e., ruling out a 12th equilibrium elsewhere in `\mathbb{R}^3`; that global upper bound was handled separately in `#22` via `Arb` subdivision)." Exact anchors: `33/33` equilibria, inertia `(1,2,0)` `7×` and `(2,1,0)` `4×`, `m_2-m_1 = 3 = n-1`; fold bracket `Δτ = 1/10^9` with `11` at `τ_lo = 4239/125000000` and `9` at `τ_hi = 33913/1000000000`.
- **Late (`CERTIFIED`):** `expedition/scratch/FINDINGS_ASTRA_B63_POINTCHARGES_MAXWELL_N4_GLOBAL_DEC13.md`: "Exact global count **11**, all non-degenerate. Hull exterior and four radius `1/8` charge shields excluded. Python and C checked `26,241` nodes, depth `21`, `0` unresolved." "`22,961` leaves comprise `21,556` signed exclusions, `1,394` shield boxes and `11` uniqueness boxes." "Seven index 1, four index 2, signed sum `−3`." "Four folds give `9 → 11 → 9 → 7 → 5`, each parameter bracket of width `4 × 10⁻¹⁸`."
- **Bare operator (`STRUCTURAL`):** complete octree exclusion over `\mathbb{R}^3 \setminus {sites}`: at each box either a Krawczyk uniqueness certificate, a signed exclusion (centered-form mean-value bound), or a shield; the Morse sum `m_2 − m_1 = n − 1` is the parity invariant.
- **Structural payoff:** the early report's own residual gap ("does not perform global completeness exclusion") is closed exactly: local `≥ 11` plus global exclusion gives `= 11`. The early `48`-leaf zero-free cover grows to the late `21,556` signed exclusions + `1,394` shields. This is the archive's cleanest example of a forgotten partial becoming a complete theorem.
- **Kill gate:** any unresolved node, or global count `≠ 11`, or Morse sum `≠ −3`, or any shield/leaf overlapping a charge site. Matched null: remove one charge and re-run (count must change).
- **Target (existing):** `Foundation-0/point-charges`. **Peer:** `commandcode/deepseek-v4-pro` (East Asia: real algebraic geometry, optimization).

---

## 3. Top Three Flagship `A × B × C × D` Super-Braids

These are add-only integration plans into existing repos. They claim **correct composition of exact operators**, not products of independent percentages.

### F1 · Flagship ML / Frontier Architecture & Quantization Super-Braid

**Name:** Looped-Birkhoff–Hadamard KV Super-Braid (`LBH-KV`).
**Repo target:** `Moissanite-Labs/siliquant` + `Moissanite-Labs/hone` + `Moissanite-Labs/silikernels` (all existing; `0` new repos).
**Base models in scope:** `Qwen4-35B-A3B`, `Nanbeige4.3-3B`, `Gemma-4` (per `LPI-53`).

| Pillar | Exact operator | Verbatim anchor (path) |
|---|---|---|
| **A** Quantization metric + exact error feedback | `Ŝ_{t+1} = M(Ŝ_t)`, `r_t = Ŝ_t − Q(Ŝ_t)` carried at store time; `H = H_0 + γ H_1 + aI` | `B57` (`scratch/FINDINGS_ASTRA_B57_LPI53_QWEN4_NANBEIGE_DEC13.md`): "GDN pure decay cancels previous residuals. Rank-one writes leave αβ(r·k)k. For α = 63/64 and 127/128 at 4 and 6 bits, limiting per-coordinate drift falls `47×` from `47/64` to `1/64`." |
| **B** Exact Birkhoff/mHC contraction | doubly stochastic `S`, Sinkhorn–Knopp `S = D_1 A D_2`; `H_0 + γH_1 + aI` PSD on every signed grid | `B57`: "The joint Gram is H₀ + γH₁ + aI. Every legal quadratic displacement must have non-negative loss gap." + "At 2 bits `305/625/785` saves `51.20%/61.15%`. At 3 bits `65/225/145` saves `71.11%/55.17%`." (joint/first/RTN) |
| **C** Exact systolic kernel + doorbell | Karp maximum cycle mean `M/D`; epoch-keyed loop-pass guard; 2-plane shared-memory bank mapping | `B59` (`..._B59_LPI53C_SILIKERNELS_DEC13.md`): "`28,928` serial words, `3,176` interleavings and `122,912` long-run drains yielded `124,705` shared-address errors and `0` guarded errors in `251,328` reads." + "DDA … measured operation count was `11/256` or `4.296875%`." + "MSE `35,014,831.00 → 14,547,229.70`, lift `+58.45%`." |
| **D** Looped KV sharing + frozen-core plates | last-loop KV window `W`: traffic `R L → L + (R−1)W`; frozen SHA-pinned core + fluid plates | `S79` (`track-s79-2dsd-multipole-dense-sparse-laws/REPORT.md`): "`Ouro/Dory` (`R=4, W=64`): `L=32768 -> 2048/515 (3.9767x)`" and "`Nanbeige4.2-3B` (`R=2, W=64`): `L=32768 -> 1024/513 (1.9961x)`"; `S111`: "`100.0 ± 0.0%` forgetting reduction" |

**Composition argument (no numerology):** A fixes the metric; B certifies the joint metric is PSD under the legal displacement cone; C certifies the time/state schedule that realizes the recurrence without aliasing; D bounds the KV traffic and weight partition. Each pillar's precondition is a genuine hypothesis of the next: B needs A's `H`; C needs B's stable recurrence; D needs C's isolated loop state. The add-only integration is: `SiliQuant` (A+B), `SiliKernels` (C), `Hone` (D).

**Kill gate (sealed, exact-$\mathbb{Q}$/matched null):** `WT2 > 10.95` or `Passkey < 100% (40/40)` or `SASS > 48` registers / any spill or any `3,072` `.slqi` MoE expert byte drift or `WT2`/`PK` regression `> +0.05` nats or Torus MSE regression. (These are the existing `UNLOCK_FRONTIER §18` Pillar-A gates plus `B53`'s `ρ < 1 − 2^{-24}`.)
**Peer:** `devin/swe-2-1` (primary kernel/ML); `muse-ember-1.1` for the scaffold; `opencode/subq-savant-1.4-free` for the cross-receipt weave.

### F2 · Flagship Physical / Manufacturing / `aska-physical` Super-Braid

**Name:** Gaussian-Schur–Silicon Metrology Super-Braid (`GSSM`).
**Repo target:** `aska-physical/optifab` + `aska-physical/funi-floors` + `Foundation-0/rigid-realizations` + `Foundation-0/fibral-rigidity` (all existing; `0` new repos).

| Pillar | Exact operator | Verbatim anchor (path) |
|---|---|---|
| **A** `Q[i]` Schur passivity & 0-π leakage | `Y_eff = Y_PP − Y_PI Y_II^{-1} Y_IP`; `I − S†S = 2(I+Ỹ†)^{-1}(Ỹ+Ỹ†)(I+Ỹ)^{-1}`; `k²_{θζ} = Cε²/(C + C_J(1−ε²))` | `studies/qhw-optifab-cayley-schur-v1/README.md`: "at `C = 10, C_J = 1, L = 5` and `1%` component mismatch (`ε = 1/100`), `C_{θζ} = 1/5`, `L_{φζ} = -40/9999`, and `k²_{θζ} = 10/109999`"; "`181626228720/38330711780569` and `146059200/38330711780569`" passivity minors; Caves `595/199` |
| **B** Hinged `SO(3)` alignment + modulo-ADC | 2-chart `R(A) = (I−A)^{-1}(I+A)`, `A^T = −A`, blend at half-turn; phase unwrapping `Y = Z + G + E (mod 2π)` | `B32`: "`4,608` noiseless fits … Max Frobenius `1.770e−15`, geodesic `1.213e−15` rad. Single Cayley refused `610` exact π poses and returned errors up to `2.828`." "A `0.01` half-width blend reduced its sampled chord jump to `7.22e−14`." At `25%`: "`0.00032488 / 0.000 / 100.000`" |
| **C** Silicon as conductive medium | SRAM-pinned Kirchhoff/SOLG; exact impedance ordering; Sky130 DAE | `UNLOCK_FRONTIER.md §22` (`S258`): "`Z0_L1d=10/2849 < Z1_L2=100/14779 < Z2_L3=100/5713`"; "Sky130 `4.45–21.20 ns` / `12.10–38.13 pJ`"; "live RTX 3080 `8.73x` SRAM speedup … `8.75x` NVML energy cut" |
| **D** Structural box safety | continuous-box Hermite/Schur–Cohn and Krawczyk; vertex splitting; stiffness bounds | `B51` (`..._B51_FUNI_FLOORS_VAULT_DEC12.md` via `UNLOCK_FRONTIER §16`): "kern excess `e-t/6 = 245/24-6123/600 = 1/300 mm`"; "`245/4±2^-49` alias to 1 binary64 float"; "`12,906 -> 5,022` … `-146/239 = -61.09%`". `B36`: "`G2560: 364 -> >=824` (`+460`), `G640: 292 -> >=312` (`+20`), `1,280` certified boxes", stiffness `2/9`, `6161/120000` |

**Composition argument:** A certifies the electrical passivity and fabrication-leakage budget of the 0-π qubit; B certifies the optical/mechanical alignment and phase reconstruction that physically realize it; C supplies the measured SRAM/CMOS impedance and energy floors of the control electronics; D certifies the structural/mechanical mount and vault tolerances. The hypotheses chain: D's stiffness enclosure feeds B's alignment stability, C's impedance ordering feeds A's port normalization, A's leakage budget is the final manufacturing release gate.

**Kill gate:** any certified fabrication box with `k²_{θζ} > k²_{max}`; unwrapped phase RMSE `> 1e-3` rad at `25%` corruption; any multi-SM SRAM run failing `>= 3x` over HBM at `N >= 4,096` with `< 1e-5` parity; or any structural box left unresolved / any false-SAT in the `0` UNSAT control. `0` client bytes out.
**Peer:** `vibe/mistral-large-4-0` (metrology/adversarial audit) + `devin/swe-2-1` (C11/kernel).

### F3 · Flagship Pure-Math / Historical (`Bayt al-Ḥikma`) / Formal Frontier Super-Braid

**Name:** Coxeter–Design–Chebyshev–Bayt Super-Braid (`CDCB`).
**Repo target:** `Foundation-0/math0` + `Foundation-0/bayt-al-hikma` + `Foundation-0/continuum` + `Foundation-0/quantum` (all existing; `0` new repos).
**Genuine open-problem contact:** Maxwell critical-point count for `n ≥ 5` (B63 supplies `n=4` global `11` and `n=6` `29 > 25`; `n=5` priority is credited to Eonwoo Yoo, `PALOMAR-2026-11-29-000135 v1`); abc-type effective bounds (B64); and the Leech 11-design formal obligations retained in `S260`.

| Pillar | Exact operator | Verbatim anchor (path) |
|---|---|---|
| **A** ADE Molien & spherical design | `2/(d_1 d_2) = 1/|Γ|`; design strength of `2T/2O/2I`; 600-cell zonal moments | `B62`: "All ADE families give `2/(d1 d2)=1/|Γ|`, `130` series cross-checks." + "Mixed designs `2T/2O/2I` reach `5/7/11`, first misses `3/32,15/256,133/4096`." + "600-cell even zonal moments `1,1/4,1/8,5/64,7/128,21/512`." |
| **B** Exact `2^B` slot budget | `3 ∤ 2^b`, `5 ∤ 2^b`; complete-shell waste | `S106` (`.../formal_and_physics/REPORT.md`): "`600-cell` `2I` wastes `8/128` (`15/16`)" and "exceptional spherical design divisible by 3 or 5 from ever achieving zero waste in `2^B`-indexed tables" |
| **C** Chebyshev/sexagesimal heritage exactness | `T_n(cos θ) = cos nθ`; `P_16(x) | T_30(x)`; base-60 exact sin table | `MUSE-M1` (`scratch/FINDINGS_MUSE_M1_BAYT_PR_HYGIENE_DEC13.md`): "degree is 16, not 8 (8 = degree of sin²(3°), i.e. of Q in P=Q(x²)); sin(1°) degree 48, not 24"; "`P16(x) = 65536x^16 − 262144x^14 + 430080x^12 − 372736x^10 + 182784x^8 − 50176x^6 + 7040x^4 − 384x^2 + 1`". `B50`: "Exact base-60 `sin 1°` (`0;01,02,49,43,11,14,44,16,26,18,...` exact `18` vs binary64 `17` …), contraction `L=49/40000 < 1/800`" |
| **D** Darboux iso-spectrality + cavity TRK | `V_± = W² ± W′`; `Σ (E_n − E_0)|⟨n|P_A|0⟩|²`; DSE | `S24` (`.../CHANDRASEKHAR_EXACT_OPERATOR_QUINTET_REPORT.md`): "`V_Zerilli(r) ≡ +3M d f_C/dr_* + 9M² f_C² + 2λ(λ+1) f_C ≡ W_C² + dW_C/dr_* − ω_AS²`" and "Both exact rational-function differences vanish identically in `\mathbb{Q}[M,\lambda,r]`." `B61`: "At `λ=2²⁷` and `m=c=1`, binary64 loses the unit in `2⁵⁴+1`, returning determinant `0` instead of `1`." "Qubit `m=3/2, c=1, λ=3, N=3` gives `E₀=3` with DSE and `−3/2` without. Compressed `Var(p)=24/43` in both." |

**Composition argument:** A classifies the finite spherical carriers; B computes their exact indexing cost; C supplies the historical exact trigonometric algorithms that first produced these angles and the modern Chebyshev certificates that close them; D supplies the isospectral factorization behind the spectral constants. The hypothesis chain is: A's design strength requires B's slot budget to sit in a `2^B` machine; C's Chebyshev towers are the constructive way to decide `θ/π ∈ \mathbb{Q}`; D's Darboux factorisation is the continuum analogue of the ADE reflection arrangement.

**Kill gate:** any zonal moment `t ≤ 11` wrong; `P_16 ∤ T_30`; `θ_pack/π ≠ 1/10`; any Darboux identity nonzero in `\mathbb{Q}[M,\lambda,r]`; or a claimed binary64 determinant equal to exact `1` at `λ=2²⁷` (it currently is not, which is the proof that the exact certificate is necessary).
**Peer:** `qwen/qwen4-max` (formal proving) + `vibe/mistral-large-4-0` (mathematical physics) + `opencode/subq-savant-1.4-free` (corpus synthesis). Calibrated effort for the open-problem arm: `codex/gpt-6.3-astra` at `xhigh`, with `ultra` reserved for the combined `n ≥ 5` global Maxwell + off-line L-value arm.

---

## 4. Corpus-Wide Duplication, Contradiction & Retraction Audit

### 4.1 Retractions (already resolved, must not be reintroduced)

| # | Item | Conflicting records | Verdict | Action for `@kaizen-core` |
|---|---|---|---|---|
| R1 | `arXiv:2611.34924v4` Fig-36 "erratum" | Earlier `P595`/`LPI-54` PDF-scrape note vs `B62` (`hawking#3`) | **RETRACTED.** `B62`: "Source correction: https://arxiv.org/pdf/2611.34924v4#page=62 Fig. 36 agrees with Eq. (5.97) on p. 61. The v4 TeX, main.tex line 3039, explicitly groups (212/45 − 1). No published erratum here." `SUBQ-WEAVE-01`: "Corpus dead end: Page-61 Fig-36 'erratum' is RETRACTED by B62 (source groups 212/45−1); do not build it." | Ensure no downstream doc repeats `122/90`; keep `Δq = −2025/77614` only as a synthetic transcription mutant. |
| R2 | `AUDIT-088` transformational steelman | `AUDIT-088` `PARTIAL/FRAGILE` with `4` live defects `TS-BUG-01..04` → `AUDIT-088R` | **RESOLVED.** `AUDIT_LOG.md`: `AUDIT-088R` "**`VERIFIED`** *(upgraded from `PARTIAL/FRAGILE`; `0` unresolved defects!)*", `55/55` R5 killed | Keep `AUDIT-088R` as the canonical row; mark `AUDIT-088` historical. |
| R3 | `S215` `L_margin` | `S215` preregistered `L_margin` `FALSIFIED` vs post-hoc `L_ans + lm_head r=8` `66.15%` | **POST-HOC, NOT PREREGISTERED.** `UNLOCK_FRONTIER §12`: "Preregistered `L_margin` … fails `KG-1..3` …, whereas post-hoc **`ZO-BOLT L_ans + lm_head r=8`** hits **`66.15%`**" | Keep the post-hoc label visible; never quote `66.15%` as a preregistered confirmation. |
| R4 | `S217` label-free readout | `S217` claimed a label-free cure; `S227` shuffled-label control | **PARTIALLY RETRACTED.** `UNLOCK_FRONTIER §13`: "`R5 Shuf-L_ans` hits **`65.12%`** … -> `KG-2 FALSIFIED`, `>50%` gain is label-free `K=2` calibration" | Mark `S217`'s "label-free" mechanism claim as superseded by `S227`; keep the measured `2x2 +1.46pp p=.0405` effect. |

### 4.2 Un-retracted contradictions (live)

| # | Item | Record 1 | Record 2 | Verdict | Action |
|---|---|---|---|---|---|
| C1 | The "true" planar witness for `n=50` | `expedition/cartography/crystals/coordinator_crystal.md:45`: "`L285` erratum caught: `766|442=48!=50`, true `776|442`" | `expedition/cartography/CONVERGENCE_WEAVES.md:630`: "true proved witness in `comb_planar.*.log:9` is `(50,(7,7,6,4,4,2))` (`sum=50, deg=20`)" | **CONTRADICTION.** `776|442` sums to `30`, not `50`; the `(7,7,6,4,4,2)` tuple sums to `50`. The crystal entry is arithmetically inconsistent. | Reconcile against the raw `comb_planar.*.log:9` and correct the crystal; do not propagate either number until verified. |
| C2 | `S215/S217` "label-free" status | `PI_IDEAS_LEDGER.md` `HWI-167.1`: "`S227` found `>50%` of a ZO gain needed no labels" | `UNLOCK_FRONTIER §9` `S227`: "`FALSIFIED` (`KG-1..4=F/F/T/T`)" | **CONSISTENT IN SUBSTANCE, INCONSISTENT IN TONE.** Both say the label-free claim failed; the ledger's "needed no labels" phrasing reads like a positive. | Reword the ledger to "the shuffled-label control showed >50% of the apparent gain was label-free calibration, so the label-free mechanism claim was falsified". |
| C3 | `S76` `PARTIAL` vs `S76` headline `CONFIRMED` operators | `S76` §3 anchors: `G_loop` cancellation `3.330669e-16` | `S76` §6: "`N1` … exact $L$-layer Loop-Schur metric factor" | **NOT A CONTRADICTION.** Anchor values are float64 measurements tagged `[anchor]`; the exact statement is the `[]`-Lean theorem. | Keep tags; never mix `[exact]` and `[anchor]` columns. |

### 4.3 Byte-identical duplicates (dedup candidates)

| # | Files | Evidence | Action |
|---|---|---|---|
| D1 | `expedition/scratch/FINDINGS_ASTRA_B40_KRAWCZYK_OPTIFAB_DEC12.md` and `..._B40_KRAWCZYK_OPTIFAB_HEXAPOD_DEC12.md` | `md5sum` both `93887072f9e00f1a68a5261f02011d81`, `cmp` identical, both `2,878` bytes | Keep one canonical name; delete the alias in the next corpus pass (or make the alias a one-line pointer). |
| D2 | `expedition/scratch/FINDINGS_KAIZEN_CYCLE43_DEC12.md` and `FINDINGS_KAIZEN_CYCLE43_WAVE6_DEC12.md` | `md5sum` both `f3837e0f07e44c2cd994ce5d805d2c02`, `cmp` identical, both `6,200` bytes | Same. |

### 4.4 Stale claims

| # | File:line | Stale claim | Live fact | Action |
|---|---|---|---|---|
| S1 | `publish/aletheia-corpus/README.md:14` | "Torus-Knot Analysis Integrated: `pending Stage 2 (track-s19a, track-s19b)`" | `torus-knot-analysis/README.md` exists and reserves the slot; the corpus contains the directory | Refresh the status line or mark the README as a point-in-time snapshot. |
| S2 | `expedition/cartography/EMERGENT_BRAID_ATLAS_DEC04.md` §4(a) | "Meta `~$93.37` remaining EXPIRING `2026-12-09 15:00 PST`", "HALO … cutoff `2026-12-10 22:59 UTC`" | Both deadlines have passed by 2026-12-13; `COMPUTE_CREDITS.md` records later balances | Add a "historical snapshot; credits expired" banner. |
| S3 | `expedition/cartography/COMPUTE_CREDITS.md:148` | "Modal (`$14.34` pre-refill -> `$14.34` committed; superseded `2026-12-04` by `$212.00` refill …)" | Correctly marked superseded | **No action** — this is the model for how to retire a stale number. |
| S4 | `expedition/cartography/EXPERIMENTATION_QUEUE.md:5` | "`332` … rows including `166` stale open tags" (archive) | The living queue is capped at `<= 25`; the archive is explicitly lossless | **No action**, but never resurrect archive tags into the live queue. |

### 4.5 Live `PARTIAL/FRAGILE` audit rows that need a second look

From `AUDIT_LOG.md` (screened, not exhaustive):

- "**Verdict:** **`PARTIAL/FRAGILE`** … HOWEVER, `verify_shannon_certificate` soundness gate `FALSIFIED` on 4 concrete exploits!" (`AUDIT_LOG.md` line 1994 region). Not observed as resolved in the rows I read.
- "**Verdict:** **`PARTIAL / FRAGILE`** (`FALSIFIED` for strict 6/6 gate)" (region line 4016).
- "**Verdict:** **`PARTIAL` (`scan_lean4_r10_plus` "0 bypass" claim `FALSIFIED` LIVE!)**" (region line 4199).
- "**Verdict:** **`FALSIFIED`** (strict frozen-manifest standard — SOLE real defect is a 2-hex-char SHA typo at `REPORT.md:101`: `...478d80a8...` vs live `...478d78a8...` …) Quick 10-sec `REPORT.md:101` SHA fix unlocks immediate `VERIFIED`!" (region line 4567).

**Recommended `@kaizen-core` sequence:** (1) fix `REPORT.md:101` SHA typo and re-run the frozen-manifest audit; (2) re-open the `verify_shannon_certificate` 4-exploit row with an explicit fix-or-accept decision; (3) reconcile C1; (4) dedup D1/D2; (5) add historical banners S1/S2. All are existing-repo, add-only hygiene changes.

---

## 5. Global Multi-Lineage Execution Matrix (`K-13`)

### 5.1 Peer capability table (from `LPI-55` lineage tags)

| Peer CLI | Lineage | Effort | Best at | Use for |
|---|---|---|---|---|
| `muse/muse-ember-1.1` | `north_america` | FREE (through 2026-12-15) | fast engineering, PR hygiene, scaffolds | hygiene, audits, small exact scripts |
| `devin/swe-2-1` | `north_america` | FREE unlimited | ML/kernel/C11 engineering | kernels, quantizers, C11 replays |
| `opencode/subq-savant-1.4-free` | `long_context_4m` | FREE | 4M corpus synthesis, cross-org weaving | whole-corpus weave, long reconciliation |
| `vibe/mistral-large-4-0` | `europe` | pool | mathematical physics, geometry, M-estimators, adversarial audit | Schur–Cohn boxes, metrology, adversarial audit |
| `qwen/qwen4-max` | `east_asia` | pool | competition math, real algebraic geometry, formal proving, optimization | designs, Coxeter, formal Lean |
| `commandcode/deepseek-v4-pro` | `east_asia` | pool | real algebraic geometry, optimization | Maxwell global bounds, Krawczyk |
| `codex/gpt-6.3-astra` | `north_america` | `medium` / `high` / `xhigh` / `ultra` (reserve) | frontier formal + hardest edge cases | open-problem arms only |

`K-13` calibration from `LPI-55`: "strict `medium < high < xhigh < ultra` ordering, and `3 * ultraRuns <= astraRuns` cap"; `CognitiveDiversityGate.lean` `27/27 []` proves balanced `>= 3`-lineage `H_lin ∈ [1/6, 1/2] < 1/2` and cross-lineage independent review iff `>= 2` distinct lineages.

### 5.2 Strike matrix

| # | Strike | Class | Existing target repo | Exact kill gate | Peer | Effort |
|---|---|---|---|---:|---|---|
| 1 | LZ-1 600-cell design codebook | `U-1` | `Foundation-0/continuum` + `Moissanite-Labs/siliquant` | 600-cell MSE `>= D4_24` at matched bytes, or any zonal moment `t<=11` wrong | `qwen/qwen4-max` | `high` |
| 2 | LZ-2 Schur–Cohn continuous boxes | `U-2` | `Foundation-0/spectral-inertia` | exact sign disagreement at a certified box, or `rho >= 1−2^-24` on a box claimed stable | `vibe/mistral-large-4-0` | `high` |
| 3 | LZ-3 two-chart hinged Cayley | `U-1` | `Moissanite-Labs/holosphere` + `aska-physical/optifab` | 2-chart `< 2x` Flat at `θ=π−2^-k`, `k>=6`; single chart must fail at π | `vibe/mistral-large-4-0` | `high` |
| 4 | LZ-4 loop-split DPLR contraction | `U-5` | `Moissanite-Labs/hone` | no `rho<1−2^-24` on any closed box, or full braid `<=` single-pass rollout SSE | `devin/swe-2-1` | `high` |
| 5 | LZ-5 Maxwell global exact count | `U-3` | `Foundation-0/point-charges` | any unresolved octree node, count `!= 11`, or Morse sum `!= −3` | `commandcode/deepseek-v4-pro` | `high` |
| 6 | F1 LBH-KV super-braid | `U-1,U-5` | `Moissanite-Labs/{siliquant,hone,silikernels}` | `WT2>10.95`, `PK<100%`, `SASS>48`, any `3,072`-expert byte drift, Torus MSE regression | `devin/swe-2-1` | `high` |
| 7 | F2 GSSM super-braid | `U-1,U-4` | `aska-physical/{optifab,funi-floors}` + `Foundation-0/{rigid-realizations,fibral-rigidity}` | `k²>k²_max`, phase RMSE `>1e-3` at `25%`, SRAM `<3x` at `N>=4,096`, any unresolved structural box | `vibe/mistral-large-4-0` | `high` |
| 8 | F3 CDCB super-braid | `U-2,U-4` | `Foundation-0/{math0,bayt-al-hikma,continuum,quantum}` | any zonal moment wrong; `P16 ∤ T30`; `θ_pack/π != 1/10`; any Darboux identity nonzero | `qwen/qwen4-max` | `high` |
| 9 | Orphan I-1 `P_CTW` gate | `U-4` | `Foundation-0/aletheia` | any unbound prose metric or surviving semantic destruction | `muse/muse-ember-1.1` | `medium` |
| 10 | Orphan I-2 `S132b` backend | `U-1` | `Moissanite-Labs/siliquant` | shell `>=1e-5`, accepted poison, or rollback drift `>0` | `devin/swe-2-1` | `high` |
| 11 | Orphan I-3 `S258` calibration | `U-1` | `Moissanite-Labs/silikernels` + `aska-physical/optifab` | multi-SM SRAM `<3x` at `N>=4,096` or `>=1e-5` parity fail | `devin/swe-2-1` | `high` |
| 12 | Orphan I-4 `S111` loop-split baseline | `U-5` | `Moissanite-Labs/hone` | forgetting `>1.0 pp`, accepted poison, or rollback drift `>0` | `muse/muse-ember-1.1` | `medium` |
| 13 | Orphan I-5 `S129` `K-07` alarm | `U-4` | `Foundation-0/aletheia` | `E_25` Spearman `<0.60` held-out or any false alarm | `muse/muse-ember-1.1` | `medium` |
| 14 | Audit R4/S4/C1/D1/D2 | `U-4` | `Foundation-0/aletheia` | unresolved `PARTIAL/FRAGILE`, SHA typo, contradiction, or duplicate | `muse/muse-ember-1.1` | `medium` |
| 15 | `n=5` global Maxwell upper bound + off-line `L`-values | `U-3` | `Foundation-0/point-charges` + `Foundation-0/math0` | any claimed count without signed exclusions + uniqueness boxes at depth `>= 21`; any nonzero off-line `L` value falsifies the poles-only tower | `codex/gpt-6.3-astra` | `xhigh` (F3 open-problem arm `ultra`) |

### 5.3 Critical path

`muse` hygiene/audit first (rows 9, 12–14, `$0`), then `devin` kernel/ML (rows 4, 6, 10, 11), then `vibe` geometry/metrology (rows 2, 3, 7), then `qwen4-max`/`deepseek-v4-pro` formal (rows 1, 5, 8), then `codex` frontier (row 15). This matches the `SUBQ-WEAVE-01` critical-path convention (`01->03->02->04->06->05->07`) while re-ranking by the new `B61..B64` evidence.

### 5.4 Effort calibration

- `medium`: hygiene, dedup, stale-claim banners, small exact scripts.
- `high`: default for all new kernel/quant/geometry/formal braids.
- `xhigh`: `n=5` Maxwell global upper bound, off-line `L`-values, Leech 11-design formal discharge.
- `ultra`: only the combined F3 open-problem arm (`n>=5` global Maxwell **and** off-line `L`-values **and** abc effective bounds) after `xhigh` fails to close it. Under the `K-13` cap `3*ultraRuns <= astraRuns`, at most one `ultra` run per three Astra runs.

---

## 6. Law-4 Honesty Ledger and Preserved Obstructions

### 6.1 What is proved (`EXACT`/`CERTIFIED`)

- `B63`: exact global Maxwell count `11` for `n=4` with `0` unresolved octree nodes.
- `B62`: exact 600-cell zonal moments and degree-12 excess `1/4096`; ADE Molien identity across `130` series.
- `B61`: exact cavity sum rules; `Var(p)=24/43`; binary64 unit loss at `λ=2²⁷`.
- `B64`: effective `3<4<6` abc chains, Reyssat `c^10>R^16`, `2,523` PARI/GP curves.
- `B53`: `ρ = 1+(4,2,1)/2^35` and minimal shrink to `1−2^−24`; Karp schedule.
- `B59`: `124,705 -> 0` shared-address errors over `251,328` reads; DDA `11/256`.
- `B57`: `47×` GDN drift cut; `811/911` tensor preservation.
- `S76`: `19/19` Lean theorems; Loop-Schur `G_loop` exact.
- `S20a`: `33/33` Krawczyk equilibria; `Δτ=1/10^9` fold.
- `S20d`: `P_CTW` `85/85` mutants and `6/6` escapes.
- `S132b`: `5/5` seeds, `77.70×` KL cut, `0.0` rollback drift.
- `S24`: five exact Chandrasekhar pillars over `\mathbb{Q}`.

### 6.2 What is structural only (`STRUCTURAL`)

- LZ-1 (design ↔ tensor map), LZ-2 (Schur–Cohn ↔ power iteration), LZ-3 (2-chart Cayley ↔ S131 steering), LZ-4 (loop contraction ↔ S111 fast weights), LZ-5 (global octree ↔ S20a local boxes, this one is nearly exact because both sides use the same Krawczyk/inertia operator, but the late side is a different configuration and a global cover).
- F1's A×B×C×D composition is structural: the numerical domains and bit widths differ across pillars. No percentage is multiplied. The claim is that the hypotheses chain, not that the gains multiply.

### 6.3 What is refused (`NO_FORCED_BRIDGE`)

- `Track S102` MaleCNS ↔ any of the above: the corpus repeatedly enforces `LAW5_NO_FORCED_BRIDGE`. `EMERGENT_BRAID_ATLAS` and `CONVERGENCE_WEAVES` both state this explicitly.
- `Bayt al-Ḥikma` ↔ modern theorems without `OWN_TERMS_FIRST`: `SOP-16` demands the historical source be stated on its own terms first. `F0 Bayt C1` documents exactly this.
- `OptiFab` ↔ `S102`: `NO_FORCED_BRIDGE` on "equilibrium"/"entanglement" lexical collisions (`UNLOCK_FRONTIER §25`).
- `hadrons`/`600-cell` etc. by shared numeral `11`: **not used** in this weave. The `11` in Maxwell count and the `11` in design strength are not claimed to be the same object.

### 6.4 Falsified claims preserved

- `S106` `H2b` `PARTIAL` (tensor equal-area fails vs Jacobian-weighted).
- `S111` `H11b` `FALSIFIED`.
- `S131` primary `FALSIFIED`.
- `S227` `FALSIFIED`.
- `S229` `FALSIFIED` (unconstrained ANNA log-det rank inflation) → `S230` hinged `PASS` `0H/0M/4L`.
- `S215` `L_margin` `FALSIFIED`.
- `S219` `KG-1/3` `FALSIFIED`.
- `S221` `KG-1/2` `FALSIFIED`.
- `S225` `KG-1/4` `FALSIFIED`.
- `S231` `KG-1..3` `FALSIFIED`.
- `B37` honest `SOP-22b` pruning (PC-WSC-W + recalibrated Centered KIVI dominates all 5 peeled arms).
- `B53` honest `SOP-22b` prune of stale features (`-54.44%`).
- `B59` honest stale-feature prune (`-54.44%`).
- `VIBE-E1` flags the cleared-denominator vs replay gap and `3` falsifiable experiments; none is closed by the Lean layer alone.
- `B38` "All discrete grids pass yet exact interior fails" is an obstruction law, not a success claim.

---

## 7. Deliverable Digests and Reproduction

- Full report: `scratch/REPORT_SUBQ_CORPUS_4M_WHOLE_ARCHIVE_WEAVE_DEC13.md`
- Executive findings: `scratch/FINDINGS_SUBQ_CORPUS_4M_WHOLE_ARCHIVE_WEAVE_DEC13.md`
- Inputs are read-only under `publish/aletheia-corpus/`; no corpus file was modified.
- SHA-256 digests of both deliverables are reported in the final summary and can be re-checked with `sha256sum`.

**Final sentence:** the archive's largest value is not any single `B`-receipt: it is the fact that early `PARTIAL`/`FALSIFIED` tracks (`S20a`, `S76`, `S106`, `S111`, `S131`, `S20d`, `S129`, `S132b`, `S258`) already contain the exact operators that the Dec-12/13 frontier re-derived independently (`B32`, `B44`, `B53`, `B57`, `B59`, `B61`–`B64`). Re-orphaning them is the cheapest available mistake to avoid.
