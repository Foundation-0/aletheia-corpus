# Door 27 | Coverage and reconstruction ledger

This appendix belongs to [the main report](DOOR27_FULL_CONVERGENCE_AND_ABC_SHTUKA_REPORT.md). Reconstruct a receipt by joining on **repository, PR number and full head SHA**. Add the case-sensitive file path to locate a source. For a GitHub permalink use `https://github.com/OWNER/REPO/blob/HEAD/PATH#LNUMBER`. A blob identifies file contents. A head identifies a tree. A merge commit identifies integration. Evidence attached to one does not automatically describe another.

## The two full GitHub passes

Read-only `gh api` repository lists, GraphQL queries per repository and paginated PR files reads, including visible drafts. Repository listings used the three organization endpoints, authenticated owner affiliation for ahrazzle and the owner listing for 1337isnot1337. The owner-affiliation query includes seven private repositories beyond the 99 public ahrazzle repositories. Treat these indexes as local working material. No GitHub search result limit applies to the census. Each repository's unique PR count matched its paginated `totalCount`. The timestamps below are UTC on 2026-12-29, with a separate query time per repository in the ledgers. Neither pass froze GitHub.

| Owner | Repositories | Open at 16:07:15–16:09:34 | Changed paths | Open at 16:18:16–16:20:09 | Changed paths |
|---|---:|---:|---:|---:|---:|
| Foundation-0 | 210 | 580 | 11,731 | 540 | 11,497 |
| Moissanite-Labs | 140 | 676 | 9,755 | 676 | 9,755 |
| siliconcordat | 6 | 16 | 97 | 16 | 97 |
| ahrazzle | 106 | 32 | 549 | 32 | 549 |
| 1337isnot1337 | 56 | 73 | 11,486 | 73 | 11,486 |
| **Requested owners** | **518** | **1,377** | **33,618** | **1,337** | **33,384** |
| lsernau/abc-lean and constantterm/gln | 2 | 1 | 1 | 1 | 1 |
| **Including controls** | **520** | **1,378** | **33,619** | **1,338** | **33,385** |

* Pass 1 has [repositories](repositories.tsv), [PRs](open.tsv), [paths](paths.tsv) and [changes since Door 7](changes.tsv). File checks completed at 16:10:23.
* Pass 2 has [repositories](later/repositories.tsv), [PRs](later/open.tsv), [paths](later/paths.tsv) and [changes since Door 7](later/changes.tsv). File checks completed at 16:20:47. The 125 repositories with open PRs include the positive control [constantterm/gln #17](https://github.com/constantterm/gln/pull/17), `1c7e0cf9ffa462428986a7ad91ee807f89d7e3db`, README only. The Sernau control had zero open PRs.
* [Snapshot differences](between.tsv) identify **42 merges** into math0, including #214 at `98ce6e826470e5362eb67ff86f6b15e70be05d10`, two new PRs (aletheia #177 and aletheion #23), and one changed head (math0 #294). The follow-up read at 16:25:37–38 resolved every difference. Thus \(1377-42+2=1337\). The two change ledgers compare *each* snapshot with Door 7. They record 22 and 24 new heads on newly observed PRs, 3 and 4 moved heads, and 31 and 73 absent PRs including controls. Absence alone is not a merge.
* **After the census**, [math0 #453](https://github.com/Foundation-0/math0/pull/453) opened at 16:25:37. [A separate read](pack453_files.tsv) at 16:34:45 found it open, with **13** changed paths. All paths have remotely verified blobs. `README.md` is new relative to D22 and `.gitignore` differs. The other 11 match. The file count in `S/MATH0_DOOR22_EXT_VISIBILITY_PR_SHIPPED_RECEIPT.md:12–29` is inconsistent with its own enumeration. The PR file list controls. [Declarations](pack453.tsv) include 31 ParabolicOneBit, 51 BruhatTitsApex, 10 BiextensionSector, 16 KempfNessInversion and 23 DerivedShtukaModels theorem or lemma lines. The historical gates in that receipt were not rerun.

### How much of each head was read?

[Collector](snapshot.py) screens each PR title, branch, body and every path. It reuses Door 7 `indexes/open_files.tsv` for the same head and file count. New, changed or count-discrepant heads use the GitHub files endpoint followed by a head recheck. Both passes check each distinct path count. This is a head-and-count cache. A same-head base change preserving the count could evade the path comparison. The two snapshots preserve the observed base SHA. Paths are the reported current paths. Counts include changes to the same file in separate PRs, removals and non-code assets. The evidence does not contain full PR conversations or a second independent remote diff of every unchanged PR.

| Foundation-0 repository | Pass 1 PRs / paths | Pass 2 PRs / paths |
|---|---:|---:|
| math0 | 226 / 4,824 | 184 / 4,560 |
| definition | 53 / 1,112 | 53 / 1,112 |
| continuum | 19 / 277 | 19 / 277 |
| cave-expedition | 7 / 207 | 7 / 207 |
| quotient-lp-bounds | 15 / 232 | 15 / 232 |
| bayt-al-hikma | 14 / 112 | 14 / 112 |
| aletheia | 24 / 294 | 25 / 296 |

[PR coverage by head](pr_scope.tsv) spans **1,381** distinct head records in the union, including the control. The 86 and 83 lexical flags in the two snapshots are search leads. `priorDoor7Target` and `priorDoor7Relation` are historical, especially for changed heads. `no operator identified` records the result of a screen, never a negative theorem. The [local head scan](footprint.py) located 641 commits in local Git stores and [read 8,125 changed text paths](pr_source.tsv.gz) from 564 PR variants, 7,835 different blobs. Of these, 204 matched its narrower expression. The pass used the code and document suffixes in that script and a limit of 8,000,000 bytes. An additional column identifies the 316 exact head matches in the older text screen. These groups overlap.

[The core ledger](LOCAL.tsv.gz) covers five full default trees, 108 PR change lists and two selected math0 directories. [The remote follow-up](supplement.tsv) closes all 462 local gaps, joining its `head` to the local `commit` column. All 4,926 path rows now have source bytes checked against Git blobs. The new default trees for [math0](math0_tip.tsv.gz) and [aletheia](aletheia_tip.tsv.gz) contain 6,757 and 992 blob paths respectively in untruncated recursive GitHub trees. Math0 moved from `f19431067fd71efa4540faccb4a250ad9f1cebfe` to `706ef8af4a2caff5098d967f0c879c980c7aacf3` between observations. The `d7same` field requires a matching path and blob in the earlier source index. False includes missing earlier index entries.

[The arithmetic ledger](ABC_registry.tsv) contains 103 focused PR records. See [2,092 source rows](ABC_sources.tsv), [1,682 scratch rows](ABC_scratch.tsv), [39 refs across two forks](ABC_forks.tsv), [19 issues](ABC_issues.tsv), [four Atlas commits](atlas_commits.tsv) and the exceptions in [ABC](ABC.md). The guide count is 36 merged contributions across 24 paths. Atlas #59231 is outside the five-owner census. The nine recoverable paths at its head are a four-commit comparison with [a byte-identical starting tree also present in the base history](atlas_trees.tsv). The live merge-base comparison remains unavailable. The source ledger also marks 13 partial JSON patch ranges.

Historical supplements are compressed selections from `S/door7_cross_repo_convergence/indexes/`, with selection rules in [sources.py](sources.py). Use [prior PRs](d7_all_prs.tsv.gz), [branches](d7_branches.tsv.gz), [sources](d7_sources.tsv.gz), [declarations](d7_declarations.tsv.gz), [PR declarations](d7_pr_declarations.tsv.gz), [additional declarations](d7_additional_declarations.tsv.gz), [operator screen](d7_operator_screen.tsv.gz), [mapping](d7_mapping.tsv.gz) and [evidence](d7_evidence.tsv.gz). The original `scratch_catalog.tsv` and `refs.tsv` there have 27,339 and 6,094 lines respectively. Declaration lists are lexical aids with source line numbers. They can include comments and unchanged definitions or miss multiline declarations.

### Every changed Lean path across the two snapshots

[The combined file screen](lean_screen.tsv.gz) joins the two scans and [fills the missing bodies](lean_screen.py) at their GitHub blob IDs, without invoking a Lean executable. The unit is the distinct repository, PR, head and path tuple. For 2,739 changed Lean paths, 1,554 were read locally, 1,035 remotely and 150 were removed. For 976 other selected text and code paths belonging to flagged PRs, 572 were read locally, 402 remotely and two removed. [The pre-deletion ledger](removed.tsv) checks the deleted version of **all 152** against the blob in the GitHub files response. These are not files in the PR head. The same combined screen reads a further 61 Lean files at the two later default tips wherever the Door 7 source index did not already have that path and blob. For all other default Lean files in these two tip lists the earlier index provides the matching receipt.

One consequential recovery is `packages/f4-octonion-cert-lean/F4OctonionCert.lean`, blob `c4f62765e1a3902a6ba6bc0356c9e3d12f9424a2`. It appears as a deletion in ground0 #53 and as a live file on math0. The older math0 #79 source is the decisive provenance. See the exact sign transport in §5. The PRs have different purposes.

### Leads outside the headline repos

These entries supplement the full head and path ledgers. Captured performance statements below remain historical observations. They do not enter the proofs.

* Foundation-0/ground0 #57, `bfa2c8816a979d5e68e57541416f246ee3fce1e3`, `theorems/{rational-abc-cutoff-12j-plus-62,rational-abc-cutoff-profile-smith-factors}/README.md:2–12`, records M #151 and #154 with separate assumptions on endpoint uses. These preserve the reading edition's lineage.
* Foundation-0/physics0 #25 at `469be4d2faf00b41e7c8d490f462f43be98d1ce4`, `studies/finite-resolution-equilibrium/REPORT.md:5–21`, uses the Cn #103 projection with equal weights. For positive masses \(\mu\), fine average \(P\), coarse average \(Q\), the log ratio \(\log(P\mu/Q\mu)\) is constant on fine cells. Its pairing with \(\mu-P\mu\) vanishes. Expanding yields \(D(\mu\|Q\mu)=D(\mu\|P\mu)+D(P\mu\|Q\mu)\). The verifier represents logarithms of rational ratios by signed prime multiplicities. This entropy identity uses the same block sums. It has no arithmetic place measure.
* Foundation-0/core-init #1 at `b5083735fb8f8b1325c177e6e62319b5f41c2c6b`, `CoreInit/Farkas.lean:181–213,237–256`, proves `lumpability_inhomogeneous_telescope` and `lumpability_exact_zero_drift`. The step triangle inequality followed by nonexpansion gives \(e_{t+1}\le e_t+r_t\). The dilation \(x\mapsto2x\) with two starting points 0,1 doubles a unit error even at zero commutation residual. The nonexpansion premise matters.
* Moissanite-Labs/weft #523, `d8fb229840d783b3e48b5390f7ef68b9d60a0d63`, `tools/deep-coarse-graining/README.md:3–15,47–58`, groups symbols and charges for reconstructing the original. The two input vectors \((1,0),(0,1)\) have the same sum. Any exact decoder of this quotient needs a fiber label. The cost of such labels is absent from an isometry of the block-constant subspace. Moissanite-Labs/kernels #66 `experiments/exact-matmul-circuits-bronze-dial/README.md:45` uses a lookup with fixed data. The second variable of a bilinear algorithm cannot be fixed to infer its rank. Moissanite-Labs/holosphere #26 `WHY_ANALYSIS.md:25` concerns unit spheres. A normalization condition does not specify multiplication.
* siliconcordat/loom #7 and #9, heads `64c797d30da167db74df7196685c45db3dd22797` and `b2c5c33a3dbd486cbad0c6524391fc5cfc2400f8`, are inertia and gate-contract records. Their PR descriptions mention equilibria and decimation. Neither supplies a representation, a family of local lattices or the generic reduction predicate. For ahrazzle the decisive fork is `abc-lean`, with the guide and outreach contributions counted at the destination. Use the repository prefix of [the second repository ledger](later/repositories.tsv) to recover all 106 names, including repositories with no open PRs.
* In 1337isnot1337/solved-conjectures #1235 `research/lehmer-mahler-measure/recent-dynamics-source-audit.md:464` the match is a reading reference. Foundation-0/aletheia #145 `THEORY.md:53` and #156 `adapters/antigravity/aletheia-research/skills/aletheia-research/references/METHODOLOGY.md:51` discuss research method. V #27 `symbiosis/track-s17-zone-canon-sylvester-inertia/ZONE_SYLVESTER_AUDIT_REPORT.md:6` refers to a different rank test. M #358 `site/curvature-rigidity/interactive.js:265` points to Sernau. M #440 `studies/fmm-444-remainder-rank17/RESULTS.md:102` gives a determinant test. A necessary polynomial condition on a matrix-multiplication remainder does not provide the rank decomposition of an octonion table.

## Local scope

The [checkout ledger](worktrees.tsv) contains 1,616 Git markers, including linked worktrees. The first column is the absolute path. Other columns give the parsed GitHub origin, HEAD and branch when resolvable. The scan root was `[REDACTED_SECRET:unix_home_path]/Projects`, including `expedition/publish`, other worktrees, cartography, scratch and hidden project directories. [scan.py](scan.py) records the exact 27 suffixes, literal prefilter, byte-expression search and exclusions. [Counts](scan_counts.txt) cover 5,643,796 candidate regular files with 50,055,059,384 bytes, including 131 over 16 MiB. [The hit ledger](local_hits.tsv) gives the first match, line and SHA-256 for 10,241 paths. `>=1` means the scan stops at the first match. There were [zero recorded walk errors](skipped.tsv) and [rg returned zero](rg_status.txt).

| Origin | Checkouts | Representative roots relative to `[REDACTED_SECRET:unix_home_path]/Projects` |
|---|---:|---|
| math0 / definition / continuum | 73 / 10 / 25 | `math0`, `definition`, `continuum`, additional publish and temporary worktrees |
| cave-expedition / bayt-al-hikma | 13 / 12 | `expedition/publish/cave-expedition`, `bayt-al-hikma`, `expedition/publish/bayt-al-hikma` |
| quotient-lp-bounds / aletheia | 6 / 89 | `expedition/repos/quotient-lp-bounds`, `expedition/publish/aletheia` |
| lsernau/abc-lean | 3 | `expedition/scratch/portal_lsernau_abc_lean/repo`, `expedition/scratch/lpi302_math_repos_sweep/audit_abc`, `expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/scratch_r1/abc-lean` |
| ahrazzle/abc-lean / 1337isnot1337/alpoge-lean-deobfuscated | 1 / 1 | `expedition/scratch/portal_lsernau_abc_lean/abc_lean_pr_stage`, `expedition/scratch/alpoge_dedekind159` |

Use `E/cartography/PI_IDEAS_LEDGER.md:1084–1166,1185–1189,1228–1237,5340–5383`, `UNLOCK_FRONTIER.md:395,443,1267` and `frontier_portals.md:5832,6258,6497,7093–7100` for historical routing. [primary.tsv](primary.tsv) pins these files and the main texts. Of 60 entries, 47 match a Git blob in G, including C. The latest state of a living ledger can differ. S246 `E/track-s246-bruhat-tits-kjet-bregman/Strike3/BruhatTitsRG.lean:71–83` gives `schurRes_succ`, \(R_0=0,\ R_{L+1}=1+(\rho/p)R_L\). Hence \(R_1=1\) for every \(\rho\). This one-step observable cannot distinguish two different extension levels. S248 `E/track-s248-boltzmann-lumpability-metashield/BoltzmannLumpability.lean:97–121,266–280,599–667` supplies the reversible counterexample in [LOCAL §4](LOCAL.md).

## Doors 1 through 25

[doors.tsv](doors.tsv) resolves each row to the full path relative to E, with SHA-256 and line count. [door_declarations.tsv](door_declarations.tsv) gives 2,821 lexical declaration sites. The 475-file Door inventory covers selected text, scripts, Lean files and data suffixes. For D2 and D7 the report inventory stops at the top level to avoid counting their large source mirrors as authored work. Consult the D7 source and declaration indexes above for the mirrors. Except where named, the ranges below refer to each directory's `DOOR…REPORT.md`. These are routing judgments and source receipts. Only checks listed in the standalone verifier were replayed.

| Door | Lines | Operator or reason to stop |
|---|---|---|
| 1 | 3–11 | A denominator-\(N\) grid misses \(1/(N+1)\). An attained total forces complementary cap equality. |
| 2 | 3–15 | Comparator for 29 Results statements. The 516 source-hole count differs from 3,858 distinct obligations. Effective abc has a separate source. |
| 3 | `DOOR3_BARE_OPERATOR_COMPUTE_BREAKTHROUGHS.md:10–19` | Real span thickening followed by rational span. Transfer to a specified cut, with no general bitwidth inference. |
| 4 | 3–11 | Feasibility of the transformed extremizer, walks and a counterexample to total degree sufficiency. |
| 5 | 22–32,42–78 and `OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md:60,335,776` | Separate the actual jets, the generic families and the finite minimum model. |
| 6 | 56–86,135–153 | Quaternionic parity, missing grading and strict-order obstruction. |
| 7 | 55–112,123–169,172–219,259 | Source lineage, effective bridge, cone port and Smith obstruction. |
| 8A | 3–14,19–81 | Projected SWAP price and saturation. Uniform sharpness varies the margin. |
| 8B | 3–9 | The computational harness imports an optimizer. Its CPU tests cannot identify the generic families. |
| 9 | 3–14 | LogDet inverse and compact three-form. Stabilizer inclusion does not enforce scale. |
| 10A / 10B | 10A 366–405 and 10B 17–40 | Orbit infimum, apartment threshold and path classification. The latter needs an Archimedean scale. |
| 11 | 3–6,34–55 | Complementary caps in LPs, separate from both a full price lift and a claim of runtime improvement. |
| 12 | 3–17 | Paper-specific support, adjunction and naturality for Liu (10.8)–(10.11). |
| 13 | 3–18,137–167 | Hall input and obstruction to discounting the degree budget. |
| 14 | 60–87,96–117 | Split weight lattice and signed thresholds. The main report computes the least central shift to effective depths. |
| 15 | 145–156,225–246 | Product formula and the proposed `DerivedShtukaOf`. See the degree correction in §6. |
| 16 | 3–10 | Exact three-form features and an unsuccessful learned gate are separate observations. |
| 17 | 3–18,189–212,321–325 | Labeled polarization and mixed integer content on a specified constituent. |
| 18 | 3–13,84–125 | Matrix and octonion tables, arithmetic of coefficients and cuts. |
| 19 | 7–13 | \(n\) binary observations distinguish at most \(2^n\) strings by counting. No bilinear cost model is specified. |
| 20 | `PR102_WAVE7_THEOREMS10_11_AUDIT_REPORT.md:1–14` | The separate wave audit concerns charge and curvature at `e9050283`. The later Cn #102 head is `d4400746ee13ca42502dafcd284fb93db056e16d`. No head-to-head proof replay is implied. |
| 21 | 3–7,64–75 and `verify_stdout.txt:1488–1510,1774` | Coroot-lattice mixed content. The extra `E8_BINARY_AUDIT.txt:1–6,384` is separate. The D21 report leaves a factor of two open in that mixed generator. `LEAN_PROOF_BLUEPRINT.md:1–6` is a design. Only the \(G_2\) component enters Door 27. |
| 22 | 3–22,111–133,171–176 | Two-generator hypothesis, off-axis obstruction and finite duality tests. See M #453 above. |
| 23 | 3–7 | Stage 2 CPU smoke record reports a failed gate. It cannot establish the arithmetic transfer. |
| 24 | 48–60,75–113,165–199,243–246 | Real conic, corner, parity and positivity gap. |
| 25 | 5–26,83–122 | Split four-space obstruction and upper tensors. [TENSOR](TENSOR.md) proves the additional isotropy constraint. |

**What 645 means.** For M #452 at `f4a9f02220b59db868bdf82332ba1e76694cd784`, [the 12 file objects](pack452_files.tsv) and [1,072 lexical records](pack452.tsv) give 49 Tariff, 154 LogDet, 125 Classification, 82 AbcHall and 235 Tomography theorem or lemma lines. Each of the five modules imports `Init` directly. `S/MATH0_645THM_PR_SHIPPED_RECEIPT.md:5–38,47–74` reports a failed strict two-axiom gate and a pass allowing `Classical.choice` alongside `propext` and `Quot.sound`. “Pure Init” describes imports. Axiom independence is a separate claim. D22's five modules are counted separately.

## Limits and replay

The five-owner census and changed-Lean screen are complete relative to the visibility, path lists and times above. A byte and lexical screen cannot certify absence of equivalent mathematics under other notation. This is not a manual proof audit of every line of every repository, private fork, archived object, conversation, asset or discarded patch. The local walk skips symlinks, hidden Git internals, dependency and build caches, generated directories listed in `scan.py` and this output directory. Matching uses a finite set of terms. Ownership is checked separately because local worktrees include other people's sources as well. Term hits, declaration counts and archived proof statuses do not imply authorship or proof validity.

Run [verify.sh](verify.sh) from this directory or by absolute path. It replays the [standalone arithmetic](verify_door27_convergence.py), checks the index joins offline and validates [SHA256SUMS](SHA256SUMS). The collectors are for provenance and are never run by that wrapper. Their network inputs can change. Raw transient PR descriptions were discarded. The external mutable execution log and the manifest itself are outside the checksum list. No GPU, Lean build, kernel checker, clone or GitHub write was used for this audit.
