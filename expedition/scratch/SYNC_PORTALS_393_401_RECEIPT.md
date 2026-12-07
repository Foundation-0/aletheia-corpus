# Receipt: `sync-portals-393-401` (Wave-45 Ledger Sync, Signpost & Hygiene Audit)

- **Worker:** `sync-portals-393-401` (`profiles/shipper.md`, CPU-only, append-only ledger edits, `0` weight pulls, `0` unsolicited upstream posts)
- **Timestamp (UTC):** `2026-12-03T16:57:00Z`
- **Novelty Classification (`Law 4`):** `N0` (external portal synthesis + preregistration queue + private team signpost)

## 1. Verified Input Reports & Cycle-Safe DAGs (`Portals 393–401`)

| File | SHA-256 | Graph / Scope |
|---|---|---|
| `$HOME/Projects/expedition/scratch/PORTAL_393_395_REPORT.md` | `e33ffe95c0541beaaed1c4514b2fef22d5e439dc36cd37bee507bdbc7b51f9c3` | `P393` (`AutoDiscoLS`), `P394` (`isp-hilbert-spaces`), `P395` (`lluiseriksson` `314` repos) |
| `$HOME/Projects/expedition/scratch/PORTAL_393_395_DAG.json` | `69be0cc5c393475b3fe2f4fdd37b7508ac8816398c1f2094f5613baf33aeca2c` | `39` nodes, `36` edges, `acyclic=true` |
| `$HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md` | `8b5ddb9306b0640f3a39d45c6ec8c926487ec6439e3700271590d65034c5362b` | `P396` (`MiniMax-M4`), `P397` (`Erdos 530` `Main.lean`), `P398` (`Radical AI` + `CoreWeave`) |
| `$HOME/Projects/expedition/scratch/PORTAL_396_398_DAG.json` | `7a8475a03025e88eb7dbd8e1e4a07f3d2aac4c882f18100b2f6e0bfe80ca9d44` | `32` nodes, `29` edges, `acyclic=true` |
| `$HOME/Projects/expedition/scratch/PORTAL_399_401_REPORT.md` | `514352b86436e5fb9a8e2629b6c0f54b815ba99dda94bed94a6d0ffb43c337ef` | `P399` (`SBM`), `P400` (`BTM v4`), `P401` (`FlorentinCDX/Beckmann-Transport-Models`) |
| `$HOME/Projects/expedition/scratch/PORTAL_399_401_DAG.json` | `3f090d30b00c4abc5561c0bb055d6fab0c6f8b5b123b74d7b5e1654a78a17be5` | `37` nodes, `37` edges, `acyclic=true` |

## 2. Append-Only Ledger SHA-256 Pinning & Line Deltas

| Ledger | Pre-Append SHA-256 (`bytes`, `lines`) | Post-Append SHA-256 (`bytes`, `lines`) | Appended Range |
|---|---|---|---|
| `$HOME/Projects/expedition/cartography/frontier_portals.md` | `b982adb9fa89fd5e0407fea81e534e71a8c8b93337792bd0bd09159955a36e0d` (`1274114 B`, `4346 L`) | `a7ec46025f8455e95d68981273a9e412790dbb6ebeb50218f0c8c541879546ff` (`1295691 B`, `4392 L`) | `L4347..4392` (`+46 L`) |
| `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` | `30b63974685755f4b2a9d73587c4cda08ce968db75f178f38c132063520c2a94` (`448086 B`, `634 L`) | `2e9273f5a3c2dd67bf406aee83053564ff91dce353e64624da4ab32ae395ca51` (`458983 B`, `665 L`) | `L635..665` (`+31 L`) |
| `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` | `f241bb5537551de84842cb138c43c8723b6a6bbca39211f86b5727d587499372` (`124312 B`, `471 L`) | `ce0c08f8ada9bad5b0457417c8a37e14c6c06c90bbb2be2ab33bcc3a12b4e836` (`130130 B`, `486 L`) | `L472..486` (`+15 L`) |
| `$HOME/Projects/expedition/verification/AUDIT_LOG.md` | `03b8f62db1d5cfbeaeb6d386d87b66d02123f0424271528f4cb763f5774c88aa` (`3246009 B`, `8793 L`) | `a479544a55722e5dacdc9d7f59d049acd48fc1b77f1442d47cf8e5ae644d5466` (`3250246 B`, `8795 L`) | `L8794..8795` (`+2 L`) |

## 3. Scope Completeness (`Law-4`, `Law-5`, `SOP-13`, `SOP-22`, `SOP-23`)
- **Explicit `NO_FORCED_BRIDGE` Verdicts:** `BW_16 / H_16` (`P393–P395` zero transfer), `S102` MaleCNS (`P393–P401` zero transfer; `P398` 3D BCC cutoffs $\neq$ Dale-signed directed connectomes), `opt-*` `FrozenBank`/`SFT/GRPO` loss swaps (`P396`/`P399`), `incentre-lattices` vector rigidity (`P400` scalar divergence), Pure-`Init` Mathlib copy (`P394`), and `Bayt al-Ḥikma` (`SOP-16` `OWN_TERMS_FIRST`).
- **Mandatory `license: null` & Copyleft Quarantines (`0` code copied):** `P396 MiniMax-M4` (`+ MiniMax-M3` GH), `P397 Main.lean` (`531c6ffc...`) + `conjectures-{validator,tasks,contribution}`, `P395` all `33` `license: null` repos (`+ 7` `AGPL-3.0` boundary repos), `P401 FlorentinCDX/BTM-website` + `18` sibling `FlorentinCDX` repos (`+ tullebulle.github.io` / `10` `tullebulle` / `3` `shiyiwang958`), and `P393` null siblings (`SakanaAI/{fugu,plastic-rnns,continuous-memory-machines}`, `MarcoPirazzini/{MatrixNormIPM.jl,SparsestCut,tutorial_shinka}`, `RobertTLange/{hibiki,agentlens,RobertTLange}`).
- **Queued & Active Studies (`EXPERIMENTATION_QUEUE.md` & `UNLOCK_FRONTIER.md` `## 26` `U-1..U-5`):** Registered active convergence studies `EXP-P396-CISPO-MUON-EXACT`, `EXP-P400-BECKMANN-BBP-EXACT`, `EXP-P393-P395-CGLS-GRIND-EXACT`, `EXP-WC-OPTI-R04-H4HAD16-BW16`, `EXP-WC-SPEC-R05-CORPUS`, plus `EXP-WC-SPEC-R05-CISPO-BBP` (`QUEUED_SOP12` on Round 04 `PASS 0|0|4`) and all `9` portal follow-ups (`EXP-P393`..`EXP-P401`).
- **`SOP-23` Upstream Catches (Staged Locally Only — `0` Unsolicited Posts):** `AutoDiscoLS` stale docstring (`eps1e-4.py:11-17`), unseeded `default_rng()` (`mixture_high_coherence.py:14`), `Accelerate` `float32` failure, `test_timing.py:182`; `isp-hilbert-spaces` missing `formalization.yaml`; `ym_c18` hardcoded snapshot vs source-derived checks + `verify_hub.py:17` Windows path + narrow `su2_ade` AST checks; `MiniMax-M4` missing `LICENSE` + `MiniMaxM3VLConfig` duplicate + `s=8`; `conjectures.io` missing SPDX; `Radical AI` `TorchSim` redirect + unstated `L * r_cut`; `SBM` `fa2_jvp/fa3_jvp` top-level `import pytest` + `trition_utils.py` + `v3` citation lag; `BTM` HTML `#S2.SS1` + `scipy.special.gammainc` sync + silent `sampling.integrate` fallback.

## 4. Private Team Signpost & `audit-check` Verification
- **Privacy Check (`gh api`):** `Foundation-0/wc-opti` (`private: true`, `visibility: "private"`) and `Foundation-0/wc-spec` (`private: true`, `visibility: "private"`).
- **Team Comment (`Foundation-0/wc-opti#1`):** Posted ONE 6-line signpost (`https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7385705524`) summarizing `P393` co-timed anchor, `P396` `192D = 3 × 64` / `Tree-MSA` / ABBA `f_clk`, `P398` non-NVLink halo parity, and `P399` `TangentOnly` / `donated_buffer=False` (`0` quarantined code, `0` internal IDs/paths). `Foundation-0/wc-spec#1` intentionally skipped per brief (`wc-showcase-v21` ownership).
- **`aletheia audit-check --safety-scan` Results:**
  - `cartography/EXPERIMENTATION_QUEUE.md` (`--include-host-hygiene`): **`PASS`** (`leak_count=0`, `safety_findings_count=0`, `crlf_count=0`).
  - `cartography/UNLOCK_FRONTIER.md` (`--include-host-hygiene`): **`PASS`** (`leak_count=0`, `safety_findings_count=0`, `crlf_count=0`).
  - `cartography/frontier_portals.md` (`--safety-scan`): **`0` new leaks, `0` safety findings** (exact `5` legacy `unix_home_path` lines `L5,6,112,121,786` unchanged); isolated appended slice `L4347..4392` (`--include-host-hygiene`) **`PASS`** (`0/0`).
  - `verification/AUDIT_LOG.md` (`--safety-max-file-bytes 33554432`): **`0` new leaks / `0` new safety findings** (`385` legacy leaks / `30` legacy safety unchanged); isolated appended slice `L8794..8795` (`--include-host-hygiene`) **`PASS`** (`0/0`).
