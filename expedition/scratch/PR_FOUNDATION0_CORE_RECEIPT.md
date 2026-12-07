# Foundation-0 Core Public Repo PR Receipt (`PR-05..PR-10`, `PR-13`, `PR-14`)

- **Generated (UTC):** `2026-11-30T00:24Z` | **Agent:** `pr-foundation0-core` | **Policy:** `SOP-14` / `SOP-15` (`0` Claude, `0` GPU, `0` `--draft`/`--admin`/`--force`, `0` duplicate `codeql.yml`, `0` edits to `feat/sidon-gramian-heritage-lean4` / `PR-01` or source track directories)
- **Target Repos Audited Public (`isPrivate == false`):**
  - `Foundation-0/math0` (`code-scanning/default-setup == "not-configured"`, existing `.github/workflows/codeql.yml` on `main` preserved untouched)
  - `Foundation-0/aletheia` (`code-scanning/default-setup == "configured"`, `0` `codeql.yml` added, `test_28` & `twin_contract.json` satisfied)
- **Breakthrough Tracker Updates (`SOP-15`, zero internal IDs):**
  - `Foundation-0/math0#54`: https://github.com/Foundation-0/math0/issues/54#issuecomment-7265143784
  - `Foundation-0/aletheia#110`: https://github.com/Foundation-0/aletheia/issues/110#issuecomment-7265234063
- **Cleanup & Helper Termination:** All `f0core-*` staging dirs under `$HOME/.cache/pr-stage/` deleted (`0` remaining); both helpers (`f0core-math0-a`, `f0core-math0-b`) killed post-integration.

## Summary PR Table (`8/8` Non-Draft, `MERGEABLE`, Zero Internal IDs)

| Plan ID | Source Track | Target Repo & PR | Feature Branch -> `main` | Head Commit SHA (`-s`) | Pure-`Init` Lean `4.36.0` | R5 Controls | CI & CodeQL Status | Certificate `payload_sha256` |
|---|---|---|---|---|---|---|---|---|
| **PR-05** | `S224` | [`Foundation-0/math0#60`](https://github.com/Foundation-0/math0/pull/60) | `feat/coxeter-600cell-rope-epijepa-lean4` | `03b0ea272be6d864d1a68f7956c556968a370310` | `24/24` `[]` (`Coxeter600CellHopfEpiJEPA`) | `30/30` | `15/15` GREEN | `f0665499ff4f3ff97bf0ba9e40e777ef002515bcef138abb021a397bd18d4127` |
| **PR-06** | `S211` | [`Foundation-0/math0#64`](https://github.com/Foundation-0/math0/pull/64) | `feat/hypersphere-tensors-torus-lean4` | `e81a1b33685b17792a6e21c2259bd839f1320f3d` | `22/22` `[]` (`HypersphereTensorsTorus`) | `20/20` | `15/15` GREEN | `98af5615f8d332d0742e0ec026c7056c1eaf192100334293abd580461e2ebda3` |
| **PR-07** | `S212` | [`Foundation-0/math0#66`](https://github.com/Foundation-0/math0/pull/66) | `feat/strongly-poly-lp-parity-lean4` | `375d548ec2785783c4ed9a5cdb3402025390995a` | `20/20` `[]` (`StronglyPolyLPAndParity`) | `20/20` | `15/15` GREEN | `f303757e597ade805de9513d97af7685119b537f40f0d2a910882eb49390baba` |
| **PR-08** | `S218` | [`Foundation-0/math0#63`](https://github.com/Foundation-0/math0/pull/63) | `feat/mesanet-2dca-lean4` | `7437f22550ba28fce7f4e862188aedaf9e465a6e` | `20/20` `[]` (`MesaNetAnd2DCA`) | `24/24` | `15/15` GREEN | `36fc8ee4ecb1c11e6a3680c7ffc1aaa318d72a982aaf97c86811ce700b3a5d30` |
| **PR-09** | `S226` | [`Foundation-0/math0#61`](https://github.com/Foundation-0/math0/pull/61) | `feat/zset-incremental-coc-lean4` | `ec6a432c0f00450ad49bda8d7799e11378c58d5a` | `24/24` `[]` (`ZSetIncrementalAndCoC`) | `24/24` | `15/15` GREEN | `76916fc27fae9e745caabcbbf71bd1380d235b43225c19d9a4338f41faf68330` |
| **PR-10** | `S228` | [`Foundation-0/math0#62`](https://github.com/Foundation-0/math0/pull/62) | `feat/echelon-delsarte-schur-lean4` | `6e8bd71b488823a740576f0309990de00b0150f1` | `24/24` `[]` (`EchelonDelsarteSchur`) | `28/28` | `15/15` GREEN | `c4ce7e1a86e87572f765db8e10e8b248054e843c20233170b788c6c72f13ee86` |
| **PR-13** | `S213` | [`Foundation-0/aletheia#138`](https://github.com/Foundation-0/aletheia/pull/138) | `feat/study-rlvr-info-bounds` | `04ea9c7bbff50588a10b1717749e1680b619a549` | `20/20` `[]` (`RLVRInfoBounds`) | `20/20` | `3/3` RLVR Study CI + `5/5` CodeQL + `2/2` twin-coherence GREEN (`0` fail; repo-wide `verify-r4-r5` completing) | `0560a6883456ef1bcdee363c9fa648684397f3df85ff38a5090863b048a44166` |
| **PR-14** | `S226+S228+S218` | [`Foundation-0/aletheia#139`](https://github.com/Foundation-0/aletheia/pull/139) | `feat/study-zset-coc-tbsda-audits` | `6b5c9b9c28445ffae6f3f503a1bf57d9af4ac081` | Pure-`Z/Q` gates (`0` floats/Div/Pow/assert) | `20/20` | `18/18` GREEN | `608794a586a4926fc58f4a2e5a8ad35b15d42d560075fead2ff3894112576281` |

- **Total Pure-`Init` Zero-Axiom Lean `4.36.0` Theorems Promoted:** **`154/154`** (`0` Mathlib/Std, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, every module verified live via `lake build`, `lake env leanchecker --fresh`, and `VerifyAxioms.lean == axiom_audit.log`).
- **Total Adversarial R5 Controls Promoted:** **`186/186`** killed across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical runs.

## Per-PR Artifact SHA-256 Manifest & Gate Verification

### PR-05 (`Foundation-0/math0#60`, `studies/coxeter-h4-600cell-rope-epijepa/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` `PASS` (`13/13` + workflow); `lake build` + `leanchecker --fresh Coxeter600CellHopfEpiJEPA` + `VerifyAxioms == axiom_audit.log` (`24/24` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I` `--test` & `test_coxeter_600cell.py` (`19/19`); `git merge-tree` `10a0ff1dd169` (`RC=0`); `15/15` CI + CodeQL GREEN.
- **File SHA-256s:**
  - `Coxeter600CellHopfEpiJEPA.lean`: `a341f928c70644c212ebd599aa3bfb402702f2e565514d37e48c0e341530bfae`
  - `Coxeter600CellHopfEpiJEPA/Poly.lean`: `00f72243dec428bee441d5c675ad6789c159a096e7739a050677113bcffeed75`
  - `VerifyAxioms.lean`: `a8360af78b1ed7e6af4e11db6fcdac69fcf9a6c94d2aa3c24031277cdf3cc3d1`
  - `axiom_audit.log`: `a3c7fbc43fe6310ed284dc08b8cc56458d874a14911f7218c1086396bc6e8135`
  - `verify_coxeter_600cell.py`: `7dd83207e21bae584b7aad2cad0fa733271b58088e410b1c976c318c0e5c1f16`
  - `test_coxeter_600cell.py`: `9de8c378b2300a3b182bf2a4b96c1c088a6f01f21520997c6223eda282773dc9`
  - `coxeter_600cell_spec.md`: `2096eb5e8f0e4011b41c2cffcc76db177462495198a4f482c7f6501de72f35aa`
  - `coxeter_600cell_certificate.json`: `b26285540217de14d21faeeab1e9f9c3e9322b28106299e51e254b8ead3d5f7c`
  - `REPORT.md`: `430be2cc96021c235efc88cb1b60376fdc84853a1ac85166df545618e13e3d2a`
  - `README.md`: `ad0408824a4f9f2fdc0eeafd60cfd5d2b99ddbfe43f6064384a19385d85f76bd`
  - `.github/workflows/coxeter-600cell-ci.yml`: `c6ff9e2e25b6878a76fc169ecfba9fc0a97b146ea9ea07cb1d50c19edbfe5fd8`

### PR-06 (`Foundation-0/math0#64`, `studies/hypersphere-tensors-torus/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` `PASS` (`12/12` + workflow); `lake build` + `leanchecker --fresh HypersphereTensorsTorus` + `VerifyAxioms == axiom_audit.log` (`22/22` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I --test` (`7/7`); `git merge-tree` `b20532f8ed55` (`RC=0`); `15/15` CI + CodeQL GREEN.
- **File SHA-256s:**
  - `HypersphereTensorsTorus.lean`: `f28ce140a0dd3bb86ab8f765579b9720257ed7f266b9d5a082548d860cc72bae`
  - `VerifyAxioms.lean`: `2b14c25c916a1b1e6d876f131b318b1b3c0f767652f6622de9259d21985b76f9`
  - `axiom_audit.log`: `dbef1b4244b234e88ffea8db3e0d20c80c84e835e7cd5feba2f2ecacfe4411f7`
  - `biruni_corpus_manifest.json`: `aa2fb25ebeef0e869d69d23d0047f1057945547138d06f7038c92f1778d1ea4f`
  - `verify_hypersphere_tensors_torus.py`: `1fe7e1a713d659679716118fd57d5fac8b92288b6ad223aad2aa2f09481ae401`
  - `hypersphere_tensors_torus_spec.md`: `658035e28d0db59cf423a875494bc304a44d2ae9f5c61d19de4f145caa2408b9`
  - `hypersphere_tensors_torus_certificate.json`: `1beee91d599e03dc6f535d7f47500346dcfc8a1b4a6adf3ee35788d94be2d047`
  - `REPORT.md`: `5fbb811bdc5b46a9e636afddc6028f38d0063cf8bbbc47e08855ead730ba7774`
  - `README.md`: `4c5545467a8c06aa1718dfb550f877f3cb5e0b5e826103bf38cc39dc7af70590`
  - `.github/workflows/hypersphere-tensors-torus-ci.yml`: `47712e5de84e1e8135749d81e2e565ef6da7014dc8db585d787880023a084be8`

### PR-07 (`Foundation-0/math0#66`, `studies/strongly-poly-lp-parity/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` `PASS` (`11/11` + workflow); `lake build` + `leanchecker --fresh StronglyPolyLPAndParity` + `VerifyAxioms == axiom_audit.log` (`20/20` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I --test` (`5/5`); `git merge-tree` `9a7df6add832` (`RC=0`); `15/15` CI + CodeQL GREEN.
- **File SHA-256s:**
  - `StronglyPolyLPAndParity.lean`: `efa87a012b0f12cd0eaa84781e3f43522593fc1d151d81a4346e64cc542cac40`
  - `VerifyAxioms.lean`: `dc9b9d74eacb2b4dbcc71df8bea9cbb13c1cd19b42f0ef28d74f4504a0bdca94`
  - `axiom_audit.log`: `bc16716f5883b61cf01071054c08e3a271dd93712c8f6c0ccd7f40ae9e1b508f`
  - `verify_strongly_poly_lp_parity.py`: `66cd4cf26458031271f6cb4e9aa3e5f517bde1224c137f82e2b667b2aafb1378`
  - `strongly_poly_lp_parity_spec.md`: `a35f51d0169e35a9b8ef5e7e93fe10a04aa010385ba2d845b8c06fad139091b9`
  - `strongly_poly_lp_parity_certificate.json`: `2355ff4682fe8211c0e5a4eac29e156933f38816d66db348ec8ea165a4b81c04`
  - `REPORT.md`: `0b13f5298f5fa0aea00ac0e431f6a82e33c1d19670b2cf8f0bf148039556a8ae`
  - `README.md`: `94c11b6afd9c90b9e6d2d757156b29c257a9b867f8968a2375656b16958d7cbf`
  - `.github/workflows/strongly-poly-lp-parity-ci.yml`: `0339c29be9dad6fafdd26c8e9354ae5a40159283b0e97eb31aeae61a46c93c75`

### PR-08 (`Foundation-0/math0#63`, `studies/mesanet-2dca-cg-obstructions/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` (+ `--lean-audit`) `PASS`; `lake build` + `leanchecker --fresh MesaNetAnd2DCA` + `VerifyAxioms == axiom_audit.log` (`20/20` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I --test` (`6/6`); `git merge-tree` `a3e188c27075` (`RC=0`); `15/15` CI + CodeQL GREEN (run `46326540527` / `46326540466`).
- **File SHA-256s:**
  - `MesaNetAnd2DCA.lean`: `6ceae3f93b852b84a34bfb412a45392662cac07ce44b2b3f8c155706d7d06dd5`
  - `VerifyAxioms.lean`: `e538ccccc062e9ada5c380ec5c156f8f8865724682ca6504ee60921b1cdfa50f`
  - `axiom_audit.log`: `b9f9053f30290908702fcb47927c80fb7da8621091fd7d060dd73ad0b89ff155`
  - `verify_mesanet_2dca.py`: `00c71902714190f147438eeba741a95511059bb6d463f9a87c144ee96bfcf66a`
  - `mesanet_2dca_spec.md`: `1a64db13cd78cc1f768642c5d30f2dfc49ec9d1f22cb7402fbaa1754b27d9bcb`
  - `mesanet_2dca_certificate.json`: `36fc8ee4ecb1c11e6a3680c7ffc1aaa318d72a982aaf97c86811ce700b3a5d30`
  - `REPORT.md`: `388f064686660d5fb98e303cc9771f6c90f538bf6ded3acb580150d37c8073da`
  - `README.md`: `187501824e02030645a9c3531d5f6ce99be05a4bb5cd8a6f4e710976f46dbb43`
  - `.github/workflows/mesanet-2dca-ci.yml`: `1a72cc66ab3ba0fe0b9ac043d3eb74c3bdee9407eea75a9e0dda1cd8835a012b`

### PR-09 (`Foundation-0/math0#61`, `studies/zset-incremental-coc-welford/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` (+ `--lean-audit`) `PASS`; `lake build` + `leanchecker --fresh ZSetIncrementalAndCoC` + `VerifyAxioms == axiom_audit.log` (`24/24` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I --test` (`6/6`); `git merge-tree` `8122d6de8ed4` (`RC=0`); `15/15` CI + CodeQL GREEN (run `46326061161` / `46326061039`).
- **File SHA-256s:**
  - `ZSetIncrementalAndCoC.lean`: `1d9f5fface477696f5b16f5a0e05902f0e20326823030f125b4a3ecb765a5ff0`
  - `VerifyAxioms.lean`: `029c014a393e3e1c550949660b7a917ec7da85cf3747e07f8f715beaa3162603`
  - `axiom_audit.log`: `9d324511ae098526e334e480b022c774d66c92ef78c89a4c44883186521f4c47`
  - `verify_zset_incremental_coc.py`: `ba24fe539fb18a443acc527c9f3f6663c3ec92a5a8c690a57aec1f0db5fb53e2`
  - `zset_incremental_coc_spec.md`: `0f78d2857b861f693e6c92f6a938893ebddafdba5a96becdbf6f9bcee7a5f816`
  - `zset_incremental_coc_certificate.json`: `ac31b9cac915195f145d74368273def11cec028cf8f8452af2f6c99d6d44c838`
  - `REPORT.md`: `9f5c9baaddc0f0b3ea2c321d2f937aa216b676bb7fa4a28d03b418846f04a904`
  - `README.md`: `ddf2fda3d6c42400d3c78fd3b77c8b2043d246e8aa5bdf4364909560dab7fb90`
  - `.github/workflows/zset-coc-ci.yml`: `064aef71d0941a98b4049c3ef0de886b5efc58e0f5f84653bf8c2c6dc9f7cba4`

### PR-10 (`Foundation-0/math0#62`, `studies/echelon-delsarte-schur-lean4/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` (+ `--lean-audit`) `PASS`; `lake build` + `leanchecker --fresh EchelonDelsarteSchur` + `VerifyAxioms == axiom_audit.log` (`24/24` `[]`); `3x -I` bit-identical `--check --json` & `--live-lean --check --json` + `3x -I --test` (`5/5`); `git merge-tree` `6e0bbd81c74e` (`RC=0`); `15/15` CI + CodeQL GREEN (run `46326164343` / `46326164291`).
- **File SHA-256s:**
  - `EchelonDelsarteSchur.lean`: `5db25a2e16ed5aec2b425701a460d408e0eca3371be23e9728efa7ec94931fb9`
  - `VerifyAxioms.lean`: `1dbaec5be6f152dd7a4bcaf7f59c6ce33421a21629a528caeff810e02d50730d`
  - `axiom_audit.log`: `8d88aa6ee689836cffbe895b6add4c28bc86c4f7a57e445e0730434c7485e4fc`
  - `verify_echelon_delsarte_schur.py`: `625aadcae123da48df54af5245ef16dcc244d162b9b0730863da35573c09c21d`
  - `echelon_delsarte_schur_spec.md`: `b84b6f15f1e7c3573b2ab4076bc67782682bf78eff2328bdad47e793a1190099`
  - `echelon_delsarte_schur_certificate.json`: `73d4e99b7ecbe91c062e53ddb9542e4be756d832d950200ebda8030d5850a744`
  - `REPORT.md`: `1bab92ca74079e2473c17f6f28a4345a846c3340d0c92ab1c11c5b1cc13ed899`
  - `README.md`: `aac35fe1821f1a12c585d530b4b28e6a387b27eec640f88f8d5b869fc602e30c`
  - `.github/workflows/echelon-delsarte-schur-ci.yml`: `1a19bd3d4eb986db9e386c04336a3d7a9794f5d5fd0a1c7d8e3de22d2c746e42`

### PR-13 (`Foundation-0/aletheia#138`, `studies/rlvr_info_bounds/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` `PASS` (`13/13` + workflow + repo-wide `825` files / `306/306` `tests/run_all.py` incl. `test_28`); `lake build` + `leanchecker --fresh RLVRInfoBounds` + `VerifyAxioms == axiom_audit.log` (`20/20` `[]`); `3x -I` bit-identical `--live-lean --check` & `test_rlvr_info_bounds_r5.py` across Python `3.11`/`3.12`/`3.13` (`ast.unparse` cross-version digest fix at `04ea9c7bbff5`); `RLVR Information-Theoretic Bounds Study CI` `3/3` GREEN (run `46328222562`) + `CodeQL` `5/5` GREEN + `twin-coherence` `2/2` GREEN (`0` failures).
- **File SHA-256s:**
  - `RLVRInfoBounds.lean`: `5b586ba140b9dcf23b8bbef21678a4a50b5e8d925b35b9ea328bb28ab2dfd008`
  - `VerifyAxioms.lean`: `35518cc2b7c2ec9922137a8aa551e761a40fbfea673d6a260eb03f1e0fbe78ad`
  - `axiom_audit.log`: `d9db5efa6fd48b4bbc51eda7d215b9ab40277ce4ac3f112e66f20470cd16204b`
  - `empirical_lans_anchor.json`: `b0d77733f5341b1c53f37d52ac20b7e6a79a458ef0349d55a2ca668be6f9fdbb`
  - `rlvr_info_bounds_spec.md`: `4f53fa013ec06aee3e0738f1973e36629bcbf1ce6dfcce58f7b74e1ebea55ad6`
  - `verify_rlvr_info_bounds.py`: `4567f4c4426b7a36ce7a6b96b89ad0b1872502ea014213becd5102e111f28739`
  - `test_rlvr_info_bounds_r5.py`: `7be4793308a4f88ecc2233b69edfc89f5e1052f87f9f328e5537b99e00616d94`
  - `rlvr_info_bounds_certificate.json`: `b9616f62d329ecc67f9b2eaa5b4df98e1d019a41ebc520ec94594ab8e168e3f0`
  - `REPORT.md`: `ccdf51b8d16501eb2a0d5be712f5318ae4fc62b01e028829cb962d4327c1d8a2`
  - `README.md`: `b380987a75b0b1554772f58d2b493d77fe720092da5382d2042bc3beed8cc166`
  - `.github/workflows/rlvr-info-bounds-ci.yml`: `d3555bff988fdf9069223706b995131be78838929dc88cd89d9d7e6194dd94d3`

### PR-14 (`Foundation-0/aletheia#139`, `studies/zset_coc_tbsda_audits/`)
- **Gates:** `grep` `0` internal IDs; `audit-check --safety-scan --include-host-hygiene` `PASS` (`5/5` + workflow + repo-wide `817` files / `306/306` `tests/run_all.py` incl. `test_28`); `3x -I` bit-identical `--check` & `test_zset_coc_tbsda_r5.py` (`20/20` R5 killed across Z-set/FK, `0hq/mean` `220`-case CoC + Welford, `-4/3` TB-SDA counterterm, and `LDLT`/`BF16`/Freivalds gates); `git merge-tree` `0e572070afff` (`RC=0`); `18/18` CI + CodeQL GREEN.
- **File SHA-256s:**
  - `verify_zset_coc_tbsda.py`: `92d84531c18f0c9580fdf140103cb7fd562ee19a113a8e002bc366116d0d6143`
  - `test_zset_coc_tbsda_r5.py`: `10138240115c1f280de0a26f398adf566f2f114d2e161bcbe6b782bcb603b4c8`
  - `zset_coc_tbsda_certificate.json`: `2c4cb5f5e964544a540b4fd9be5d8992b7d529488a591b75eae65b0aebc33be3`
  - `REPORT.md`: `5b758e4696d57a34d40c1668279553a270871fbc9761bd76da29747442ad119b`
  - `README.md`: `446c1562d18db695bd3c1ed3a7d6cc98cd17775b27d526ef44628967ee2dbf82`
  - `.github/workflows/zset-coc-tbsda-ci.yml`: `8eaaa8aa833adfe5de4b18af196b910c93e51c703a5bb94e5c56edd9674a55ec`
