# FINDINGS: `Foundation-0/verge` Launch & `Foundation-0/math0` Physics Fold (Dec 10)

- **Claim & Scope:** Shipped standalone public repo `Foundation-0/verge` (`LPI-24` math retrodiction + live Stage-2 `M9` Lean axiom/DAG auditor) and folded `LPI-25` (`P6 + P11`, `N0/N1` constructive foundations, `measured_live_experiment=false`) into `Foundation-0/math0` via clean PR. Zero GPU, sequential `LEAN_NUM_THREADS=1` (`K-06` safe), `apros` prose (`SOP-24`), `0` internal IDs/host paths/secrets.

## 1. `Foundation-0/verge` (Apache-2.0, `code-scanning/default-setup=not-configured`)
- **Repo:** `https://github.com/Foundation-0/verge` (local `[REDACTED_SECRET:unix_home_path]/Projects/verge`, `main` init `04d9dd2`).
- **PR `#1`:** `https://github.com/Foundation-0/verge/pull/1` (`feat/verge-prereg-and-formal-core`, SHA `be12d60537d3a9918cce546fc2f80e2a827f453b`, `25` files).
- **CI Status:** **GREEN** (`Verge Verification CI / lean-and-python`: `✓ 1m23s`, `0` fail).
- **Breakthrough Tracker Issue `#2`:** `https://github.com/Foundation-0/verge/issues/2`.
- **Lean `4.36.0` (`lean/VergeCore/`, 6 modules):** `65/65` public (`86/86` total user) theorems literal `[]` axioms, `0` warnings (`-DwarningAsError=true`), `leanchecker --fresh VergeCore RC=0`.
- **Exact-Q Engine & 0-Shared-Code Verifier:** `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact `PASS`, `cert_sha256=b61a1bc5ce1011161ca105c8c019f1f4fde7a868a478710b162fcde3f72500b3`, `0` floats, `0` bare `assert`s; `aletheia audit-check PASS (0/0/0)`.
- **Live Stage-2 `M9` Lean Auditor (`verge/lean_axiom_auditor.py`, kernel `findDeclarationRanges?` + `collectAxioms`):**
  - `VergeCore` (6 modules): `86/86` user (`65` pub + `21` priv) `[]` axioms (`3` synth `*.mk.injEq` -> `propext`), `0/60` unused `Prop` hyps, `0/246` unused val binders, `22.686x` intra-DAG, `160.882x` inter-thm EF reuse (`2,795,477/17,376`), peak `lakatos_schur_sharp_dichotomy` `4,998.175x`, top lemma `VergeCore.Z.eq_trans` (`80` sites/`18` thms).
  - `HoneCore` (8 modules): `219/219` user (`202` pub + `17` priv; `9/9` synth) `[]` axioms, `0/120` unused `Prop` hyps, `0/801` unused val binders, `30.150x` intra-DAG, `2,675.750x` inter-thm EF reuse (`157,176,234/58,741`), peak `mzi_cascaded_unitary_norm_preserve` `79,319.211x`, top lemma `HoneCore.Arith.zsub_eq_add_neg` (`100` sites/`44` thms).
  - Adversarial Lean `4.36.0` fixtures: catches `2/2` dead `Prop` hyps, `1/1` dead val binder, `propext` + `Classical.choice`, `DI-1` guard rejects tainted/admits clean, `0` false positives.

## 2. `Foundation-0/math0` Physics Fold (`studies/physics-positivity-lumpability/`)
- **PR `#85`:** `https://github.com/Foundation-0/math0/pull/85` (`feat/physics-positivity-lumpability-lean4`, SHA `4ab5f86e4d1f7f83b24796cfbc37efbbf0209d89`, `11` files).
- **Lean `4.36.0` (`PhysicsPositivityLumpability.lean`):** `28/28` audited domain theorems (`58/58` pub + `5/5` priv = `63/63` user thms via live `M9`, `0/33` unused `Prop` hyps, `0/186` unused val binders, `16.953x` intra-DAG, `12.825x` EF reuse) literal `[]` axioms, `0` warnings, `leanchecker --fresh PhysicsPositivityLumpability RC=0`.
- **Exact-Q Oracle + 0-Shared-Code Verifier:** `3x` bit-exact `PASS`, `payload_sha256=6e1c26c9bb58d61cde4dd3b0d1be85c97c5fa6aa36142200b7d39b5da95ff911`, `4` UV spectra + `8` Farkas/SOS exclusions + `3` reversible chains + `4` capacity pairs + `4/4` negative mutants caught; `aletheia audit-check PASS (0/0/0)`.
- **CI Status:** `Physics Positivity & Lumpability Pure-Init CI` (`✓ 1m14s`) + `CodeQL` (`✓`) **GREEN** (0 failing).

## 3. Bare Form & Falsifier
- **Bare form:** Pure-`Init` Lean `4.36.0` `[]`-axiom kernels + exact-$\mathbb{Q}$ Farkas/RREF/lumpability certificates + kernel-introspected axiom/binder/EF-DAG auditing.
- **Falsifier:** Any non-empty axiom (`propext`/`Classical.choice`/`Quot.sound`/`sorryAx`), `leanchecker --fresh` nonzero exit, 3-mode Python hash drift, or planted dead-hyp/axiom miss on adversarial Lean fixtures immediately fails CI.
