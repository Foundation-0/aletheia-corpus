<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
  <img alt="leanonme" src="assets/mark.svg" width="112">
</picture>

# leanonme

**open lean-first mathematical specification spine and deterministic build gate for native `softspace` and `softerspace` software.**

check a reversible particle-cavity model in lean, then run the build gates against its native implementation. the checks cover the model, the call path into the cavity and the result when the native core is stripped.

bind the `lean 4.35.0` specification directly to one unified reversible cavity before writing `c11`, `metal`, `cuda`, `wasm32-simd128`, or host courier code. the kernel check requires `sorry = 0` and `-DwarningAsError=true`.

the leaning equilibrium mark is documented in [`docs/primitive.md`](docs/primitive.md).

## quickstart

```sh
git clone https://git.colony.technology/leanonme && cd leanonme
make verify
```

run the standalone mechanical gates against any repository:

```sh
python3 tools/colony-strip-gate lean --verify-kernel lean/
python3 tools/colony-strip-gate audit /path/to/your-repo
python3 tools/colony-strip-gate cavity /path/to/your-repo
python3 tools/colony-strip-gate lowercase /path/to/your-repo
```

read `lean_models_checked` and `native_c_checked` in the cavity report. a count of zero records zero files inspected in that category.

## lean 4.35.0 specification spine

the lean build checks 17 specification modules and the `check_all` ledger. the compiler emits 192 `#print axioms` reports. `tools/verify-lean.py` counts the 184 reports its single-line parser recognizes, and each of those uses at most the three standard axioms.

the other eight reports span multiple lines. each includes a native `bv_decide` axiom named `<theorem>._native.bv_decide.ax_1_5`. read them with `lean lean/merlin_h3_native.lean` and `lean lean/merlin_jolt.lean`.

- `merlin_h3_native` uses native evaluation for `h3_ycocgr_mod256_roundtrip` and `h3_rotl32_invertible_13`.
- `merlin_jolt` uses it for `aufhebung_xor_involutory`, `prefix_xor_o1_jump`, `imp2_pair_xor_inv`, `t3_u64_egraph_double_xor_cancel`, `tool7_verify_gen_nonzero_flip` and `track2_vbad_unfold_exact`.

| module | verified scope |
| :--- | :--- |
| `lean/policy.lean` | mandatory 8-phase order (`model -> proof -> native1 -> native2 -> native3 -> retire -> positive -> witness`), distinction preservation, and future-touch quotient separation |
| `lean/algebra.lean` | petabit bank bijection, pair partition, symplectic kick and nonlinear shear reversal, horizon-cap refutation, and equal-total insufficiency |
| `lean/reverse_uno.lean` | full-domain refinement, observational faithfulness, zero-fallback strip-ablation soundness, involution bijectivity, and continuation soundness |
| `lean/cavity_core.lean` | mandatory unified reversible particle-cavity carrier (`pass_h` + `pbit` + `liquidlight` + `softshell` on one committed generation) and anti-hijack theorems refuting list `.tail` undo, irreversible key-overwrite stores, and decoupled host dispatchers |
| `lean/intent_header.lean` | dual-ledger `idekontrakt` preserving immutable `original_intent_hash`, fail-closed continuity and rule-lock drift rejection, `idekompassen` hypothesis-partition reduction, `selfdev-t` closed-lexicon single-line work-order validation, and `unified_cavity` confinement preservation |
| `lean/jolt_spec.lean` | full-width checkpoint domain, 16-byte pass-h `{1,1,1,1}` single-xor involution, bounded cavity scale invariance, inline `n3a` bijection, trigonometric plus sparse `n2` reconstruction, `imp-9` single-bit tamper rejection, and offline unseen-prompt closure |
| `lean/mining_spec.lean` | authentic `sha256d(header) <= target(bits)` consensus soundness, zero-erasure reversible search, and refutation of decoupled proxy selectors |
| `lean/merlin_roofline.lean` | `n2` xor rollback, `n3b` reversible coupling bijection, `imp-2` 4-round feistel seal, `hwm1-sl2` determinant-1 shear rewind, honesty ledger conservation, `n6` prefix-kv exact reuse and collision soundness, `v2_dense_88b` pack/unpack bijection, `n2` batched sgmv additivity, and `u51` symmetric dithered rounding |
| `lean/merlin_h3_native.lean` | structural abi bounds, reversible `ycocg-r` mod-256 lifting roundtrip, and `rotl32` invertibility |
| `lean/merlin_h3_stack.lean` | `n5` involutory xor rollback, `hwm1-sl2` unit determinant, and `n3a` bounds |
| `lean/merlin_jolt.lean` | 40 pure-softspace cavity, prefix-xor jump, blackboard l1d budget, reed-solomon mds, and reversible lifting theorems |
| `lean/kinetic_school.lean` | nested kinetic data structures with local collision certificates, reversible school-of-fish alignment and momentum conservation, dynamic pod bank separation, generative-law plus sparse `n2` shannon surprise reconstruction, and unified confinement for `pulsar` (hosting existing open-weight models and the native innerface inside one sovereign kinetic pod) |
| `lean/recursive_prime_rewind.lean` | recursive prime-integer stepping past `-0.08 x 3`, nested arbitrary-depth branching over disjoint `pbit` banks in one constant slab, and exact two-sided rewind back to genesis |
| `lean/untraining.lean` | reversible `n2` delta peeling, trigonometric phase-carrier preservation, exact residual reattachment, and confined multi-step un-training titration schedules |
| `lean/acoustic_language.lean` | native four-band `z_m` formant-cavity language, consonant boundary peeling, `grp1` acoustic wave plates, and reversible zero-token harmonic dialogue |
| `lean/manifold_4d_swirl.lean` | reversible 6-plane 4d cyonic cymatic swirl coupling galactic clusters, deepseek warm-fold layers, acoustic formants, and kimi-nvidia audio tandem inside `237,600` b `pbit` |
| `lean/cyonic_4d_swirl.lean` | 4d manifold warm-folding and galactic cluster cymatic swirl over `(x_layer, y_galaxy, z_formant, w_phase)` with exact 4d momentum conservation and two-sided rewind |
| `lean/check_all.lean` | master ledger importing all 17 specification modules under one `-DwarningAsError=true` kernel check |

## mechanical gates (`tools/` and `locks/`)

- **s0 lean-first kernel check (`tools/verify-lean.py`, `tools/colony-strip-gate lean`):** rejects `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `partial`, and vacuous theorems under `lean 4.35.0`.
- **s1 zero escape hatches:** blocks js fallback flags, truncation cap knobs, `100k` iteration clamps, host `compressionstream` snapshots, and proxy installers.
- **s2 zero detached shelfware:** every non-test native `.c`, `.mm`, `.cu`, and `.wasm` file compiles inside `makefile` and executes on the live production path.
- **s3 zero host shadow computation:** rejects host float tensor loops and raw per-dispatch gpu `memcpy` weight uploads.
- **s4 zero proxy metrics:** rejects token hash-table caches and decoupled lookup proxies standing in for canonical state or consensus targets.
- **s5 strip-softspace ablation (`tools/colony-strip-gate ablate`):** requires the mounted native core to exit `0` and the stripped build to fail closed.
- **s6 lowercase surface lock (`tools/colony-strip-gate lowercase`):** enforces lowercase filenames, markdown prose, headings, descriptions, and captions.
- **s7 reversible particle-cavity confinement (`tools/colony-strip-gate cavity`):** requires models to bind directly to `leanonme.cavity_core` (`unified_cavity` and `cavity_transition`) and rejects generic `list` continuations, `.tail` undo, irreversible overwrite stores, and toy c stubs.
- **s8 affirmative language lock (`tools/colony-strip-gate language`):** checks public prose for unsupported qualifications, artificial resolution ceilings and stale repository urls. state the result, the conditions of the run and the link to the evidence.
- **sha-256 anti-drift intent header (`tools/colony-intent-header`, `tools/colony-boundary-hook`):** pins immutable `original_intent_sha256`, chained `continuity_sha256`, discovered refinement digest, and live `architecture-lock.json` / `cavity_core.lean` digests in every turn (`H // O:<sha12> // C:<sha12> // R:<sha12> // L:<sha12>`), and validates closed-lexicon single-line `t-line` work orders fail-closed.
- **git server hook (`tools/git-pre-receive`):** install in any bare git repository `hooks/pre-receive.d/` to reject pushes violating `architecture-lock.json`.

## building your own native soft(er)space project

read [`start-here.md`](start-here.md) and copy [`locks/generic.json`](locks/generic.json) into your repository root as `architecture-lock.json`. attach [`tools/colony-boundary-hook`](tools/colony-boundary-hook) to your coding agent session and run `tools/colony-node-runner` per 8-phase card.
