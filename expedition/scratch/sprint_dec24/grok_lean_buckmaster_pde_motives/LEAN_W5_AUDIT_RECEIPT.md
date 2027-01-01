# LEAN W5 AUDIT RECEIPT

Auditor: `lean-auditor-w5`
Lean: 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`, Release)
Date: 2027-01-01
Verdict: **ThreeWallScalingBarrier GREEN. OzakiSymmetricTrichotomy HARD REJECT** (`lean` rc 1, no olean, `sorryAx` on the new slice identities).

`leanchecker --help` and `leanchecker -h` were not invoked.

Pool: `host_resource_guard.py --pool lean --min-mem-gib 8 --wait-seconds 900 --exec`. `MemAvailable` at start was 11617936 kB. The 12 GiB pool default was not met on this host during the pass.

## Files

| File | Lines | sha256 | Theorems |
|---|---:|---|---|
| `three_wall_pde/ThreeWallScalingBarrier.lean` | 870 | `e3dc620519aadfbeeb64d35c6fdc014ceb546838a9970d28838fcecf130249f4` | 65 public + 29 private |
| `three_wall_pde/verify_three_wall_pde.py` | 347 | `b9363686854e1d3d716e06953366be60a6054de5eddba42a63c6aa78bb19eeaf` | 0 bare `assert` |
| `ozaki_trichotomy/OzakiSymmetricTrichotomy.lean` | 824 | `11bbc90198e81bea704625efd6bdd9bc4784c6d863dcbff477cb2bd0f0262571` | 65 public + 9 private |
| `ozaki_trichotomy/verify_ozaki_trichotomy.py` | 288 | `e50d241c82b8977027eafef6d57eeb774c51e9b9e4a78fd97be46affb95b6eb8` | 0 bare `assert` |

Source grep of both `.lean` files: no `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or `import Mathlib`. The Ozaki elaborator still inserted `sorry` / `sorryAx` while compiling open goals.

## ThreeWallScalingBarrier — GREEN

```
rm -rf /tmp/lean_w5_threewall && mkdir -p /tmp/lean_w5_threewall
cp three_wall_pde/ThreeWallScalingBarrier.lean /tmp/lean_w5_threewall/ThreeWallScalingBarrier.lean
python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --pool lean --min-mem-gib 8 --wait-seconds 900 --exec -- bash -c \
  'cd /tmp/lean_w5_threewall && lean -o ThreeWallScalingBarrier.olean ThreeWallScalingBarrier.lean'
```

- `lean` exit code: **0**
- stderr: empty
- olean: 1089960 bytes
- `LEAN_PATH=/tmp/lean_w5_threewall leanchecker --fresh ThreeWallScalingBarrier` exit code: **0**

`#print axioms` from that compile:

| Theorem | Axioms |
|---|---|
| `dil_sign_trichotomy` | `propext` |
| `dilExp_strict_antitone_dim` | `propext`, `Classical.choice`, `Quot.sound` |
| `dilExp_strict_mono_alpha` | `propext`, `Classical.choice`, `Quot.sound` |
| `lambda_neg_iff_weight` | `propext`, `Classical.choice`, `Quot.sound` |
| `singular_unbounded_below` | `propext`, `Classical.choice`, `Quot.sound` |
| `cross_zero_of_disjoint` | `propext`, `Classical.choice`, `Quot.sound` |
| `commutator_zero_on_constant_weight` | `propext`, `Classical.choice`, `Quot.sound` |
| `smooth_hardy_lower` | `propext`, `Classical.choice`, `Quot.sound` |

Substance accepted. `forcingPair` is `<force, M v>` for the zone diagonal `zoneMul`. `commutatorAt` is the site of `[M_w, localStep]`, zero when endpoint weights agree, and `commutator_jump_one = 1`. `smooth_hardy_lower` is `RatPair.le` of `-w² Σ g_i²` under `Σ (-w² g_i²) / (1 + r_i²)`.

R4 stdout sha256 `646d0b0df68f64361b6e874d809c0c55e8f2484f9645f98037f073f160e30566` (535 bytes), identical for `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Each rc 0, stderr empty. Receipt ends `checks=561`, `failures=0`, `STATUS=PASS`.

## OzakiSymmetricTrichotomy — HARD REJECT

Same guarded bash, isolated `/tmp/lean_w5_ozaki`.

- `lean -o OzakiSymmetricTrichotomy.olean OzakiSymmetricTrichotomy.lean` exit code: **1**
- no olean written
- `LEAN_PATH=/tmp/lean_w5_ozaki leanchecker --fresh OzakiSymmetricTrichotomy` exit code: **1** (`Could not find any oleans for: OzakiSymmetricTrichotomy`)

`#print axioms` still ran for declarations that closed. `slice_split`, `sym_fold_eq`, and `concat_fusion` depend on `sorryAx`. `oneSlice_lt_loose`, `sumFirst_eq_four`, `dgemm_ratio`, `crt_three`, `centered_unique`, `crt_list`, `centered_unique_list`, and `kulisch_bit_budget` are `[propext, Classical.choice, Quot.sound]`. `symDet_ulpflip` is `[propext]`. `eight_sign_flip` and `six_sign_flip` use no axioms.

Stage-13 numeric bounds in the statements that do compile are unchanged and still match the Julia note (`oneSlice=2622329577952322`, `concatSlice=5244659155904644`, `sumFirst=10489318311809288`, excesses `1482119057068296` / `1482119057068297`, `nmax=131074`). The reject is the new algebraic block, not those constants.

Elaborator errors to fix:

1. `OzakiSymmetricTrichotomy.lean:164:24` — `x + y :: addLists xs ys` is `x + (y :: addLists xs ys)` (`HAdd Int (List Int)`). Write `(x + y) :: addLists xs ys`.
2. `rw [dotExact]` does not fire the recursive equations (L191, L192, L199, L207, L218, L221). Use `simp [dotExact]` / `dotExact.eq_def`. L216: `declaration uses sorry`.
3. L245 and L269 — `omega` cannot distribute `(i + (j + 1)) * β = (i + j) * β + β` or cancel `(i + 0) * β = i * β`. Use `Nat.add_assoc`, `Nat.add_mul`, `Nat.one_mul`, `Nat.add_zero`.
4. L280 — `rw` looks for `2 ^ β * 2 ^ (i * β)` and the goal has `2 ^ β * (2 ^ (i * β) * ...)`. Reassociate with `Int.mul_assoc` before `Int.mul_comm`.
5. L295 and L339 — `rw` does not see `slice_split_from` / `ih` in the goal. Rewrite with the named hypothesis, or `simp` it in before the calc.
6. L367 — `set` is not a tactic in this file. Use `let c : Int := (2 : Int) ^ β` (same for `e`, `f`, `d`).
7. L393 and L396 — `omega` is pointed at the dot equality. `exfalso` from the length mismatch (`simp [List.length_cons] at h`) before any dot rewriting.
8. L758:46 — warning still present: exponent 4196 exceeds threshold 256.

R4 on `verify_ozaki_trichotomy.py` is 3/3, rc 0, empty stderr, stdout sha256 `88bf461e3a8c1b0f54c026dcce030adc093fe0a8f8ca4dd28683a19bf6a5c5c4` (458 bytes, identical across the three modes). Python does not clear the Lean failure.

## Required before Ozaki is green

`lean` rc 0, an olean on disk, `leanchecker --fresh` rc 0, and `#print axioms` of `slice_split`, `sym_fold_eq`, and `concat_fusion` with no `sorryAx`.
