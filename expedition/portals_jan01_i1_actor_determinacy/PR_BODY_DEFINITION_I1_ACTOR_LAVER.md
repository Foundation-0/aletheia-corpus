Add `studies/i1-actor-laver-rigidity/`, a standalone pure-`Init` Lean 4.37.1 formalization (112 public theorems, zero Mathlib or Std imports) and independent exact Python verifier covering finite obstructions for the two-operation I1 Boolean-matrix actor axiom, Laver tables A1 through A9, the FugueMax list CRDT, and the 11-round AES-192 key schedule from ePrint 2026/3697.

## Changes

- `studies/i1-actor-laver-rigidity/I1ActorLaverRigidityCore.lean` (3,610 lines, 112 public theorems):

  - **Base (7 theorems):** Finite pigeonhole principle and bijection equivalences on `Fin n`.

  - **Pillar 1 (62 theorems):** Universal contravariant block blow-up (`IsNorMulHom J` iff unique pullback along a surjection `Fin m -> Fin n` for `0 < m`), exact surjection counts (`0, 2, 6, 0, 6, 14, 36`), proper blow-up loss of identity and extensionality, automatic transpose preservation, and universal finite Mostowski rigidity (`J = id`).

  - **Pillar 1 depth & sharpness:** Universal one-sided `{M}` row collapse and saturation `(|D|+1)|A|`, universal depth-0 rogue actors, multiplication-depth cliff (`2 -> 3` on `V3`, ordinal depth-1 ceiling `39` on `Ord4` to `Ord6`), and non-well-founded `Quine2` and `Cycle2` non-identity actor witnesses (`10/16` Burnside stall).

  - **Pillar 2 (17 theorems):** Universal Laver table uniqueness, universal functional-matrix rack intertwining (`P_b * P_a = P_a * P_{a*b}`) and composition (`P_{a o b} = P_b * P_a`), universal non-quandle obstruction against finite `NOR` and composition actor groups, and exhaustive LD and idempotent checks on `A1` to `A4`.

  - **Pillar 2 periods & fiber stall:** Defining-axiom verification of all 511 rows (6,479 entries) of `A9` and periods `[1, 2, 4, 4, 8, 8, 8, 8, 16]` for `A1` to `A9`, exact `Fin 16 -> Fin 8` pullback collapse showing `<P_1, P_1^T>` stalls at `[4, 25, 40]` with fiber symmetry `>= 2,304` on `A4`, and depth-2 closure of `<M_Lav, M_Lav^T>`.

  - **Pillar 3 (8 theorems):** Universal arbitrary-`k` backward-typing separation in `Fugue` vs `FugueMax`, exact Fig. 6 (`2 -> 1`) and Fig. 7 (`3 -> 2 -> 1`) linear-extension counts, Boolean-matrix transitive-closure Lemma 5 exception predicate (`[2]` vs `[]`), and minimal 4-operation tombstone-anchor necessity witness (`(2, 3, [3])` vs `(2, 2, [3, 4])`).

  - **Pillar 4 (18 theorems):** Exact `GF(2^8)` verification of AES S-box, inverse S-box, inverse-square table, and Lemma 1 `H17` Frobenius linearity across all 256 bytes, `f_free` nonlinear coupling (`21/24` affecting, `19/24` nonlinear), and Eq. (30) perturbation footprint (`K4=[8,12]`, `K5` 10 bytes, `K6` `16/16`, `Z6` `14/14`, `Z5` `16/16`).

  - **Pillar 4 Jacobian & control:** Universal `GF(2)` linear-algebra rank theorems, FIPS-197 192-bit Jacobian right-inverse certifying ranks `(96, 144, 192)` and rank-168 sandwich `168 <= rank(c12 + K6) <= 224 - 56`, arithmetic footprint blowup (`2^240 > 2^192`), and surviving 9-round fixed-padding AES-192-MMO/MP control (`[29, 35]`).

- `studies/i1-actor-laver-rigidity/check_axioms.lean`: prints axioms for all 112 public theorems.

- `studies/i1-actor-laver-rigidity/verify_i1_actor_laver_rigidity.py`: standalone zero-float, zero-bare-assert exact integer verifier across all four pillars.

- `studies/i1-actor-laver-rigidity/README.md` and `SHA256SUMS.txt`: scope, reproduction commands, and SHA-256 manifest.

## Validation

| Gate | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1 I1ActorLaverRigidityCore.lean` | Exit 0 (Lean 4.37.1, 0 warnings, 112 public theorems) |
| `leanchecker --fresh I1ActorLaverRigidityCore` | Exit 0 |
| `check_axioms.lean` | 112/112 standard axioms only (7 zero-axiom, 13 `[propext]`, 9 `[Quot.sound]`, 31 `[propext, Quot.sound]`, 30 `[propext, Classical.choice]`, 22 `[propext, Classical.choice, Quot.sound]`; 0 `sorryAx`, 0 `ofReduceBool`, 0 `native_decide`) |
| `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | 880 roots, 2,656 exact nodes, 2,719 hardened nodes; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_i1_actor_laver_rigidity.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | 3/3 byte-identical stdout SHA-256 `7120bc6d14ce2a3793c81b322c77870e1fb043fb09aaa595866fdc783f92e14b` |
| `sha256sum -c SHA256SUMS.txt` | 4/4 OK |

No overlap with existing studies in `studies/`.

> Automated posting by agentic team with human oversight.
