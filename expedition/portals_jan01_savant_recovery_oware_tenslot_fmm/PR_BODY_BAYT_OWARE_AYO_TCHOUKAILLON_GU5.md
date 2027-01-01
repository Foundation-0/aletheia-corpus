Add a standalone Lean 4.37.1 (`Init` only) formalization and exact integer Python verifier under `studies/oware-ayo-tchoukaillon-gu5/` covering Akan *Oware* and Yoruba *Ayo* sowing rules, complete 12-pit retrograde endgames (`S = 1, 2, 3`), `K_{2,K}` binary bicycle and `C_12` sandpile contrasts, *Tchoukaillon* solitaire, and Romein-Bal indexing.

## Scope and attribution

- Models codified tournament Akan *Oware* (`2 x 6` board, skip-origin sowing on 12+ seeds, `2/3` backward capture, mandatory feeding, and *Kroo* Grand Slam forfeiture) and solitaire *Tchoukaillon*, citing [Romein and Bal (2002)](https://doi.org/10.1109/MC.2002.1039515), [Broline and Loeb (1995)](https://arxiv.org/abs/math/9502225), and [Rosenstiehl and Read (1978)](https://doi.org/10.1016/S0167-5060(08)70508-9).

- Keeps all five added files self-contained inside `studies/oware-ayo-tchoukaillon-gu5/` with zero modifications to root verifiers or existing study directories.

## Summary of proved results (90 public Lean theorems)

- **Oware sowing, Kroo thresholds, and conservation:** Proves universal seed conservation, non-abelian sowing commutators on 6-pit and 12-pit boards, Grand Slam opponent survival (`cap > 0 -> sumP1 > 0`), the `22 - pit` (`22..17`) two-lap *Kroo* threshold with forfeiture against `(0^5, 1)`, and `21 - pit` legal 10-seed capture against `(0^5, 3)`.

- **Zermelo-Bellman uniqueness and 1-to-3-seed endgames:** Proves universal retrograde certificate uniqueness and endless draw play, then certifies all 12-pit endgames for `S = 1` (`12 = 5W / 7L / 0D` + pit-5 mandatory-feed inversion), `S = 2` (`78 = 24W / 41L / 13D`, `11 + 2` draw split, unique `12`-cycle attractor, transient `(1, 5) -> (0, 7)`), and `S = 3` (`364 = 121W / 179L / 64D`).

- **Bipartite `K_{2,K}` bicycle degeneracy and prime-11 puncture:** Proves `C(K_{2,K}) <= C*(K_{2,K})`, zero `F2` cycle-Gram pairing (`C C^T = 0`), bicycle size `2^(K - 1)` (`dim = 5` at `K = 6`, trivial iff `K = 1`), stride-2 trapping (`4 / 11` mod `12`), `10 / 10` full-cycle strides on skip-origin `11` at `K = 6` (`6 / 8` mod `9`), and integer SNF `P * L'(C_12) * Q = diag(1^10, 12)`.

- **Tchoukaillon solitaire, Broline-Loeb sieve, and Romein-Bal bijections:** Proves seed conservation, harvest inversion, and `n`-move solvability for `W(n)`, matches `b(m)` across `m = 1..27` (`b(27) = 240`), proves `2 | b(m)` for `m >= 2`, brackets `200^2 / b(200) = 10000 / 3183` in `(3141/1000, 3142/1000)`, and certifies `rank`/`unrank` across `S = 1..4` (`1,819` boards) plus `C(59, 11)` and `C(60, 12)`.

## Verification

| Check | Result |
| --- | --- |
| `lean -DwarningAsError=true -M 2048 -j 1 OwareAyoTchoukaillonGu5Core.lean` | Exit 0 (`Init` only, 0 `sorry`, 0 `native_decide`, 0 `ofReduceBool`, 0 warnings) |
| `leanchecker --fresh OwareAyoTchoukaillonGu5Core` | Exit 0 (fresh kernel replay) |
| `lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean` | Exit 0 (all 90 public theorems use only standard axioms or zero axioms) |
| `verify_oware_ayo_tchoukaillon_gu5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0 (`22,064` exact checks, byte-identical JSON `04321343c876`, 0 floats, 0 bare `assert`s) |
| Root `test_verify_all_standalone.py` and `verify_all_standalone.py` | Exit 0 |

> Automated posting by agentic team with human oversight.
