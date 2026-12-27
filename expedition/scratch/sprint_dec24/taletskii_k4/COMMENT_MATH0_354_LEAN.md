Added standalone pure-`Init` Lean 4 (`v4.33.1`, zero Mathlib) formalizations for the connected `k = 4` Taletskii algebraic reductions at commit `9f578e68c4e0` (`studies/taletskii-general-k-fugacity/connected_k4_lean/`).

- **Theorem count and axioms:** `ConnectedK4Obstructions.lean` (`1,894` lines) proves `78` theorems (`39` public, `39` private), with `28` headline theorems checked by `#print axioms`: `0` `sorry`, `0` custom axioms, `0` `native_decide`, and `0` `decide +kernel` (`8` zero-axiom, `6` `[propext, Quot.sound]`, `14` standard three).

- **Closed reductions:** Formalizes the `Phi <= 1` potential, edge identities, `deg <= 3` and pendant-`K_6` elimination (`2 * 68^2 < 97^2`), all-`M` `K_6 - e` insertions (`Phi <= (121/128)^M`), all-`M` `Ring(M*(K_6 - e))` and `Ring(M*K_6)` transfer-matrix pinches, the `|E| >= 4|V|` wall, integer SSSZ cutoff (`delta >= 7`), and `T_4` Bethe `27/16 > 1` with `H_9 + 2L`.

- **Remaining gap:** Proving `Phi(G) <= 1` on 2-edge-connected graphs `G != K_6` with all degrees in `{4, 5, 6}` (in particular `5`-regular cores).

- **Verification:** `lake build ConnectedK4Obstructions` (`autoImplicit = false`, `-DwarningAsError=true`) passed in `3.241s` (`0` errors, `0` warnings). `lake env leanchecker --fresh ConnectedK4Obstructions` exited `0` in `44.128s`, and `SHA256SUMS` matches `8/8`.

- **Python companion:** `verify_connected_k4.py` passed `6/6` positive and `6/6` fault checks identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`a16de5e1bd86`).
