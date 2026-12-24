# FINDINGS — EXP-GROUND0-THEOREM-ACCRUAL-WAVE-1 (2026-12-14)
- **PR:** `https://github.com/Foundation-0/ground0/pull/52` (`feat/accrue-dec14-public-theorems`, HEAD `a09b04776aebac961a1d0544319cd6f72604be95`, `MERGEABLE`/`CLEAN`)
- **CI:** `56/56` active checks GREEN (`48/48` Lean `4.36.0` Kernel Replay, `verify`, `Static Pure-Init & 3-Mode Parity`, `build`, CodeQL `5/5`, `1` skipped `deploy`, `0` failed)
- **Issue `#13`:** `https://github.com/Foundation-0/ground0/issues/13#issuecomment-7712756840` (`0` private repo leaks)
- **Accrual (`+11` public packages, `+25` modules, `+385` public + `+168` private, `90 []` / `295 [propext]`, `36/36` `leanchecker --fresh`):**
  1. `qsqrt7-square-packing-lean` ← `incentre-lattices#123@6358d9fd`: `27` pub (`27 []`), `1` mod
  2. `dual-projection-hadamard-lean` ← `silikernels#35@810f6250`: `20` pub (`+29` priv; `1 []`, `19 [propext]`), `1` mod
  3. `cad-truss-equivariant-dekker-lean` ← `aska-physical/works#42@9869839f`: `35` pub (`+26` priv; `2 []`, `33 [propext]`), `1` mod
  4. `honex24-causal-controller-lean` ← `Moissanite-Labs/hone#22@205aa665`: `40` pub (`+23` priv; `7 []`, `33 [propext]`), `1` mod
  5. `hist0ria-dead-branch-certs-lean` ← `hist0ria#9@37747ea9`: `29` pub (`+21` priv; `3 []`, `26 [propext]`), `5` mods
  6. `qldpc-bposd-wilkinson-tube-lean` ← `math0#111@5da03f8e`: `40` pub (`+9` priv; `14 []`, `26 [propext]`), `3` mods
  7. `yangmills-orthogonal-bootstrap-lean` ← `continuum#64@7a3ae8be`: `18` pub (`+31` priv; `18 [propext]`), `1` mod
  8. `wilkinson-rigidity-guard-lean` ← `rigid-realizations#28@c13ea095`: `107` pub (`+14` priv; `17 []`, `90 [propext]`), `6` mods (computable `IntRing` + `by decide`)
  9. `quantum-bootstrap-hankel-lean` ← `continuum#63@7ba67e6d`: `14` pub (`+4` priv; `3 []`, `11 [propext]`), `1` mod
  10. `binary64-cliff-atlas-lean` ← `continuum#61@d7c8f067`: `26` pub (`+11` priv; `1 []`, `25 [propext]`), `3` mods
  11. `qldpc-weight6-frontier-lean` ← `math0#109@fe4eb8c5`: `29` pub (`15 []`, `14 [propext]`), `2` mods (`omega` -> direct `Nat`/`Int`)
- **Totals in `ground0`:** `48` hosted packages (`85` modules, `8,448` pub + `259` priv: `7,369 []`, `507 [propext]`, `5 [Quot.sound]`, `567 [propext, Quot.sound]`, `0` disallowed); **`14,491`** combined Pure-`Init` Lean `4.36.0` public declarations (`6,043` ledger + `8,448` hosted).
- **Adaptations & Skips:** `math0#107` skipped (`~50` `omega`/`Quot.sound`); `EXP-V4-POWERGRID-KURAMOTO-WORKS-1` (`19:11Z`) noted for Wave 2.
- **Verification:** `3x` Python R4 parity PASS (`verify_lean_packages.py` + `verify_ground0.py`), `SHA256SUMS` (`683` files `RC=0`), `site/build.py` (`165` records `RC=0`), `aletheia audit-check` PASS (`684` files `0` findings; `11/11` `--lean-audit` PASS).
- **Blinded EU RO Audit:** `vibe` (`mistral-large-4-0`, `H4` `0`-Claude, `$0`, `78.1s`) → `PASS_WITH_MINORS` (`0` blockers; caught stale `README.md:203` `37`/`8,063`, fixed in `15c8bb4` → merged `main` PR `#50` in `a09b0477`; snapshot purged).
