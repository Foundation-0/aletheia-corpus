# Round S5 Wave 1 Status Receipt (`@definition-root`, Metadata-Only)

- **Date / Scope:** 2026-12-21 | Round S5 Wave 1 (`#8018`, `S4-B` non-central `W` Lean 4 formalization + `W`-twisted non-unimodular extensions x `k = 3` Witt-carry switch; strict air-gap preserved).
- **Private Repo Commit (`[REDACTED_SECRET:private_org_ref]@main`):** `aafbc0199a5e906f07dcd623031c9ebd6c07fef6` (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `git status` clean, `PR #3` & `alpoge.md` untouched, `verify_apros_gate.py --dupes README.md` PASS `0F/0W`, `0` em dashes, `0` leaks).
- **Pure-`Init` Lean 4.36.0 (`Definition/S5HermitianUnitCerts.lean`):** `lake build` (`39/39`), `leanchecker --fresh Definition` & `Check` (`RC=0`); **`231/231` audited declarations** (`180` with axioms + `51` axiom-free `[]`); **all `18/18` new theorems ZERO `Classical.choice`/`Quot.sound`** (`6 [] + 12 [propext]`).
- **Zero-Shared-Code Verifier (`verify_s5_wave1_w_extensions.py`, SHA-256 `530eb86b36ce...`):** **`29,489` exact checks PASS** (`~2.0s` / mode `<= 15s`, `0` floats/complex/asserts), 3-mode R4 identical stdout SHA-256 `fc9281e7309a...`.
- **Live Verge (`M3`, `M9`, `M13` on isolated `def_lean_iso_s5w1`, cleaned cleanly):**
  - `M3`: `345` thms (`17` mods), `K = 176,582 -> 174,322`, **`Delta_K = 2,260` (`1.280%`, `1.012965x`, `+61.5%` vs S4W2)**, `accepted = 34`, `rejected_kernel/di1 = 0`, **`DI-1 = ADMITTED`** (`1bf8c82dbf87...`).
  - `M9`: `1,127` proof consts, **`81` certified reductions (`25` axiom-free)**, `kernel_rejected = 0`, `mismatches = 0` (`69363c7dafa1...`).
  - `M13` (full `24 x 24` Gram pencils): non-central `B_W` exact `alpha* = 1`, central `B_{1+K_3}` exact `alpha* = 3`, primitive PD `B_{5+W}` exact `lambda_min = 4` (all boundary-refuted).
- **Verdicts (`S5W1_CRT_DISCRIMINANT_DECOUPLING_WALL` + Brauer Floors & `d_2 >= 3` Law):**
  - `W`-twisting (`W M W` isometry, `c W` SNF-invariant) never mixes `D_2` and `D_3` across CRT (`Ext^1_Z(D_2, D_3) = 0`, `576/576` orth pairs); `Ext^1_Z(T, R_arch) = 0` vs `Ext^1(Z/mZ, Z/mZ) != 0` formalized.
  - Exhaustive `2^13 = 8,192` Brauer mod-2 audit + universal Lean proofs establish **`2 | D => 256 | D` (`v_2 >= 8`)** on `Z[SL_2(F_3)]` and `Z[Q_8]`, and **`3 | D => 27 | D` (`v_3 >= 3`)** on `Z[SL_2(F_3)]`.
  - Simultaneous witnesses `M_min` (`D = -2^8 * 3^3`, `max_d2 = 2` -> `k = 3` ZERO MAP) vs primitive PD `5 + W` (`D_2 = (Z/8Z)^8`, `D_3 = (Z/3Z)^3`, `max_d2 = 3` -> `k = 3` ACTIVE) prove Wave 2's switch requires exponent `max_d2 >= 3`, not merely `v_2(D) >= 3`.
- **Private Full Report (`0600`):** `[REDACTED_SECRET:private_org_ref]/VERGE_S5_WAVE1_DEFROOT.md` (`SOP-27` Why-Peel + reserved synthesis slot for `S5-A` Astra).
