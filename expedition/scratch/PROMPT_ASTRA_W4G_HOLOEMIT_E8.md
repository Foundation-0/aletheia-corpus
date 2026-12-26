# Wave 4G — `Moissanite-Labs/holoemit` Pure-`Init` Lean `4.36.0` Formally Verified Zero-LUT `E8` (`SQ2_E8Y` / `SQ4_E8Y`) & `600-Cell+8` Compiler Pass

You are an autonomous frontier formal-methods & compiler engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-27).

## Context
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CARBON_ML_HONE_SILIQUANT_DEC11.md` (read-only) for the exact algebraic definitions of:
1. **Zero-LUT Register-Direct $E_8$ Coset (`SQ4_E8Y` `144 B == Q4_K`, `SQ2_E8Y` `84 B == Q2_K`):**
   - $E_8$ glue code `[8,7,2] + [8,1,8]` factors $2 E_8 = 2\mathbb{Z}_{\mathrm{even}}^8 + \{0, \mathbf{1}_8\}$:
   - $z_k = 2 n_k + c_e - N$ ($\sum_{k=0}^7 n_k \equiv 0 \pmod 2$, $c_e \in \{0, 1\}$, $n_k \in \{0, \dots, 2^b - 1\}$)
   - Dot-product lowering: $\sum_{k=0}^7 z_k x_k = 2 \sum_{k=0}^7 n_k x_k + (c_e - N) \sum_{k=0}^7 x_k$, eliminating `1 MiB` LUTs completely (`-35%/-43%` OOD err AND `33%–42%` faster than `Q4_K`/`Q2_K`!).
2. **Regular `600-Cell+8` (`2I ⊂ S^3`, `120+8` dirs + `1b` $\chi_4$ gain, `1 B / 4D = 2.00 bpw`, `1 KiB` L1 LUT).**

## Mission
Clone `https://github.com/Moissanite-Labs/holoemit.git` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4g-holoemit-e8` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs).
1. **Full Excavation (`SOP-9`):** Inspect ALL branches, open issues, open PRs (`gh pr list -R Moissanite-Labs/holoemit`), existing Pure-`Init` Lean `4.36.0` compiler architecture, and existing AVX-512 C11 / `sm_86` PTX emission passes.
2. **Pure-`Init` `[]`-Axiom Lean `4.36.0` Verified Zero-LUT `E8` Lowering & Register-Spill-Free Emitter (branch `feat/verified-zero-lut-e8-emitter` off `main`, orthogonal to any open PR!):**
   - Formally prove in **Pure-`Init` `[]`-axiom Lean `4.36.0`** (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide` on unbounded theorems, ZERO unused `Prop` binders!):
     - **(a) Exact Lattice Membership & Glue-Code Equivalence:** Every encoded `8`-nibble/2-bit payload satisfying $\sum_{k=0}^7 n_k \equiv 0 \pmod 2$ decodes to an exact vector in $2 E_8$ (both cosets $c_e = 0$ and $c_e = 1$), and conversely every bounded vector in $2 E_8$ admits an exact unique representation!
     - **(b) Exact Lowered Dot-Product Semantics:** $\sum_{k=0}^7 (2 n_k + c_e - N) x_k = 2 \sum_{k=0}^7 n_k x_k + (c_e - N) S_8$ over `Int` AND exact **bit-width / no-overflow bounds** for `u4 × i8 → i16` (`vpmaddubsw`) + `i16 × i16 → i32` (`vpmaddwd`) + rank-1 correction over `256`-element (`32`-group) `SQ4_E8Y` (`144 B`) and `SQ2_E8Y` (`84 B`) superblocks — proving **ZERO signed/unsigned wraparound** across ALL valid input ranges!
     - **(c) Exact Zero-Spill Register Allocation Certificate** matching `holoemit`'s register-liveness model for AVX-512 (`zmm0..zmm31`) and `sm_86` PTX lowering!
     - **(d) Exact Emitter Pass:** Emit runnable, standalone AVX-512 C11 (`gcc -O3 -march=native -Wall -Wextra -Werror`, `ASan+UBSan` clean!) directly from the Lean specification (or verified lowering IR), and verify **`0-ULP` / bit-exact parity** against an independent Python `int`/`Fraction` oracle across `10,000+` adversarial edge cases (including extremal `±127` / `±128` overflow corners!).
   - **CRITICAL HOST GUARD (SERIALIZE LEAN BUILDS ON LOCK!):**
     Wrap EVERY `lake build` and `$HOME/.local/bin/leanchecker` call in:
     ```bash
     flock -w 900 /tmp/astra_lean_pool.lock env LEAN_NUM_THREADS=1 ...
     ```
     **NEVER** call `leanchecker --help` (5–6 GiB spike!). Always pass explicit module name (`leanchecker --fresh <Module>`). Keep peak RSS `<1.2 GiB`.
3. **Independent Verification & `>=60`-Mutant R5 Suite:**
   - Verify `#print axioms == []` on EVERY theorem, `0` unused `Prop` binders, `leanchecker --fresh RC=0`, `>=60` R5 structural/overflow/parity/sign/emitter mutants rejected `100%` across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.
   - Include a `ground0`-compatible manifest (`LPI-32`) so the Lean theorems accrue straight into `Foundation-0/ground0`!

## Clean Public Hygiene
- Commit cleanly on `feat/verified-zero-lut-e8-emitter` off `main` (NO pushes or remote PRs).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4G_HOLOEMIT_E8_DEC11.md` with checkout path, branch, commit SHA, exact Lean theorem count (`[]` axioms, `0` unused Prop binders, `leanchecker --fresh RC=0` + RSS), C11 `0-ULP` + throughput + `ASan/UBSan`, mutant count, `3×` determinism, and `SHA256SUMS` digest.
