<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations and Real-vs-Metaphor Boundaries

We enforce strict epistemic separation between formally kernel-checked proofs, exhaustive finite computations, classical numerical demonstrations, symbolic companion scripts, and open conjectures:

1. **Formally Kernel-Checked Core (Lean 4.35.0, 6/6 Kernels):**
   All `10,909` theorems in `lean/` (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms, strictly within `[propext, Classical.choice, Quot.sound]`) establish mathematical certainty for the four infinite-family laws, the `A_4` rank-1 parity diode, Tao's $\Z_3^5$ and $Q_8/S_3$ discrete Fuglede theorems, the `Pauli_16` integer overlap barrier, and all `10,696` proof-carrying finite atlas classifications.
2. **Exhaustive Finite Computations Outside Lean:**
   While all groups of order $\le 14$, all $4{,}095$ order-$16$ $k=4$ subsets, all $1{,}123$ $\Pauli_{16}$ $k=8$ tiles, all $729$ $\Frob_{21}$ $\Z_3$-transversals, and $598$ frontier $k=3$ tiles are Lean-verified individually, the remaining exhaustive scans for the nine groups of order $16$ at $k=8$ (except $\Pauli_{16}$), $\Dic_5$ ($92{,}378$ half-subsets), and the pointed 1-WL Cayley twin counts (`126/190` in $\Frob_{21}$, `54/325` in $\Z_9 \rtimes_4 \Z_3$) are certified by independent safe Rust (`#![forbid(unsafe_code)]`) and Python/Zig/C11 engines rather than enumerated one-by-one inside Lean.
3. **Classical CPU Quantum-Information Demonstrations (Strictly Outside Lean Trust Base):**
   - `stack/chiral_moonlab.cjs` executes vendored MIT `third_party/moonlab/moonlab.wasm` as a **classical CPU state-vector simulator** in Node.js.
   - `stack/chiral_qgtl.c` executes vendored MIT `third_party/qgtl` double-precision C code on CPU.
   - `stack/chiral_qrng.c` executes vendored MIT `third_party/quantum_rng` deterministic 64-bit integer mixers (`splitmix64` / `hadamard_mix` / `absorb_seed`).
   - **No physical quantum computer, QPU, or physical quantum entropy source is used anywhere in this repository.** The term "quantum chiral diode" refers precisely to the unitary regular-representation state-distinguishability gap proved algebraically in Theorem 7.1 (`pauli16_right_overlap_barrier`).
4. **Eshkol Companion Script (`eshkol/chiral_tiling.esk`):**
   Provided as a readable symbolic companion encoding the $A_4$ parity diode and $\Pauli_{16}$ barrier in Eshkol syntax; no local Eshkol runtime is installed on this host, so execution is honestly marked `n/a` (never claimed executed).
5. **Explicitly Open Conjectures:**
   - **Open 3-Element Ambidexterity Conjecture (Conjecture 5.3):** Remains open for arbitrary finite non-abelian groups despite $0$ counterexamples found up to order $27$.
   - **Fixed-Basis Caveat for $S_3$:** Theorem `s3_tile_013_nonspectral_in_diag_pw` proves non-spectrality of $\{0,1,3\} \subset S_3$ within the standard diagonal Peter–Weyl matrix-coefficient basis (not over arbitrary continuous unitary changes of basis of the 2D irrep).
6. **Preprint Status:**
   This manuscript (`dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf`) has **not** undergone formal journal peer review.
