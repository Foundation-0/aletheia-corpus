# Codex Cloud Wave-2 Strike #13: Scaling the Coupled Quasi-Cyclic $2\times 3$ Group-Algebra Ansatz to SMASH the Absolute Quantum LDPC World Record ($kd^2/n > 22.5$ at $w \le 8$, or $w=6$ Frontier!)

## Context (PROVEN WINNING ANSATZ FROM WAVE 1!)
In Wave 1, coupled quasi-cyclic $2\times 3$ group-algebra CSS matrices over $C_{21}$ JUST discovered an **EXACT_CERTIFIED weight-8 `[[126, 42, 8]]` CSS code** (`rate = 1/3`, `(w_X, w_Z) = (8, 8)`, `(q_X, q_Z) = (3, 3)`, `kd^2/n = 64/3 = 21.3333`) with just 16 exponents:
$S_A = \begin{pmatrix} \{17,19\} & \{7\} & \{5\} \\ \{9\} & \{3,6\} & \{8\} \end{pmatrix}$, $S_B = \begin{pmatrix} \{7,20\} & \{10\} & \{3\} \\ \{15\} & \{1,16\} & \{18\} \end{pmatrix}$!
This already dominates the Unitary Foundation QEC Challenge leaderboard's published weight-8 `[[126, 42, 7]]` (`kd^2/n = 16.3333`) and matches the weight-9 `[[126, 42, 8]]` at strictly lower weight `8`!

## Wave-2 World-Record Mission
Push this **EXACT winning coupled quasi-cyclic / lifted-product / non-abelian 2-block & $r\times c$ group-algebra ansatz** to BREAK THE ABSOLUTE LEADERBOARD RECORDS on the live Unitary Foundation QEC Challenge table (checked live on GitHub / arXiv through Dec 2026!):
1. **Target A (Absolute `w = 8` World Record, beating `[[128, 20, 12]]` `kd^2/n = 22.5`!):**
   Search coupled quasi-cyclic $2\times 3$, $2\times 4$, and $3\times 4$ matrices over $C_\ell$, $C_{\ell_1}\times C_{\ell_2}$, dihedral $D_m$, and small non-abelian groups for:
   - `[[126, 42, 9]]` (`kd^2/n = 27.0`!!), `[[120, 40, 9]]` (`27.0`), `[[132, 44, 9]]` (`27.0`), `[[144, 48, 9]]` (`27.0`) or `[[144, 48, 10]]` (`33.33`!!),
   - OR `[[108, 36, 8]]` (`w=8`, `kd^2/n = 21.333` at smaller $n=108$!), `[[114, 38, 8]]`, `[[120, 40, 8]]`,
   - OR `[[96..168, k, d >= 10]]` at `w = 8` with `kd^2/n > 22.5`!
2. **Target B (Weight-6 `w = 6` World Record, beating `[[120, 24, 8]]` `kd^2/n = 12.8` and IBM Gross `[[144, 12, 12]]` `kd^2/n = 12.0`!):**
   Search $2\times 3$ and $2\times 2$ coupled quasi-cyclic / non-abelian 2BGA weight-6 CSS codes (`q = 2` or `3`) for `w = 6` codes with `kd^2/n > 12.8` (e.g., `[[126, 28, 8]]`, `[[144, 24, 10]]` `16.67`, `[[120, 24, 9]]` `16.2`, `[[132, 24, 10]]`, `[[108, 24, 8]]` `14.22`!)!

## Fast Execution Discipline (`g++ -O3 -march=native -pthread` + Exact MITM Distance + Lean 4.37.1!)
1. Check the live Unitary Foundation QEC Challenge leaderboard JSON/CSV FIRST so every Pareto comparison is 100% live and accurate.
2. Write a blazing-fast 4-thread C++ (`g++ -O3 -pthread`) generator + algebraic rank filter + fast BP/ISD distance screen + **EXACT meet-in-the-middle / Brouwer-Zimmermann / branch-and-bound distance certifier** (`d_X` and `d_Z` BOTH certified EXACT with ZERO gap!).
3. Re-verify EVERY record-breaking code with a **SECOND zero-shared-code exact Python oracle** (`int` bitmasks over $\mathbb{F}_2$).
4. Formalize the winning code's orthogonality, weight, rank, and logical witnesses in **`Lean 4.37.1` (`import Init` ONLY, 0 `sorry`, 0 `axiom`, 0 `native_decide`)**!
5. **CRITICAL TIMING RULE (Avoid 18m Cloud Stream Disconnect!):** Aim to finish computation & emit your complete markdown deliverable within **12–15 minutes** (so it streams cleanly in one shot without disconnecting!). Emit exact generators/exponents, exact leaderboard Pareto comparison, exact C++ & Python code, exact Lean code, and 3-layer Why-Peel!
