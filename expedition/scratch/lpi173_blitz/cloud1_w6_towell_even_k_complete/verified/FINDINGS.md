# Verification findings

**Status — VERIFIED PASS.**

The formalisation establishes $R_2^{\neq}(4t)=4t^2+5t+2$ for $t\ge2$, $R_2^{\neq}(4t+2)=4t^2+9t+6$ for $t\ge3$, and $R_2^{\neq}(2m)=m^2+\lceil5m/2\rceil+2$ for $m\ge6$. The exact finite even thresholds are $R(2)=10$, $R(4)=14$, $R(6)=20$, $R(8)=28$ and $R(10)=41$.

The original 23-theorem Lean source is preserved byte-for-byte as the prefix of the staged file. Three direct corollaries (`exact4t`, `exact4tPlus2`, `exactEven`) expose the inclusive thresholds and the unified formula. One supplementary theorem (`k1`) proves $R(1)=11$ by a finite lower colouring and a forcing certificate. A separate complete integer search also checked $R(1)=11$, $R(3)=11$, $R(5)=14$ and $R(7)=22$. Together with the infinite odd families from Foundation-0/math0#213 and Foundation-0/math0#222 and the finite odd checks, this establishes Towell's fourth distinct-variable Rado conjecture for every positive integer $k$.

## Verification receipts

- Lean 4.36.0, `import Init` only. Compilation with `-DwarningAsError=true` and both `leanchecker -v` and `leanchecker --fresh` passed with exit code 0. The replays used the pinned 4.36.0 executable and library root.
- `#print axioms` audited all 27 named theorems. The union is `[propext, Classical.choice, Quot.sound]`, and each theorem uses a subset of that set. Zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` tokens in the formal source.
- The exact extracted oracle is byte-identical to the provided Python block. Its AST contains zero `Assert` statements, floating-point constants or true divisions. It returned exit code 0 with byte-identical `PASS\n` in all three modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`). The checks include endpoint-deletion controls and parameters through $t=10^{30}$.
- The three result formulas correspond directly to `Exact`, which combines a colouring avoiding the configuration on $[1,N-1]$ with impossibility of avoidance on $[1,N]$. Each variable is positive and bounded, all six distinctness conditions are present, and all four colours must agree.

## Local staging

- Branch `feat/towell-fourth-conjecture-even-k-complete`.
- Commit `ca39c3a1690ba20067f1b85c9b57db9564f36ff2`.
- Author and committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- Shallow clone in `/tmp/pr_math0_towell_even_complete`; clean working tree, five new files in `studies/towell-distinct-rado-even-k/`. No push performed.
- Zero compiled Lean artifacts in the study and verification deliverables. Zero private paths, internal identifiers, model or vendor identifiers, or co-author trailers in the staged addition and accompanying prose.

## SHA-256

- Original Lean fenced block — `2b9ef208ca36e222ab8c34647775b0ac4172420ea0e9c61ebff62a638f190f08`
- `TowellDistinctRadoEven.lean` — `71c612e2912eb39698914e91db8f0f402f287a7da1030d95014f38685e9431f0`
- `verify_towell_rado_even.py` — `8f7378e7eb5ad4eea2a79dab82d88c93d1e70590e35fb5e707570a3691a7032d`
- `README.md` — `36477649cbebe15397a87bf165ec50387b40ef09f6454c61ee9edc5a1312a5a5`
- `lean-toolchain` — `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `PR_BODY.md` — `6579ddabb91715b596319014712adc6ad6a62e1b831bd48bc99f5ac0da416fe4`
- `HEADLINER_ENTRY.json` — `fbada04080e44ced4b5b946f5a172ad76cf71a8ac2a5962117f9af6471c9f837`
- `oracle_normal.stdout` — `c26de83abdc9496cd1301470918ec39ecca1cf389ef0ae1c6504da1800d1c431`
