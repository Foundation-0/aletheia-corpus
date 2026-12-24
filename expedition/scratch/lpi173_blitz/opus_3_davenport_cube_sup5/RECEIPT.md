# Receipt — Davenport 3D Support-5 Gap & Cube Law

- PR title: Three-dimensional box Davenport constants: support-5 gap closure and the cube law
- Branch: `feat/davenport-3d-support5-gap-and-cube-law` (local only, not pushed)
- Commit: `24d44e726676c5fde9d8cf3ecd3ec973623c9221`
- Lean: Pure-`Init` Lean 4.36.0; 197 named theorems across 7 modules; 0 `sorry`/`admit`/`native_decide`/custom `axiom`.
- Axioms: 55 `#print axioms` queries; all subsets of `[propext, Classical.choice, Quot.sound]`.
- Lean checker: `leanchecker -v` and `leanchecker --fresh` exit 0 on all 7 modules (`logs/leanchecker.txt`).
- Python verifier: 0 AST `assert`, 0 `float`; `3× R4` byte-identical; SHA-256 `8aef35f0fbf2eb6137c4e496eef075f1ec70e76a858070cc6a7e3650b366ba73`.
- Verifier checks: `ALL CHECKS PASSED: 180189`.
- Headline: $C_3-1$ never occurs for rank-3 support-5 minimal zero-sums; $D^{(5)}_{\text{rank }3}(B)\le C_3-2$ in every box and $=C_3-2$ on attaining boxes.
- Headline: support-4 second-order gap forces length $\ge C_3-1\Rightarrow L=C_3$; nonattaining boxes $D^{(4)}\le C_3-2$.
- Headline: cube sandwich $C_3-2m(2m-1)\le D^{(4)}([-m,m]^3)\le C_3-2$ ($m\ge2$), plus $C_3-(2m-1)^2$ for odd $m\ge3$.
- Staged files: 7 `.lean`, `lakefile.toml`, `lean-toolchain`, `verify.py`, `replay.sh`, `README.md`, `logs/*`; no artefacts/binaries.
- PR body: `PR_BODY.md`.
