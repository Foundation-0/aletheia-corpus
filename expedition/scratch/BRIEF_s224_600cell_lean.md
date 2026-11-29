# Brief: `probe-s224-600cell-lean` — Track S224 Pure-`Init` Zero-Axiom Lean `4.36.0` Exact Proofs (`silistack#1` 600-Cell / RoPE-Hopf / 64B Cache Line + `ANNA` Antipodal Collapse vs LogDet)

Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero external CLIs inside probe, zero `unix_home_path` leaks).

## Objective & Scope (`Track S224` -> `$HOME/Projects/expedition/track-s224-silistack-600cell-lean/`)
Build an airtight, self-contained, **pure-`Init` zero-axiom Lean `4.36.0`** formalization (`#print axioms` == empty / zero `propext`/`Classical.choice`/`Quot.sound`!) paired with a zero-shared-code exact Python oracle (`int`/`Fraction`/`math.isqrt`), R1–R5 test suite, `100%` mutation-tested verifier (`aletheia mutate`), and deterministic `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` proving the exact mathematical & hardware theorems uncovered in Wave-27 (`WAVE27_SILISTACK_PEER_INPUTS.md` & `WAVE27_CLUSTER_C_ANNA.md`).

Read `$HOME/Projects/expedition/scratch/WAVE27_SILISTACK_PEER_INPUTS.md` (bounded slices) and `$HOME/Projects/expedition/scratch/WAVE27_CLUSTER_C_ANNA.md` (bounded slices) for exact constants/witnesses, and follow the exact pure-`Init` Lean `4.36.0` & R4/R5 contract established in `$HOME/Projects/expedition/track-s211-hypersphere-tensors-torus/` (check its `VerifyAxioms.lean`, `PREREG.json`, and verifier pattern cleanly in bounded slices).

## Mandatory Pure-`Init` Zero-Axiom Lean `4.36.0` Theorem Families (`>= 20` Theorems, 0 Axioms!)
1. **600-Cell $V_{120}$ Covering vs Packing Obstruction (Exact in $\mathbb{Q}(\sqrt{5})$ / $\mathbb{Z}[\phi]$):**
   - Exact algebraic encoding of the `120` unit icosians ($V_{120} \subset S^3$, norm $= 1$ in $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$) and exact integer/$\mathbb{Z}[\phi]$ dot-product identities.
   - Prove the nearest-neighbor packing inner product is $\phi/2 = \frac{1+\sqrt{5}}{4}$ ($\cos 36^\circ$, half-angle $18^\circ$, so $\cos^2(18^\circ) = \frac{5+\sqrt{5}}{8}$).
   - Construct an explicit tetrahedral cell circumcenter witness $c_* \in S^3$ (norm-exact over $\mathbb{Z}[\phi]$) and prove its maximum inner product with ALL `120` vertices of $V_{120}$ satisfies $\cos^2(\theta_{\mathrm{cov}}) = \frac{5+2\sqrt{5}}{10} < \frac{5+\sqrt{5}}{8} = \cos^2(18^\circ)$ (exact rational/$\mathbb{Q}(\sqrt{5})$ strict inequality: $20+8\sqrt{5} < 25+5\sqrt{5} \iff 3\sqrt{5} < 5$? CHECK EXACT VALUE carefully before coding! Verify circumcenter of regular 600-cell tetrahedron of edge length $1/\phi$: circumradius $R_{\mathrm{tet}} = \sqrt{3/8}\cdot (1/\phi) = \sqrt{3/8}\cdot (\phi-1)$, so chord/geodesic $\sin(\theta_{\mathrm{cov}}/2)$ or $\cos(\theta_{\mathrm{cov}}) = \sqrt{1 - R_{\mathrm{tet}}^2}$ — derive & verify EXACT formula over $\mathbb{Q}(\sqrt{5})$ on CPU first, confirm $\arccos(\cos\theta_{\mathrm{cov}}) = 22.238756^\circ > 18^\circ$, and prove the exact squared-cosine inequality in Lean!).
   - Prove the strict covering-radius improvement of the dual/rectified `V720` codebook (`< 13.6°` via exact rational upper bound on worst-case cell circumradius or explicit midpoint refinement witness!).
2. **Exact Hardware Layout & Register Bounds (`silistack#1` Catches #2 & #4):**
   - Prove `C4 T1` packed block size `66 B` fails 64-byte cache-line alignment (`66 % 64 = 2 != 0`, forcing 2 cache-line fetches per vector), whereas `V720` packed layout (`64 B`) is exact single-line aligned (`64 % 64 = 0`).
   - Prove token-transposed 60-axis LUT tiling register bound (`2` accumulator registers per tile vs `60` live registers in axis-major order, `30x` pressure cut).
3. **Exact Two-Sided Quaternion RoPE, Hopf $2\beta$ Doubling, & `0-bpw` `k_bias` Linearity (`silistack#1` Catch #3 + `S220`):**
   - Prove 4D paired-plane RoPE $(\alpha, \beta)$ equals exact two-sided unit-quaternion multiplication $q \mapsto p_L q p_R$ with $p_L = (\cos\frac{\alpha+\beta}{2}, \sin\frac{\alpha+\beta}{2}, 0, 0)$ (or exact signs verified on all 4 basis elements $1,i,j,k$!).
   - Prove under the Hopf fibration $\pi: S^3 \to S^2$, fiber-angle shift by $\beta$ leaves $\pi$ invariant while base rotation turns by exact $2\beta$ (exact polynomial identities over $\mathbb{Z}$, zero floats!).
   - Prove exact `0-bpw` linear-RoPE bias separation: $\mathrm{RoPE}(x + b) = \mathrm{RoPE}(x) + \mathrm{RoPE}(b)$ and quantized residual reconstruction error depends strictly on $x$ independent of $\|b\|$.
4. **Exact `ANNA` $S^{C-1}$ Rank-1 Antipodal Collapse vs `EpiJEPA` Gram-Determinant Barrier + Heritage Bridge (`SOP-16`):**
   - Prove explicit antipodal witness $W = [v, -v, \dots]$ achieves exact `0` detached-Laplacian Dirichlet energy on $S^{C-1}$ (Rank-1 collapse), while its Gram matrix satisfies $\det(I + \eta W^T W) = 1 + n\eta$ strictly less than the orthogonal frame determinant $(1 + \eta)^n$ for all $n \ge 2, \eta > 0$ (exact polynomial/binomial inequality in Lean!).
   - Prove exact Girih $\frac{1}{2}\mathbb{Z}[\phi]$ closure (connecting `V120` icosians to Islamic Girih decagonal strapwork ring) & Al-Kāshī / Al-Ṭūsī exact rational step identities (`SOP-16` `OWN_TERMS_FIRST`).

## Strict R1–R5 & Audit-Hardening Contract
- Zero bare `assert`s on trust paths; R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`); `PYTHONDONTWRITEBYTECODE=1`; zero `__pycache__`, zero `.lake` artifacts left dirty if not needed (wait: keep `lake build` working & clean, exclude `.lake` only in corpus sync — verify `lake build` + `VerifyAxioms.lean` live!).
- Exact-JSON strict verification (`--check` re-derives every field in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` from disk, `type(a) is type(b)`, zero hardcoded `True`).
- Run:
  1. `lake build` + live `#print axioms` check (`0` axioms across ALL theorems!)
  2. `python3 -I -B test_s224.py` (`>= 20` R5 must-fail controls) + R4 parity (`-I -O -B`, `-I -B -W error`)
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s224-silistack-600cell-lean --lean-audit --allow-project-import S224 --safety-scan` (use actual Lean lib name!)
  4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` achieving `100%` mutation kill rate (`0` survived, `0` skipped)!
  5. `3x -I --check` deterministic verification.
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with theorem count, axiom count `0`, mutation kill %, R5 count, SHA-256s, and verdict) + `swarm_wait` in the SAME final turn.
