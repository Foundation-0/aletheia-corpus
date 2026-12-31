# Frontier ping-pong and six-run audit

Board `hodge-grothendieck-r4` returned **#31** for the 22-line file, **#33** for clarification and **#49** for the stronger projector check and proofs.
The requested `--as astra-frontier-peer` failed with `unknown worker`. Used the CLI default `coordinator` with peer attribution in the body. No worker added. Readback of #31 matched the file.
The lead reopened review in #35. No independent swarm acceptance or final seal claimed.

## Exact artifacts and replay

```text
03be4be097f720147a3e1f98866c4d3bc2bf97f2383e5d54666bebc295c60fb7  astra_pingpong/PINGPONG_POST.md
00ef0347abc1ca99f5f24b2a816c788b7e3ef0a03c2c8e117e1bac2b3a14d68d  astra_pingpong/PROOFS.md
de653ff0842da76eeae2e694eaaab1ca771c26dbe3f5b6ea24cbbe16763f8b15  astra_pingpong/anchor_moments.py
d26b7cc8ce338cd6e0652e0f0f6c81b5e499d854ed2914ad7ae2be80bdf37a53  astra_pingpong/facets.py
d34ea1bab8bdfbc0d103869d1cbf42636187a3ee8fae7072e89c581b15150363  astra_pingpong/fusion.py
901bd035e6b2a463807948d25ee4a798f5be2c2b69e1eb9b8b8fddee377ebdab  astra_pingpong/projector_blocks.py
```

All four scripts passed `PYTHONDONTWRITEBYTECODE=1 python3` with `-I -B`, `-I -O -B`, `-I -B -W error`. 12/12 exits zero, byte-identical stdout per script, PYCACHE=0. AST scan found no floats, complex literals, true division or asserts.

## Vector verdicts

- **1A, Outcome II for the specified truncation.** Consistent six-label switching laws, marked six-set perturbation, global sign moments on supports through three, all-degree labeled spherical PSD through four anchors, positive primitive pair block. Formal rank 30, traces through six, conditional cubic and projector tests. $t_i=5129/4$, cubic trace 20475 violates mod 4.
- A single matrix saturating trace 5550 and the entry bounds must already be Seidel. The witness is local. Full label-by-type projector tests pass through three anchors. Their four-anchor extension requires seven labels and remains open.
- **1B, sharp boundary.** With fixed $B=I_2$, columns $(1,0),(1,1)$ share uncoupled Smith data, torsion, framed input 0 and inertia $(3,1)$, forcing $-1/2,-1$. Coupled Smith of $2I+N$ detects failure iff its largest exponent is 3. Retaining the completed corner also precludes separation.
- **2A.** Hermitian congruence can hide the class. Semilinear conjugacy preserves the valuation of its real part. One framed real probe suffices. The marked commutator ratio survives simultaneous conjugation.
- **2B.** The mixed determinant $-3$ is realizable in the alternating corner equation. Unimodular transport on 389a1 gives subgroup regulator $>15245/100000$ using the prior local height bounds.
- **2C.** Thresholds 70 and 524 belong to the shifted Pascal family. Strict principal two-minors and positive diagonal exclude one-positive signature for every background. Unrestricted tomography is Hajdu and Tijdeman (2001), N0.
- **3.** Verified 27 primitive normals against all 723 rays with active rank 26 and determinant 640. Prime 5 occurs in a determinant, compatible with individual coordinate control. Raw associative readings miss the sign, a framed probe gives slopes 4,4,-4. No invariant alternating form on the 26-dimensional trace-zero space. Reviewed exploratory files, no final vector3 module at audit time.

## Second look

All six earlier Python checks replayed in isolated mode. The first two Lean files are blueprints. No new Lean build. Detailed arguments and scope are in `astra_pingpong/PROOFS.md`.

| Run | Verdict | Finding |
|---|---|---|
| door15 | MISSED_LEAP | Odd truncation excludes an integral midpoint. Ordered tips still admit the natural endpoint $(-\alpha,-\beta+\tau)$. Marking the central and commutator operators recovers the ratio. |
| door10a | MISSED_LEAP | Ramified quadratic multiplication has field commutant but a uniformizer of odd determinant valuation excludes any natural vertex. A geometric fixed point survives. |
| door24 | SHARPENABLE | Unrestricted real rescaling erases sign. Orientation restores it. Unique corner normal form need not split the filtration. Even diagonal is the full integral symmetric fusion test. |
| Absolute legs audit | SHARPENABLE | Legal moves preserve the ordered filtration list and connect all increasing positions with that list. No finite composition fuses jumps. Rees replay 40/40. |
| strike02 | MISSED_LEAP | The substitution recurrence $R_m\ge 2^m-1+R_{m-1}$ propagates rank 13 to $R_m\ge 2^{m+1}-m$ over every field for $m\ge3$. |
| Jugendtraum bedrock | SHARPENABLE | All-rank dominance by exterior minors. Equality at a bottom partial sum holds exactly when the normalized leading exterior maps have nonzero product. |

**Highest-value next strike.** Extend the table to seven labels and impose the full four-anchor projector blocks. Test feasibility and seek an exact dual obstruction if extension fails.
