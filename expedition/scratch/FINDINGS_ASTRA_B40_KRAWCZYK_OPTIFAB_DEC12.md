# Exact mirror assemblies and two-reflection paths

[PR #35](https://github.com/aska-physical/optifab/pull/35) is open against main.
Branch `feat/krawczyk-hexapod-catoptric-braid` at `04732c1a2f563d586fbe76b0069aaaa45047faf0`.
One commit from `b37bbdf`, 12 new files and no deletions, all in [the study](https://github.com/aska-physical/optifab/tree/04732c1a2f563d586fbe76b0069aaaa45047faf0/studies/krawczyk-hexapod-catoptric).
No file overlap with open PRs #12, #26, #29, #30, #31, #33 or #34.

## Findings

- C11 multi-start Newton and length homotopy supplied proposals for independent rational Krawczyk checks.
- Dietmaier and its perturbed variant each have 40 isolated poses. Flipped normals numbered 18 and 19. Minimum pairwise separation in (R,p) is at least 1/8.
- Balanced, perturbed balanced and near-singular mounts each have 16 poses, with 12, 12 and 4 flipped respectively. All five mounts have exactly one selected nominal pose.
- Over all 128 fixture-pose pairs, unit axial spring stiffness satisfies det K ≥ 2⁻³³ and λmin ≥ 2⁻³¹. The near-singular nominal λmin lies in [2⁻²⁴, 675/2522901497]. The planted collapse has rank five.
- Across 1,040 targets, 3,120 front-facing paths passed and 1,040 backside roots failed incidence. A defocused source gave three further paths with a resultant count.
- Newton returned 317 chief, 314 twin, 260 ghost and 149 misses. LM returned 200, 436, 130 and 274. Of those misses, 149 and 207 respectively had residual ≤ 10⁻¹².
- Separate fixed-start trials caught chief-to-twin changes in both solvers and a twin-to-ghost Newton jump. At the exact fold the path Hessian has rank three and the midpoint inverse fails.
- Completeness uses degree bounds for these mounts and elimination for these apertures. These are models with chosen start schedules and unequal solver budgets. No hardware data.

## Verification

- From the study directory, `python3 -I -B study.py --boxes` exports rational centres and radii. The README gives all commands and proofs.
- Strict C11 release and ASan/UBSan builds passed with identical JSON. No diagnostics.
- All 12 study tests and 35 existing tests passed with -I -B, -I -O -B and -I -B -W error. The verifier passed 30/30 controls. Pytest passed 69 tests and 9 subtests.
- GPU visibility disabled and bytecode writes disabled. Final local sequence took 89.4 s, maximum individual RSS 81,872 KiB, sampled process tree peak 123,496 KiB.
- Release C times including I/O were 359 ms for 81,920 starts and 16.9 ms for 1,040 focused comparisons. Full release replay took 11.7 s.
- CI passed all 12 checks across push and pull request, zero failures. [Python matrix](https://github.com/aska-physical/optifab/actions/runs/49040986288) and [verified bar](https://github.com/aska-physical/optifab/actions/runs/49040986771) ran the existing workflows. The new study ran locally.
