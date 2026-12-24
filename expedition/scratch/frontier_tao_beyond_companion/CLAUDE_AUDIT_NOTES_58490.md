# Claude Cross-Family Audit Notes from task-58490 (timed out at 1800s before write/push)
```
1	# Beyond companion blocks in the finite shielding problem
2	
3	**Exact results for the three requested targets** · 16 December 2026
4	
5	The coefficient **2 fails even with the entire subdiagonal fixed at \(\varepsilon\)**. With arbitrary nonzero links the sharp leading coefficient is **\(2/4^M\)**. The exponent \(M\) survives. For the exact endpoint actions at \(d=6,\varepsilon=1/2\), the sharp dimension is **13** with the simultaneous endpoint powers in §15 and **11** with the strong pair itself. The algebraic core alone has minimum **8**. The scalar disk still costs **38**.
6	
7	At \(d=3,5,7\) the discrete disk optima just below \(1/2\) are respectively **12, 38, 146**. In particular, 143 middle slots fail at \(d=7\) even with complex, nonsymmetric configurations. The proof below gives a finite exact rule for all subsequent phase endpoints, with bounded real dimension independent of the number of slots. Closed formulas cover all \(d=3\) thresholds and three of the four residue classes of counts at \(d=5\). The remaining thresholds are specified algorithmically.
8	
9	## 1. Which definition is being optimized?
10	
11	The source concerns the **invariant subspace problem**. See [T
```
```
# Test plan before witness search

Use d for truncation, n for the number of middle slots and D=n+2. Compare four distinct conditions. These are the scalar disk, the exact anchors with strict norm, the actual endpoint power tests (d),(e), and the weaker approximation in the local source. Keep the strong pair as a separate check. Use the shift of length d as a necessary test and prove sufficiency for all nilpotent contractions for positive results.

1. Test the coefficient 2 with variable nonzero links, then with the entire subdiagonal fixed. Use M=2 through 6 and q=4,6,8,10. Exclude a proposed improvement if it loses determinant cancellation, cyclicity, or strict positive pivots, or only improves lower-order terms. Try the highest trace coefficient for the converse, including anchor-changing perturbations. Recheck a null with the old column budget and test an integer obstruction.
2. At d=6, q=2 try to go below D=38 using balanced blocks and endpoint-preserving transformations. Test adjacent dimensions and the loss of a whole endpoint row. Require exact nilpotence, full cyclic rank, positive Gram pivots and explicit reporting of which endpoint tests survive. A fixed-disk violation c
```
- Status: I've read the report, Tao's §13–15 source and the house-style skill. Next I'm checking the verifier and the earlier dossier numbers, then I'll re-run everything.
- Checking Tao's Definition 14.3 against the report's "strong pair" index test, which looks like it may be off by one.
```
240 480 (240, np.float64(1.8090168273254699), 64, 54, array([ 0.61173754, -0.75871071]))
242 484 (242, np.float64(1.830697485894632), 65, 54, array([ 0.60322051, -0.76551216]))
244 488 (244, np.float64(1.7614961508557319), 65, 55, array([ 0.61328506, -0.75776765]))
246 492 (246, np.float64(1.787147286617488), 66, 55, array([ 0.60466239, -0.76448545]))
248 496 (248, np.float64(1.71009882029363), 66, 56, array([ 0.61478792, -0.75682609]))
250 500 (250, np.float64(1.6470027723004956), 64, 59, array([ 0.62766141, -0.74831501]))
252 504 (252, np.float64(1.620380517759988), 65, 59, array([ 0.61473142, -0.75109555]))
254 508 (254, np.float64(1.6338188265841496), 65, 60, array([ 0.63193578, -0.74807226]))
256 512 (256, np.float64(1.5347965694501424), 66, 60, array([ 0.62103263, -0.75059888]))
258 516 (258, np.float64(1.6230980969957616), 71, 56, array([ 0.61012302, -0.76788982]))
260 520 (260, np.float64(1.4905650686945244), 67, 61, array([ 0.62696463, -0.75026691]))
262 524 (262, np.float64(1.576930914871099), 70, 59, array([ 0.60979141, -0.76057506]))
264 528 (264, np.float64(1.4454391264420674), 70, 60, array([ 0.62029399, -0.75268573]))
266 532 (266, np.float64(1.3442544244880885), 69,
```
```
4.0 1 276 552 (9,)
4.0 1 277 554 (np.float64(1.0438058990361203), 73, 63, array([ 0.62152372, -0.75406321,  0.43977505]))
4.0 2 276 552 (np.float64(1.0324436826467953), 72, 63, array([ 0.62240065, -0.75382243,  0.66130906,  0.85258665]))
4.0 2 277 554 (9,)
278 at r 4.005 (np.float64(1.1145729626430487), 73, 64, array([ 0.62292453, -0.75415085]))
278 at r 4.01 (np.float64(1.2036410797151096), 74, 63, array([ 0.6220973 , -0.75546717]))
278 at r 4.02 (np.float64(1.3144548387105306), 74, 63, array([ 0.62064915, -0.75621133]))
278 at r 4.03 (np.float64(1.373650963033385), 72, 65, array([ 0.63219429, -0.75137758]))
Shell cwd was reset to $HOME/Projects/expedition
```
```
(True, [1.0, -1.1496, 0.81292144, -0.1981676672, 0.328939030394752])
(True, [1.0, -2.5262, 3.10134616, -1.91135163672, 0.571786766140392])
(True, [1.0, 0.4884, 0.31925468, 0.0728975288, 0.020808409355256])
Shell cwd was reset to $HOME/Projects/expedition
```
- No 552-slot witness turned up, so at ε=1/2 I'll report d=9 as an honest bracket: 554 ≤ D* ≤ 558. Next I'm looking at the two PR branches before I write the verifier and treatise.
```
# Rational companions for Tao’s cyclic chain

The obstruction to real scalar shielding occurs in the second moment. The construction needs $\sum_j u_j^2=-2$, whereas any sum of real squares is nonnegative. This rules out real scalars for every $d\ge3$. How much of the construction actually requires scalars?

In §15 of [Terence Tao, *A motivated explanation of the negative solution to the invariant subspace problem* (arXiv:2612.21477v1)](https://arxiv.org/abs/2612.21477v1), the finite extension has two distinguished endpoints. Write $n$ for the number of middle coordinates, $D=n+2$, $M=\lfloor(d-1)/2\rfloor$, $q=1/\varepsilon$ and $r=q^2$. The polynomial identity we need is

$$(1-z^2)Q(z)\equiv 1\pmod{z^d}.$$

## From four-orbits to rational matrices

For $d=6$ and integral $q$, take $q^2$ pairs $\pm i/q$ and $2(q^4+q^2)$ copies of the four rotations of $(1+i)/(2q)$. Each orbit contributes zero to the second moment and $-1/q^4$ to the fourth. The pairs supply the missing second moment. This gives $D=170$ over $\mathbb Q[i]$ at $q=2$ without factoring a polynomial.

We can also realise each degree-$k$ rational factor $g$ directly as a scaled companion $C_\varepsilon(g;T)\in\mathrm{Ma
```
