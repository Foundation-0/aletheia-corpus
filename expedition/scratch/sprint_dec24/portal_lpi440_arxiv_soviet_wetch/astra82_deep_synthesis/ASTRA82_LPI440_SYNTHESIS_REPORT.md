# ASTRA82 | LPI-440 synthesis

**R4 PASS** · 984 finite exact cases · 46/46 mutations killed · 0 survivors · 0 misattributed · CPU only.

## Decisions

1. **Pilot an ordered product of sparse Cayley steps.** One pass samples few planes. Independent edge rotations can still generate all planes. Keep the ordered path for exact answers.
2. **Reject the simple schedule as an explanation of 854.** Uniform prefix hoisting bottoms out at 1,048 cycles in the declared relaxation. Partial fifth-level selection reaches 1,043. The winner's instructions are undisclosed.
3. **Keep the modern ridge baseline and correct the provenance.** Both feature scores reproduce. The historical source describes feedback on prototypes.

## A · CliffordNet and weft-loom #98

For distinct nonzero unoriented distances $R$ and antipodal indicator $h$, one-pass rank is $d|R|-hd/2$.
With $g=\gcd(d,S)$ the independent Lie closure is $g$ copies of $\mathfrak{so}(d/g)$.
Full generation requires and suffices that $g=1$. At width 128, offsets 1,2,4,8,16 sample only $10/127$ of the planes.
Tying weights makes shift polynomials commute. Connectivity alone cannot certify expansion.

Skew Euler adds $\alpha^2\|Bx\|^2$ to squared radius. Strict growth needs $\alpha Bx\ne0$.
The paper's gated projected residual has no isometry guarantee. Pre-normalization leaves the bypass untouched.
Cayley preserves norm exactly. General Möbius sphere transport can stretch chords.
The ordered permutation and rotation loops distinguish paths that a pooled statistic collapses.

Generating minors costs $\Theta(Nd|S|)$. Dense projection can cost $\Theta(Nd^2|S|)$.
A product of cycle solves costs $O(d|S|)$ per token. It generally differs from the single transform of the sum.
CPU widths 16–1024 gave relative squared-norm defects below $7\times10^{-15}$ after 256 fixed steps.

## C · Wetch and kernel scheduling

The reported 147,734 to 854 ratio is about 172.99. No leaderboard or submission replay is claimed.
For 256 paths, 16 rounds, height 10 and width 8, the uniform optimum is four cached levels.
Load, scalar, vector, store and flow cuts there are 1048, 1043, 1044, 16 and 704.
At five levels the flow cut rises to 1664. Partial use minimizes the relaxation at 17–22 of 64 visits.
The example mix alone needs 53,248 scalar equivalents against 51,240 available in 854 cycles.
The winning roofline is unidentified. Search personas supply no execution counts.

## B · Alpha and the digit benchmark

The 1963 monograph describes 24×24 photoresistors and engineered features.
JPRS 37,803 pp. 172–176 gives maximum dot-product selection and several prototype updates.
Ridge is a modern, covariance-corrected readout. Its fitted-value operator shrinks nonzero modes.
A fixed global bank lacks guaranteed translation equivariance. Shared periodic convolution commutes with shifts.

Independent MNIST counts at seed 42 were 9,370 step and 9,566 rectified out of 10,000.
Linear controls scored 8,542 or 8,609 with a penalized intercept. B omits the fit for its reported 8,604.
The 1989 postal score and later MNIST comparison use different data. The 1998 summary is Fig. 9.
Tsypkin appears at [10–11], not [93–94]. The merged reference counts and four zeroes remain unverified.

## Law 5 and next strikes

1. **Moissanite-Labs/weft-loom** · Transfer exact graph reachability and frozen rotations. Test reverse order, disconnected shifts, tied weights and paired directional error.
2. **Moissanite-Labs/kernels** · Fuse sampled minors and cycle elimination. Count projection, border work, scratch peaks and spills. Require matched output and end-to-end gain.
3. **Both** · Transfer per-resource bounds to DAWG staging and collective scheduling. Replace tree counts with actual unique states and covered visits. Keep ridge memory separate from ordered answers.
4. **Foundation-0/math0** · Independently reconstruct the minimum-overlap knot and interval certificates from authorized data. Only the reported upper fraction's rounding was checked.

## Evidence

See `MANUSCRIPT.md` for derivations, sources, SOP-25/27 tests and stop conditions.
`R4_RECEIPT.json` binds the three isolated modes. `SHA256SUMS.txt` covers ten files including that receipt.
`RING_CPU.json` and `DIGITS_CPU.json` are archived measurements. The exact replay is offline and uses no restricted code.
