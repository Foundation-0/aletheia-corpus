# Stereographic \(SO(3)\) zero-drift kinetic integrator — Phase-1 receipts

Script: `stereo_so3/run_discovery.py`. Numbers: `stereo_so3/results.json` (one run, 25.53 s). Seed `20270101`. Horizon \(T=10^4\) unless a row says otherwise. This file is the Phase-1 discovery record. No Lean, no R4 engine, no PR.

## Setup

Free asymmetric Euler top, \(I=(2,4,5)\) so \(I_1+I_2\ge I_3\), \(m_0=(1,1/2,1/4)\), \(h=0.01\). Casimir \(C_0=\|m\|^2=21/16=1.3125\). Energy \(E_0=\sum m_i^2/(2I_i)=0.2875\). Each macrostep is the Strang split of the three principal-axis Hamiltonians: substep lengths \((h/2,h/2,h,h/2,h/2)\), five rotations, angle \(\theta=h_{\mathrm{sub}}\,m_i/I_i\).

Spherical oscillator on \(S^2\), \(V=\kappa s_z^2/2\) with \(\kappa=1\), \(h=0.05\), \(s_0=(3/5,4/5,0)\), \(v_0=(0,0,1/2)\). Then \(s_z=0\), the projected force is \(0\), and \(E_0=\|v\|^2/2=1/8\). \(\gamma=0\) is BAB. The noised run is BAOAB with \(\gamma=0.05\), \(kT=0.1\), same seed; only the norm defect is a constraint metric there.

Reference trajectory for the deterministic Euler top is float64 Rodrigues under the same split. Cayley means the trig-free retraction with parameter \(t=\theta\), so \(\cos\phi=(1-t^2)/(1+t^2)\). That map is a different integrator from Rodrigues. BF16 is float32 rounded by adding `0x7FFF` plus the lost LSB and masking `0xFFFF0000`.

Shell snap builds the exponential target with `sin`/`cos`, then replaces it by an integer quaternion of norm \(N=5^k\). The group action that is applied is rational. The selection of the target is not trig-free. The pure rational path is the `Fraction` Cayley retraction, which never calls `sin`, `cos`, or `sqrt`.

## 1. Stereographic certificate and the ring

Ptolemy chart \((u,v)=(2,0)\) maps to \((4/5,0,3/5)\). Squared norm minus 1 is the rational `0`. Lift \(q=(2,0,1,0)\), \(N(q)=5\). Hamilton matrix over \(\mathbb{Q}\):

\[
R(q)=\frac1{5}\begin{pmatrix}3&0&4\\0&5&0\\-4&0&3\end{pmatrix}.
\]

\(R e_3=(4/5,0,3/5)\) matches the stereographic point. \(R^\top R-I\) has Frobenius norm the rational `0`. \(\det R=1\). Square: \(q^2=(3,0,4,0)\), \(N=25\), reduced denominator \(25\).

\(\mathbb{Z}[1/25]=\mathbb{Z}[1/5]\) as rings: both are the localization at the prime \(5\), and \(25=5^2\). One norm-5 quaternion already lands in \(SO(3,\mathbb{Z}[1/5])\). A larger power raises the exponent and stays in the same ring.

Hurwitz times a norm-5 rotor: \((1,1,1,1)(2,1,0,0)=(1,3,3,1)\). Reduced denominator of \(R\) is \(5\), with \((v_2,v_5,\mathrm{cofactor})=(0,1,1)\). The factor \(2\) cancels. This product does not force a denominator in \(\mathbb{Z}[1/10]\setminus\mathbb{Z}[1/5]\).

Gaussian cube computed as a quaternion: \((1+2i)^3=(-11,-2,0,0)\), norm \(125\). The complex modulus is \(\sqrt{125}=5\sqrt{5}\notin\mathbb{Q}\), so this odd power is not a rational point of \(SO(2)\). Even powers of \(1+2i\) do give rational rotations in \(\mathbb{Z}[1/5]\). Terminating decimals are the larger ring \(\mathbb{Z}[1/10]\); the measured matrices use only the prime \(5\).

## 2. Two angles on the shell \(N=5^k\)

Jacobi: \(r_4(n)=8\sum_{d\mid n,\,4\nmid d}d\). For \(n=5^k\) every divisor is \(1\bmod 4\), so

\[
r_4(5^k)=8\cdot\frac{5^{k+1}-1}{4}=2(5^{k+1}-1).
\]

The closed form in the brief matches this for \(k=1..6\). Enumeration matches for \(k=1..5\): \(48,248,1248,6248,31248\). Enumeration was not run at \(k=6\) (\(r_4=156248\)).

**Global minimum separation**, when a pair with dot product \(N-1\) exists. Witness `has_dot_N_minus_1` is true for every fully listed shell \(k=1..4\). The rotation angle is \(\Delta\theta_{\min}=2\arccos((N-1)/N)\):

| \(k\) | \(N\) | \(\Delta\theta_{\min}\) (rad) |
|------:|------:|-------------------------------:|
| 1 | 5 | 1.2870022175865685 |
| 2 | 25 | 0.567588218416656 |
| 3 | 125 | 0.25315117192544795 |
| 4 | 625 | 0.11315217536768202 |

**Identity gap**, the angle that governs snap-to-identity. For even \(k=2m\), \(W=5^m\), \(N=W^2\), the neighbor \((W-1,x,y,z)\) exists if and only if \(2W-1\) is a sum of three squares. `exists_t1` is true for every even \(k\) tested through \(k=16\). The rotation angle is exact:

\[
\Delta\theta_{\mathrm{id}}(5^{2m})=2\arccos\bigl(1-5^{-m}\bigr)=2\arccos\bigl((W-1)/W\bigr).
\]

A principal-axis target with rotation angle \(|\theta|<\Delta\theta_{\mathrm{id}}/2\) is certified to snap to \((W,0,0,0)\). Measured:

| \(k\) | \(q_0\) of the neighbor | \(\Delta\theta_{\mathrm{id}}\) | \(\Delta\theta_{\mathrm{id}}/2\) |
|------:|------------------------:|-------------------------------:|----------------------------------:|
| 2 | 4 | 1.2870022175865685 | 0.6435011087932843 |
| 4 | 24 | 0.567588218416656 | 0.283794109208328 |
| 6 | 124 | 0.25315117192544795 | 0.12657558596272397 |
| 8 | 624 | 0.11315217536768202 | 0.05657608768384101 |
| 10 | 3124 | 0.0505977918983158 | 0.0252988959491579 |
| 12 | 15624 | 0.02262753767925635 | 0.011313768839628174 |
| 14 | 78124 | 0.010119299306491485 | 0.0050596496532457425 |
| 16 | 390624 | 0.00452548436501748 | 0.00226274218250874 |

Odd shells have no integer-norm identity. The odd rows in `identity_neighborhood` are the best point found with scalar part within 64 of \(\lfloor\sqrt N\rfloor\), and `exists_t1` is false. They are a bounded search, not a global nearest-neighbor proof. At \(k=1\) the point is \((2,1,0,0)\) at angle \(0.9272952180016123\).

\(\Delta\theta_{\min}\) and \(\Delta\theta_{\mathrm{id}}\) disagree for even \(k\ge 2\). Close pairs sit near angle \(\sim N^{-1/2}\). The identity cell is larger. Mean spacing on the 3-sphere scales as \(r_4(N)^{-1/3}\). A radius-2 lattice box is an uncertified search. `snap_local` numbers below are labeled that way.

`snap_axial` (used for the Euler top) returns the identity on the Voronoi test above. Off that cell it scans \(w\) downward under a Cauchy bound and stops after 4000 values of \(w\). Full-shell brute comparison stored in `results.json` is for `snap_local`, not for `snap_axial`: at \(k=2\), 0 mismatches in 80 uniform samples; at \(k=4\), 1 mismatch in 40. Small-angle rows whose reported snap angle equals the requested \(\phi\) are identity snaps. The number is the rotation that was discarded.

Resolution requirement, computed from the identity-gap formula and not run as a dynamics case: \(\Delta\theta_{\mathrm{id}}/2<10^{-7}\) first holds at even \(k=42\) (\(\arccos(1-5^{-21})=6.495\times 10^{-8}\)). At \(k=40\) the half-gap is still \(1.445\times 10^{-7}\). The identity scalar \(W=5^{21}\) is 49 bits.

## 3. Bit growth (SOP-27)

Fixed rotor \((2,1,0,0)\), norm 5, content stays 1 at every checkpoint. Reduced denominator of \(R\) in bits:

| \(T\) | raw component bits | reduced \(R\) denominator bits |
|------:|-------------------:|-------------------------------:|
| 1 | 2 | 3 |
| 10 | 12 | 24 |
| 100 | 116 | 233 |
| 1000 | 1161 | 2322 |
| 10000 | 11610 | 23220 |

Predicted \(\lfloor T\log_2 5\rfloor+1=23220\). Match is exact. Growth is \(\Theta(T)\) bits, which is exponential in the magnitude.

Cycled distinct norm-5 generators, same checkpoints, content removed before the denominator count. At \(T=10^4\): raw component bits \(11610\), content integer has \(8705\) bits, reduced denominator bits \(5810\), norm bits \(5810\). Content cancellation cuts the pure-power count and leaves \(\Theta(T)\) growth. The content integer is in `results.json` and is not copied here.

Additive update \(q\leftarrow q+(0,1,1,0)\) leaves the \(\{2,5\}\)-smooth norms at step 1: \(q=(1,1,1,0)\), \(N=3\), cofactor \(3\).

Multiplicative update by \((2,1,0,0)\) for 200 steps keeps cofactor \(1\). Final norm has bit length \(465\), which is the bit length of \(5^{200}\).

State-dependent exact Cayley (bit cap \(8000\), checked after the step, so one step overshoots):

- Euler: stops at step 2. Step 1 denominator bits \(1886\), Casimir defect exactly \(0\), energy defect numerator \(3737\) bits over denominator \(3768\) bits. Step 2 denominator bits \(170919\), Casimir defect exactly \(0\), energy numerator \(341804\) bits over denominator \(341834\) bits. Both energy defects are positive.
- Sphere: 4 steps, final denominator bits \(69574\). At steps 1, 2, and 4, \(\|s\|^2-1\) and \(s\cdot v\) are exactly \(0\). Energy defect at step 4 has numerator \(92745\) bits over denominator \(92763\) bits, and is positive.

The rational retraction preserves the sphere constraints and the Euler Casimir in exact arithmetic. It does not preserve energy. The closed reverse of the rational sphere step was not executed: the forward leg aborted at step 4 with \(69574\) denominator bits, under a \(12000\)-bit guard. The stored \(s\) and \(v\) residuals are that unfinished forward state. Bit-exact reversibility of \(h\mapsto -h\) is the algebraic shape of the step and is unmeasured past this wall.

## 4. RNS / CRT

Independent scalar quaternion product modulo a prime pool, CRT-lifted and compared with the bigint product. This is not `kernels#123` (a glibc ULP / INT8 certificate) and not `kernels#128` (an algebraic GEMM study). `k126_quat.py` was not imported.

Increment \((2,1,0,0)\), norm 5.

| pool | moduli | product bits | alias step | modular \(M^\top M-N^2 I\) failures |
|------|--------|-------------:|-----------:|-------------------------------------:|
| six primes near \(10^9\) | 1000000097, 1000000093, 1000000087, 1000000033, 1000000021, 1000000009 | 180 | 155 | 0 |
| two primes near \(2^{31}\) | 2147483647, 2147483629 | 62 | 53 | 0 |

Alias steps match \(\mathrm{product\ bits}/(\tfrac12\log_2 5)\): \(180/1.160964\approx 155.04\), \(62/1.160964\approx 53.40\). After alias the residues still satisfy the modular orthogonality identity. The integer embedding that CRT recovers is a different quaternion. An int32 or int64 product does not carry a norm-5 rotor out to \(T=10^4\). The fixed-rotor component at that horizon is \(11610\) bits.

## 5. Euler top, \(T=10^4\), \(h=0.01\)

Float64 Rodrigues final momentum \((1.0170427274229243,\ -0.20914967777351648,\ -0.4841286015960849)\). Distance from \(m_0\) is \(1.0208469639107114\). That distance is the scale of the true motion.

`final_quat_norm` in the JSON is \(\|q\|^2\), because the logger stores `dot(q,q)`. The orthogonality column on the Euler quaternion path divides by \(\|q\|^2\) inside `quat_to_mat_np`, so a drifted quaternion is forced back onto a rotation before that Frobenius number is taken. Orthogonality drift of an unnormalized matrix is the separate attitude stress in §7.

| method | max \(\lvert C-C_0\rvert\) | final \(\lvert C-C_0\rvert\) | max \(\lvert E-E_0\rvert\) | final \(\lvert E-E_0\rvert\) | \(\|q\|^2\) final | \(\|m-m_{64}\|\) |
|--------|---------------------------:|-----------------------------:|---------------------------:|-----------------------------:|------------------:|-----------------:|
| f64 Rodrigues | \(3.064\times 10^{-14}\) | \(7.327\times 10^{-15}\) | \(2.936\times 10^{-8}\) | \(2.390\times 10^{-8}\) | \(1+1.29\times 10^{-14}\) | 0 |
| f32 Rodrigues | \(1.062\times 10^{-3}\) | \(1.059\times 10^{-3}\) | \(2.546\times 10^{-4}\) | \(2.540\times 10^{-4}\) | 0.9996052980422974 | 0.003764921356114709 |
| f32 Rodrigues + Casimir/attitude renorm | \(3.576\times 10^{-7}\) | \(1.192\times 10^{-7}\) | \(2.420\times 10^{-5}\) | \(2.420\times 10^{-5}\) | \(1+1.19\times 10^{-7}\) | 0.000673007005216497 |
| f32 Cayley | \(5.515\times 10^{-4}\) | \(5.513\times 10^{-4}\) | \(1.262\times 10^{-4}\) | \(1.262\times 10^{-4}\) | 1.0021889209747314 | 0.9762741718223708 |
| f64 Cayley | \(3.908\times 10^{-14}\) | \(2.132\times 10^{-14}\) | \(9.269\times 10^{-8}\) | \(7.991\times 10^{-8}\) | \(1+3.07\times 10^{-13}\) | 0.9774911164198371 |
| bf16 Rodrigues | \(4.873\times 10^{-4}\) | \(4.873\times 10^{-4}\) | \(4.873\times 10^{-5}\) | \(4.873\times 10^{-5}\) | 1.269500732421875 | 1.0201449075866826 |

f32 Cayley versus f64 Cayley differs by \(0.0035724965059487726\) in momentum. The \(0.977\) gap against Rodrigues is the retraction, shared by both widths. BF16 final momentum is \((1,\ 0.5,\ 0.2490234375)\): one ulp off \(m_3\), distance \(9.766\times 10^{-4}\) from \(m_0\), and distance \(1.02014\) from the float64 state. The BF16 state is frozen at the initial condition up to that ulp. Float64 energy error stays near \(2\times 10^{-8}\) from max to final; that is splitting bias of this Strang step. Float32 Casimir ends at its maximum, a secular norm defect. No time series was stored, so the shape between the checkpoints is unmeasured.

Shell snap, `snap_axial`, \(50000\) substeps, `snap_fail=0` on every \(k\):

| \(k\) | identity snaps | nontrivial | max \(\lvert C-C_0\rvert\) | final \(\lvert E-E_0\rvert\) | \(\|m-m_0\|\) | \(\|m-m_{64}\|\) | max reported quant (rad) |
|------:|---------------:|-----------:|---------------------------:|-----------------------------:|--------------:|-----------------:|-------------------------:|
| 4 | 50000 | 0 | 0 | 0 | 0 | 1.0208469639107114 | 0.0024999999999099818 |
| 8, 12 | 50000 | 0 | 0 | 0 | 0 | 1.0208469639107114 | 0.0025000000000876175 |
| 16 | 30000 | 20000 | \(1.304\times 10^{-12}\) | 0.01725260927215455 | 0.8983947789004887 | 0.6771907827625828 | 0.002059096723485876 |

For \(k\le 12\), \(\Delta\theta_{\mathrm{id}}/2\) is larger than every requested substep (the largest discarded angle in the log is \(0.00250\)). Every substep certifies to the identity. Casimir and energy stay exact because \(m\) stays at \(m_0\). The trajectory error is the entire float64 motion.

At \(k=16\), \(\Delta\theta_{\mathrm{id}}/2=0.002263\). Twenty thousand substeps leave the identity cell. Casimir stays at \(1.3\times 10^{-12}\) because \(5^{16}=152587890625<2^{53}\) and each applied matrix is orthogonal over \(\mathbb{Q}\); the float64 readout is one ulp. Energy error \(0.01725\) and trajectory error \(0.677\) are the quantization. Against float32 Rodrigues, the trajectory error is \(179.9\times\) larger (\(0.6771907827625828/0.003764921356114709\)). Against float64 energy error \(2.3896601031303533\times 10^{-8}\), the shell energy error is \(7.220\times 10^{5}\) times larger.

## 6. Sphere, \(T=10^4\), \(h=0.05\), \(\gamma=0\)

Float64 Rodrigues final \(s=(0.5441108057943033,\ 0.7254810743913505,\ 0.42145063971701013)\).

| method | max \(\lvert\|s\|^2-1\rvert\) | final \(\|s\|^2\) | max \(\lvert E-E_0\rvert\) | final \(E\) | \(\|s-s_{64}\|\) |
|--------|-------------------------------:|------------------:|---------------------------:|------------:|-----------------:|
| f64 Rodrigues | \(3.575\times 10^{-14}\) | \(1+3.13\times 10^{-14}\) | \(7.165\times 10^{-5}\) | 0.12505759094591787 | 0 |
| f32 Rodrigues | \(3.684\times 10^{-5}\) | 0.999968409538269 | \(7.179\times 10^{-5}\) | 0.12505420669913292 | 0.0006349993981184938 |
| f32 + renorm | \(2.384\times 10^{-7}\) | 0.9999999403953552 | \(7.163\times 10^{-5}\) | 0.1250484548509121 | 0.00041511022442912465 |
| f32 Cayley | \(7.862\times 10^{-5}\) | 0.9999257326126099 | \(7.085\times 10^{-5}\) | 0.12504541501402855 | 0.002970252821080412 |
| bf16 Rodrigues | 0.1307525634765625 | 0.9585199356079102 | 0.045816294848918915 | 0.08108353614807129 | 1.5466652453966996 |

Energy error of the deterministic float methods sits near \(7\times 10^{-5}\) and is essentially the same for f64, f32, and f32+renorm. On this potential and step, the constraint defect moves and the energy defect does not. Cayley’s extra trajectory error is \(0.00297\).

BAOAB noise, same seed: f32 max norm defect \(1.335\times 10^{-5}\), final \(\|s\|^2=1.000012755393982\). With renorm, max norm defect \(2.384\times 10^{-7}\), final \(\|s\|^2=1\). Final energies \(0.03765\) and \(0.20989\) are the thermostat, not a conservation score.

Shell snap uses `snap_local`. Half-drift angle at the initial data is \(\|v\|\,h/2=0.0125\).

- \(k=8\): \(\Delta\theta_{\mathrm{id}}/2=0.05658>0.0125\). The identity Voronoi applies. Measured: `snap_fail=0`, integer third-column norm deficit \(0\), energy exactly \(0.125\), max quant angle \(0.0124999999999787\), image of \(e_3\) is \(e_3\). The step is discarded and, because \(s_z\) stays \(0\), the force stays \(0\). The trajectory is frozen by the certificate.
- \(k=12\): \(\Delta\theta_{\mathrm{id}}/2=0.01131<0.0125\), so a closer shell point exists. The run still reports energy exactly \(0.125\), quant angle \(0.0124999999999787\), image of \(e_3\) equal to \(e_3\), float norm defect \(3.33\times 10^{-16}\). That freeze is the radius-2 box returning the identity. It is not a certificate that the \(k=12\) shell cannot represent the step.

## 7. Attitude-matrix stress and reversibility

Unnormalized matrix accumulation, \(T=10^4\), random axes, angle parameter \(\phi=0.05\), seed `20270101`. The Cayley column passes \(t=\phi\) into the retraction, so its geometric angle is \(2\arctan(0.05)\), a different step from Rodrigues.

| method | max \(\|R^\top R-I\|_F\) | final \(\|R^\top R-I\|_F\) | final \(\det R-1\) |
|--------|-------------------------:|---------------------------:|-------------------:|
| f64 Rodrigues | \(8.574\times 10^{-13}\) | \(8.574\times 10^{-13}\) | \(7.425\times 10^{-13}\) |
| f32 Rodrigues | \(2.066\times 10^{-4}\) | \(2.066\times 10^{-4}\) | \(1.788\times 10^{-4}\) |
| f32 + column renorm | \(4.963\times 10^{-7}\) | \(1.633\times 10^{-7}\) | \(1.195\times 10^{-7}\) |
| f32 Cayley | \(1.532\times 10^{-3}\) | \(1.532\times 10^{-3}\) | \(-1.327\times 10^{-3}\) |
| bf16 Rodrigues | 0.3713784260794346 | 0.3446997420348297 | \(-0.18298236466944218\) |

Reverse test, \(T=2000\) forward then \(T=2000\) backward, error \(\|m_{\mathrm{back}}-m_0\|\) or \(\|s_{\mathrm{back}}-s_0\|\):

| method | Euler | sphere |
|--------|------:|-------:|
| f64 Rodrigues | \(2.128\times 10^{-14}\) | \(1.389\times 10^{-13}\) |
| f32 Rodrigues | \(3.461\times 10^{-4}\) | \(5.840\times 10^{-5}\) |
| f32 + renorm | \(8.917\times 10^{-5}\) | \(1.194\times 10^{-4}\) |
| f32 Cayley | \(2.972\times 10^{-4}\) | \(5.217\times 10^{-4}\) |
| bf16 Rodrigues | \(9.766\times 10^{-4}\) | 0.5065701007843018 |

On this horizon, renormalization tightens the Euler reverse error and loosens the sphere reverse error. Both remain far from float64. The BF16 Euler reverse error is one ulp because the momentum barely left \(m_0\).

## 8. Cost against float32, and the kill

No flop counter was timed. Structural cost of one macrostep:

- Rodrigues: five principal rotations, two transcendental evaluations each, plus the cross-product form. Float32 finishes \(T=10^4\) with Euler trajectory error \(3.8\times 10^{-3}\) and Casimir defect \(1.1\times 10^{-3}\). Renorm cuts the Casimir defect to \(1.2\times 10^{-7}\) and the trajectory error to \(6.7\times 10^{-4}\), and changes the reverse error in opposite directions on the two systems.
- Cayley: no transcendental call, a handful of multiplies, and a different trajectory. Euler momentum error against Rodrigues is \(0.977\) in float64 already.
- Exact \(\mathbb{Q}\): Euler denominator hits \(170919\) bits at step 2. Sphere denominator hits \(69574\) bits at step 4. The kinematic norm-5 rotor hits \(23220\) denominator bits at \(T=10^4\).
- Shell snap at \(k\le 12\): exact conservation of a state that never moves. Trajectory error equals the motion, \(1.021\).
- Shell snap at \(k=16\): nontrivial on \(20000/50000\) substeps, trajectory error \(0.677\), energy error \(0.017\).
- RNS: bounded modular multiplies, alias at step 53 (62-bit product) or step 155 (180-bit product), modular orthogonality still 0 after the alias.

SOP-27 kill stands on the measured horizon. Pure exact \(\mathbb{Q}\) grows \(\Theta(T)\) denominator bits, and the state-dependent Cayley grows much faster than the fixed rotor. Snap onto \(N=5^k\) removes the bit growth and, at every shell whose identity cell contains this step (\(k\le 12\), and the sphere’s \(k=8\)), replaces the dynamics by the identity. The first even shell whose identity half-gap drops below \(10^{-7}\) is \(k=42\), with a 49-bit identity scalar. That shell was not integrated. Carrying the fixed norm-5 rotor to \(T=10^4\) inside RNS takes a modulus product wider than the \(11610\)-bit component. int32 and int64 products alias while the modular orthogonality identity continues to hold, which is a false certificate if the CRT lift is not checked against the bigint.

## 9. Answer to the \(PSL(2)\) split

Computed on the same norm-5 lift \(q=2+j\). The matrix is \([[2,i],[i,2]]\), determinant \(5\), \(\mathrm{tr}^2/\det=16/5<4\), so the class is elliptic. It is not an element of \(PSL(2,\mathbb{R})\). Stereographic coordinate of \(R e_3\) from the north pole is the rational \(u=2\). The chart \(x=1-u^2\) has derivative \(-2u\), which vanishes at \(u=0\). That chart is a degree-2 ramified cover. The equant clock (hyperbolic fractional-linear action on \(\mathbb{R}P^1\)), this stereographic rotor (compact \(PSU(2)\) on \(\mathbb{C}P^1\), norm a power of 5), and the quadratic grading \(x=1-u^2\) are three different algebraic objects on this certificate.

## Verdict

`HOLD_NO_PR` for a zero-drift \(\mathbb{Z}[1/10]\) kinetic stepper on this evidence. The rational orthogonality certificate is real and exact on the single stereographic lift. Over \(T=10^4\) kinetic steps the same construction either explodes in denominator bits, aliases inside an int64 residue system, or snaps the step to the identity and reports a perfect Casimir.
