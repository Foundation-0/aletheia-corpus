# Working notes (scratch, not shipped)
- 05:0x UTC: read c2a6085, comments, prior kappa study. phase p = w*phi/pi, E=Ec sin^2(pi p); bounces at 1/2, 3/2, 5/2.
- Plan solver: phi-Killing Ernst variables (v=ln(g_ff/sin^2), ln w, ln M, A, Y, Z + normal derivatives), Fourier-parity collocation
  in s with adaptive polar map Theta(s), dense lapse solve, DP5(4). J and Q enter as constants. Checks: Ham+mom constraints, exact Kerr-Newman (Ec=inf).
- Prior result (kappa study): at c1=0, ln(A_min/A_-) = (18 c2)^(1/3)/6 * Ec^(-2/3); brief's guesses E^-1/3, E^-1/4 to be tested, not assumed.
- 05:3x UTC: solver works. Start slice constraints 1e-12; GR mode ok. (0,.6,100) at 1.9: s2 9.551 ric 5.358 ham 7e-7; (.2,.9,100): s2 9.549 ric 2.581 ham 2e-8 (n=192, tol 1e-9, amp .1). amp=1 (too strong a map) breaks down.
- 05:5x UTC: key fixes: smooth map rebuild (low modes only), CFL-limited RK4, stored-inverse lapse. All runs reach 1.9 in ~6 s at n=192.
  Structure after 1.9: true spikes at zeros of twist momentum b (theta~1.04 and near equator) + polar plateau edge; they, not only the pole, limit resolution.
- 06:0x UTC: (0,.6,100) n=384 bmp=1 mapk=.2 smo=.1: ham 1.5e-6 at 2-1e-2, 4.3e-6 at 2-1e-3, 5e-5 at 2-3e-4. Published run counts to 1.9 only.
- Critical curve: d_c(a)=a^4/15(1+...), runs along whole extremal arc to (a,Q)=(0,1), NO Q_max<1. Exact: 16 c1(ext) = (3-a^2)atan(a)/a-(3+a^2)/(1+a^2) <0
  since d/da[a(3+a^2)/((1+a^2)(3-a^2)) - atan a] = 16a^4/((1+a^2)^2(3-a^2)^2). c2>0 on whole curve. Law on curve E^(-2/3); crossover variable lam=c1 E^(1/3)/c2^(2/3).
- 06:2x UTC: late stiffness sits at the first node at the axis: free zero-shift system is only weakly hyperbolic there (m_t=N(K-Ln), Ln_t ~ (1/th) m').
  Fix tried: p=d(ln M)/dTheta as own variable with the momentum constraint substituted (as in Gamma-type formulations).
- 06:4x UTC: spectrum of discrete system: spurious growth driven by Z (range 1e10 on one slice). Rewrite: first-order orthonormal-scaled fields
  b=chi_n/(q^2 X), g=chi_x/(sin^3 X M), a,y=phi_n,psi_n/(q sqrtX), u,f=phi_x,psi_x/(sin sqrtX M). J and Q are then free and checked.
- 06:55 UTC: frame-scaled first-order core: (0,.6,100) n=384: ham 5.9e-6 @2-1e-3, 1.8e-4 @2-1e-4; (.2,.9,100): 8.6e-6 @2-1e-4, 2.3e-4 @2-1e-5. n=256 agrees.
  Relative constraint error then grows like 1/d independent of angular grid. J (free) is a tiny remainder of huge cancelling terms.
- 07:3x UTC: start slices with tol 1e-10 cut the late error 100x. (.9,.1,30): ham 3.6e-5@2-1e-6, 2.4e-3@2-1e-7.
- Part C mechanism (HAND): after bounce 2 pole region has Kasner exponents (2/3,2/3,-1/3), V~1/d; twist share ~ V^(8/3) * V^(2/3) = d^(-10/3). Data .0316->.01->.00316: slopes 3.35,3.33.
- Part E mechanism (HAND): twisted-out middle region -> Milne exponents (1,0,0) along the slice: length ~1/K ~ 1/d, circumference const => A ~ 1/d while max|Ric3| constant. Slice stretch, not curvature.
- Bounce map in velocity regime: a_i ~ |sin x|^(-1/3) tan(x/2)^(sqrt(2/3) n_i), x=pi*phase; q_i -> 2/3 - q_i. Use for third bounce registration.
- 07:5x UTC: critical point runs: ratio to (18c2)^(1/3)/6 E^(-2/3) = .92319 .96110 .98082 (Q=0) and .92238 .96090 .98075 (a=.9,Q=.43277), Ec=1e5,1e6,1e7.
- Bounce map at pole holds to 1e-5 at bounce 2 (growth 1.4->1.6: 1.23735, 0.65315). Phase-1 pointwise error peak is a zero of the local budget on the axis; slice-normalised 1e-4.
- 08:1x UTC: beyond curve: a=.999: min over GR slices -1.508991e-4 (phi=6.288), u=min+4.14/Ec. (.9,.4355): -2.449537e-4, coefficient 2.183. Crossover F(lam) checked lam=-6..10 at 1e7.
- Now writing production files in S=continuum clone studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar.
- registration pushed: 4fd5a2e30a035065f7517fcf358b772b0018647f, sha256 482fcbf7976d5bda459cbf31006949013e253abe7c4877fc1e25eb6847d79810
- 08:4x UTC: production table work/tab.py: all nine cases beyond 2-1e-4, two grids agree within ~1%, twist share >1/2 in all nine. |Ric3|(1.9): (.9,.1,100) .003474, (.5,.5,300) .01198 = their 1120-point values.
  size=ric*A (.9,.1,30): 10 @1.9, 668 @1.99, 1.3e5 @2-1e-7.
- 05:34 UTC: verify script + results.json written (18 late runs, 32 smaller runs, ~4 min). Step control fixed for fields at round-off (Q!=0,a=0). moved-points check needs a steeper slice.
