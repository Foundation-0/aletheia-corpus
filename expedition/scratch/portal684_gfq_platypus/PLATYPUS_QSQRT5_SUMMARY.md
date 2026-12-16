# Portal 684 symmetric platypus channel - exact Q(sqrt5) tomography

Convention (Portal 684 summary): V:C^3->C^3(B)xC^2(E), columns
(|00>+|11>)/sqrt2, |20>, |21>; capacity log2(phi), phi=(1+sqrt5)/2.
All arithmetic exact in int/Fraction over Q(sqrt5) and Q(sqrt2).

## Field and golden ratio
- phi^2=phi+1, phi^-1=phi-1, Norm(phi)=-1, phi^k=F_k phi+F_{k-1}.
- p*=(3-sqrt5)/2=2-phi=phi^-2; 1-p*=phi^-1; (1-p*)/p*=phi.
- (1-p*)^2=p* and p*^2-3p*+1=0, all exact in Q(sqrt5).
- Bounds: 2^6942 < phi^10000 < 2^6943, i.e. log2(phi) in
  (6942/10000, 6943/10000); also 2^9 < phi^13 < 2^10.

## Isometry, Kraus, outputs
- V^dagger V = I_3 exact in Q(sqrt2); (V(x)V) Gram is I_9.
- Kraus completeness sum_e K_e^dagger K_e = I_3 exact.
- Diagonal input: N=diag(p/2,p/2,1-p) on B,
  Nc=diag(p/2+q,p/2+r) on E; traces 1, entries nonnegative.

## Coherent information slice
- Slice q=0 (equally the pure slice): Ic=H(p/2,p/2,1-p)-h(p/2).
- f'(p)=ln((1-p)^2/((p/2)(1-p/2))); f'(1/2)>0>f'(3/5) exact.
- Stationarity (1-p)^2=(p/2)(1-p/2), i.e. 5p^2-10p+4=0,
  p_opt=1-1/sqrt5. Eigen-ratios: a/b=p*=phi^-2, c/b=phi^-1.
- Value: a=phi^-1/sqrt5, b=phi/sqrt5, c=1/sqrt5, a+b=1,
  a+c-b=0, hence Ic=ln(phi) nats = log2(phi) bits; m copies m*log2(phi).
- Concavity: f''(p_opt)<0 exact in Q(sqrt5); for 0<p<1 the
  condition reduces to (p+1)(2-p)-p(1-p)=2>0.

## Cross-pillar KKT note
- Simplex-constrained concave maximisation: stationarity forces
  marginal log-eigenvalue equality, collapsing here to c^2=a*b,
  equivalently a/b=p*. Same algebraic KKT form as rate-region
  stationarity bounds; no code or vocabulary imported.

Checks passed: 44/44
Cert sha256 in receipt file. Verdict: PASS.
