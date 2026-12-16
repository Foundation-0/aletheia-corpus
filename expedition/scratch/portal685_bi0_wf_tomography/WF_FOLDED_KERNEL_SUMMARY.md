# Portal 685: Wright-Fisher two-time folded kernel (exact-Q tomography)

Clean-room derivation over the rationals; no external code, no floating point.

## Diffusion and discrete moments
- Generator L=(1/2)x(1-x)d2/dx2; monic eigenfunctions g_m, L g_m=-m(m-1)/2 g_m (m=1..4 in cert).
- For X'=Bin(M,x)/M: mu1=0, mu2=x(1-x)/M, mu3=x(1-x)(1-2x)/M^2,
  mu4=3(x(1-x))^2/M^2 + x(1-x)(1-6x(1-x))/M^3. Taylor generator expansion exact for deg f<=4.

## Folded impossibility and the quartic kernel
- Discrete dims (n2=1..4): neutral only n1 (max(0,n1-2) with fixation-row corner); neutral+folded floor(n1/2);
  +fixation-row corner: 0,0,0,1,1,2 for n1=1..6. Four-corner-only matches in this range.
- Correction: continuum antisym h(1-x)=-h(x) alone allows n1>=2 (h=x-1/2).
  The n1<=3 impossibility needs the corner condition h(0)=h(1)=0 / fixation-row bins.
- K4(x,y)=12x(1-x)(1-2x)(x-y): folded invariant, neutral (E[Y|x]=x), and its
  falling-factorial U-statistic is unbiased for n1>=4, n2>=1 (integer tables in cert).

## Selection, migration, mispolarization, inbreeding
- Selection E[Y|x]=x+s*x(1-x): E[K4]=12 s x^2(1-x)^2(2x-1); unfolded gives -s x^2(1-x)^2.
- Migration E[Y|x]=(1-m)x+m*q: E[K4]=12 m x(1-x)(1-2x)(x-q).
- Joint flip (x,y)->(1-x,1-y) with prob eps_i: folded bias exactly 0 (any eps_i);
  unfolded bias -2*eps*Ktilde, i.e. mixture (1-2eps)*Ktilde.
- Inbreeding: Var(dosage)=(1+F)*2p(1-p); P(AA)-p^2=F*p*(1-p), doubled 2F*p*(1-p).
  K4 allele U-statistic bias under paired diploid time-1 sampling: exact F-series in cert;
  time-2 allele mean alone is unbiased, so no shift from time 2 inbreeding alone.

## Verdict
- All checks passed in cert; Lean seams listed in cert (Pure-Init formalization targets).
- Files: verify_wf_folded_kernel.py, WF_FOLDED_KERNEL_CERT.json, portal685_bi0_wf_receipt.txt.
