# WORKING NOTES (2612.39689v1), persisted incrementally
Notation: h=1/(d-1), g=1-1/alpha (well-width exponent), exponents are relative to block duration X.
Paper = one displacement scale per platform level: child D=X^dl, R=X^rho, V=D^rho, W=20V.
Constraints: rho<dl<1 ; g<nu ; stage hit 1<(d-1)(rho-nu) ; connection dl+(g-rho)+(d-2)(g-nu)<0 ; Hessian 2g<nu+dl*g ; nu=rho*dl.
IDEA: put K displacement scales (types m=0..K-1) between consecutive platform levels; platforms only at type 0.
 stage at type m: x_m < (d-1)(rho_m-omega).  Limit: omega->1-2h, rho_0->1-h, dl->(1-2h)/(1-h), g*->(1-h)(1-2h)
 => alpha* = (d-1)^2/(3d-5) > (d-1)/3.  d=6: 25/13, d=5: 8/5 (paper: nothing for d<7).
Rejected ideas: moving collars (leak at last in-block gap: D*(W/R) >= 1); randomly timed larger exit ball (no net gain).
Manifold: brief's hypothesis is FALSE for fixed closed M (hard domain has size Delta/eps; net + GD beats eps^-2).
22:40 verifier runs; certificates found for d=4..12; barrier (d-2)(d-3)/(d-1)^2 has exact dual. Bug fixed in my own script: the
      manifold consistency check used the wrong side condition (correct one: d >= 1+1/beta), and the w(D)/D^b check used the wrong RHS.
TODO: write full proof of K-scale theorem (which facts change), manifold theorem, report.
22:5x: 3x R4 done, Lean blueprint written; next: report
Report written; final parity rerun matches.
