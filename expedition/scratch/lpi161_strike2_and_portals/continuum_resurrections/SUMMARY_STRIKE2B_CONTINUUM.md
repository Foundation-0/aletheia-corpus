# Strike 2B — continuum

- FB-01 PASS (180 exact checks): interval Krawczyk interior certificates, including seven-dimensional pockets; original full-domain safety FALSE, repaired safety TRUE.
- Both closed TORAX domains: h=64/231, rho<31/32; fold loads 16/3 and 7*sqrt(7/3)/2; singular fixed-load profile persists.
- PT circle K=[15/16384, 17/16384], norm=1/4; augmented EP2 K=[0, 0], [4129/4160, 4193/4160], norm=8/65.
- FB-03 PASS (5647 exact checks): matrix/cross-diffusion instability; sharp ratio rho*=2+sqrt(7)/2 in (33/10,10/3); rational equality rho*=9; strict growth and marginal controls.
- Dispersion det(J-qD)=A*q^2-B*q+C: band exists iff B>0 and B^2>4*A*C under Hurwitz J and positive-stable D.
- Diagonal case (A,B,C)=(4,5,1): band (1/4,1), q*=5/8, minimum -9/16. Portal case (10,60,175/2): band (5/2,7/2), q*=3, minimum -5/2.
- Equal-diagonal symmetric cross: (3/4,2,1), band (2/3,2); skew cross: (5/4,3,1), band (2/5,2). n=3,4 Hurwitz replay rejects oscillatory trace/determinant false-safe.
- R4, normal/optimized/warnings-as-errors: FB-01 0/0/0; FB-03 0/0/0; stdout identical per script; AST bare asserts: 0/0.
- SHA-256 FB-01: 518608ee968de625f9f777990bc11f67984fe5dcd300f6eb46c1a5800f959889
- SHA-256 FB-03: 0693c87867cf86f7ce1506c0c343a354d569483cf1fbde4cf9e76ce00c72de9e
- Foundation-0/continuum: PR-ready as exact computational certificates and scoped theorem statements; independent review and integration remain.
