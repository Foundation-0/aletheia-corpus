# LPI-255 Receipt: Local-vs-Global Force-Flip Crossover
- PRIMARY: brain `e0430754-5639-4194-91e2-3172eb96863c` transcript.jsonl L12024 (PI, 2026-11-24T14:54:29Z) -> L12033 (Coulomb-vs-Yukawa mapping); broadcast `c89c46d0-073a-485c-bdc3-e6cea074d5a1` L3644.
- QUANT: `track-s65-two-way-barrier-and-jensen-compute-unlock/` TwoWayTransfer.lean L34,L41,L66,L93,L545; oracle L45,L692; report L12-L21; cert `ea0e5ae60e175e73b6694a936f464a84db60aca8c82b433d4933add58d827f0d`.
- BARRIER: `track-s71-proximity-barrier-silicon-unlock/` ProximityBarrierSilicon.lean L20,L38,L90,L102,L169,L204; git `silikernels` `34e07603ab679b36c5ee5edfc10d192a58d226b2`.
- BARE OPERATOR: O(x)=a*phi(x)-b*psi(x); O_loc=b*psi, O_glob=a*phi; kappa=a/b=R(x*)=psi(x*)/phi(x*); bracket kappa in (R(x1),R(x2)).
- AFFINE: Delta(s)=rho-gamma*s, s*=rho/gamma, ceiling (rhoH-rhoB)/(gammaH-gammaB) > rhoH/gammaH iff rhoB*gammaH < rhoH*gammaB.
- POTENTIAL: V=A/r-B/(r^2+c); dVnum=B*r(r+1)(2r+1)-A(r^2+c)((r+1)^2+c); A/B=2r*^3/(r*^2+c)^2; B=A(r*^2+c)^2/(2r*^3).
- R4: stdout SHA-256 `8cf1ed607018725e1beb17ac4a838e48100cc7d093273a88890287aed2b44fcf` identical in -I -B, -I -O -B, -I -B -W error (rc=0, stderr 0 B).
- SOURCE SHA-256: TwoWayTransfer.lean `ba45f37bf96dab5e580df20aa0c656fdfceb59c69f83d2509ff4f89c226d46ca`; oracle `a5c0639aeb49b6ef554f01a7b04d9561ff4f2d974365a7a9e5df81134325ef15`; S71 Lean `e65524d00529a2098cb18fb994a6530989a1dfc0c2ce7989bfa9788b873cd7b1`.
