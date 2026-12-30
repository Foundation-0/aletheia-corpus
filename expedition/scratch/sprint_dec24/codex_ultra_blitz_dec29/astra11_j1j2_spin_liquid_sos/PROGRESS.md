# ASTRA-11 work log

* Confirmed Strike 03 values -10451/20000 and -4307/6250. The 6 by 6 cut was left open there. Aim for a reduced cone calculation on three six-spin rings. Use the transverse dihedral group and column exchange in addition to total spin.
* The g=3/5 crossing has a negative staggered mode. Do not apply the positive-crossing proof directly at this point.
* Built the 18-spin basis with 105 sectors (largest 1,130), including the spin-flip dimension check and full reconstruction of the irreducible single-ring tensors. Corrected the orientation of the second standard S3 vector during numerical validation.
* The g=1/2 search converged at -503815/1000000. Exported and checked 32,420 positive Gram pivots. The last step at this stage was the cone check.
* Constructed the 16-site D4 cluster with long-range zero-sum weights for g=3/5. Integer Cholesky columns are in certificate/local*.bin.
* lean_handoff.json passes verify_handoff.py on 8 spins, all 256 pivots.
* Initial g=1/2 integer cone run on all 105 sectors gave maximum packed error row sum 10219239822622748307/75557863725914323419136. The production checker uses a direct Frobenius test to cover asymmetric intermediate floors. The 6 by 6 square witness is exported. Started the g=2/5 solve.
* All 325 binary factors and both endpoint checks are assembled. The standalone handoff passed all three flag modes. The mutation suite rejected 51/51 corruptions. Independent direct computational-basis lifts and the normalized trace checks passed.
* Standard isolated verifier passed all 106,930 triangular roots and all four bounds. Launched the remaining parity runs. The slider agrees with the rational chords on all 2,001 positions.
* All three full replays and three handoff replays returned 0 with empty stderr and matching stdout. Final report and manifests written.
