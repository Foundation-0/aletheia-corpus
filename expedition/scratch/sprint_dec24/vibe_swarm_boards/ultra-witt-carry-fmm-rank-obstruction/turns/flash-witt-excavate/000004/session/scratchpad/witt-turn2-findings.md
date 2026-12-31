Turn 2 findings as of 2026-12-31 21:39 UTC.

Current main verifier independently replayed in all 3 modes:
- file SHA-256 7891efec5d7a4175248b9c16ef273416dc178c0f3443bba5a3997eb4b6d49b16
- std/opt/werr all rc=0, stderr 0 B, stdout byte-identical
- stdout SHA-256 05192c39c706e4f338df1eb428ede1387072ed1108a2c0d4fe1232af34224ee8
- no __pycache__
- old VERIFY_3MODE_RECEIPT.txt names stale file hash 3b9ecc... and old stdout 5e6d..., so do not use it for current file.

Binary correction provenance:
- earlier report verify_witt_carry_15_28.py SHA-256 f1de4a729f00f0c20080b7e31adbaf24c5f00854ef0cf867dfaf670c1ed3a7cd matches its sealed receipt.
- report table proves (4,5) rank 10 and (5,5) rank 10 lift; all-length pair rank floor 11 for both.
- full replay process-96116610d19e-4cec92a923bee32d647f5802 still running at 21:39, stderr 0 so far.
- combining floor with newer L>=a+b+c and local coherent boxes leaves only:
  (4,5,5): pair ranks (r_ab,r_ac,r_bc)=(11,11,11) or (11,11,12)
  (5,5,5): (11,11,11)
- (4,5,6) is entirely excluded because mixed pair rank >=11 but r<=16-6=10.

Rank 9:
- new ternary_flats.py extends local1c flat enumerator, adds catalog/pieces44 streams hyper,three,span,grow and final_hyper with >=13 points and leaf skip.
- run44 uses 12 fork workers; final rank-nine hyperplane runs incomplete and excluded from seal.
- double_exclusion handles k=4 exceptional attachment: 134 basis intersections over 11 templates, all empty.
- attachments receipt counts 19,876 + 598 + 5,467 + 27,908 + 18,688; report also says 81,826 projective rank-three matrices.
- coherent pair lift handles all third-mode relations by unit minor; no separate third-factor census needed after coherence.
- at L=13,r=9,c=4, relation space of 13 pair points has dim 4 and third rows must basis it; all 3 pair ranks 9.
- AST scan of ternary_flats.py and ternary_attachments.py: no assert nodes, float constants, or true-division BinOp.
- peer rank9 workers active; do not duplicate or claim result.

Prior enumerators to benchmark without contention:
1. local1c verify_cloud1_witt_thresholds.py SHA 7658ff8bc2f5f204a40577f9e0fee8a9d5400034d8f7ed3a4cf1b7ea7d7094d6; full sealed runtime ~23.5 s with 5 workers. Isolated rank8 E2 command: python3 -I -B verify_cloud1_witt_thresholds.py 3 0 4. E1 catalog command: ... 3 4 4.
2. fmm verify_witt_fmm_bridge.py SHA 7a8add0919023686d4e91a93646a420f94c3a99b9b3d8edbf625a0f8356f8d61; ranked_row(3), ranked_row(4) gives 27,179 and 27,871 systems. Custom import driver needed. Full primary sealed runtime 146.77 s but includes much more work.
3. new ternary_flats.py is extended local1c code, SHA c2e8f9b5d9aac32f774856d63f481e6e719fccb07b69640f3e1350f5c5f8bfbc.

New sealed results to add to spec:
- all primes L>=a+b+c.
- odd prime addition chain length h gives L_p*<=15h+9.
- plane-diagonal minima p=2,3,5,7 are 28,32,36,30.
- fixed-target seeds binary <3,3,3> length43 and ternary <3,3,4> length56; 970 two-term replacements, 524 obstructed,446 first lifts.
- extensions give binary/ternary lengths 96/100 for <4,4,5> and 70/74 for <3,3,6>; low ranks22/62 remain open.
- rank9 hyperplane pending; no L3>=14,L2>=17,low-rank22/62 claim.
- BINARY_PROOF.md explicitly unverified candidate; exclude from claims.
