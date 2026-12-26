# Paired-RoPE Hermitian Lift
- PR https://github.com/Moissanite-Labs/weft/pull/529
- Commit `acc187ffc4b5663b4f399f67632f195e19878c4a`
- Paired-RoPE workflow `51622281830` passed in 37 s.
- Repository CI `51622281614` passed. All 14 PR checks passed.
- Fast mode passed 367 checks in 9.45 to 9.64 s per mode. All three outputs matched with empty stderr and zero bare asserts.
- All 337 exact checks, Latin squares, swaps and 6/6 faults passed. XOR scored 100.00% on all sizes with maximum drift 2.22e-16.
- Full mode passed 419 checks. Stdout SHA-256 was `1187fe1d1c6707f67770fec8e89351e1e91d1b0917080986d5d974bd4f67e769`.
- Restoring only the printed probe script hash reproduced `475b64722694c486f933cf1ca99ec366d360af8b743fc8f622ae6d54f89e5ac2`.
- Checksums passed. The README and both copies of the PR body passed the prose gate with zero failures or warnings.
