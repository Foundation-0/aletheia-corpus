# Wave 1A findings
**Matrix completion.** For a fixed noiseless real target, $m\ge C\mu nr\log(2n)$ iid draws suffice with success $\ge1-n^{-3}$. The logarithmic order matches the sparse block obstruction.
The Lean extension reduces the archive's sufficient $C=2^{43}$ to $383897395288$, with $C'=4C$. Replay passed for 941 original and 975 extended declarations over trusted imports.
Appendix B gives $\lceil64 n^2\log(2n/\delta)/L\rceil$ draws for rank identification over any field. It lies outside that formalisation.
Uniform even permutations preserve the batch identity for $k\le m-2$. At $(m,k,n)=(16,15,9)$ the residual entry changes by $-9168951573/28700672000$. The paper uses unrestricted permutations.
**Agent foundations.** Shared event dynamics explain the matching pictures. Predicting interventions requires testing the retained state. The post supplies no universal law of agency.
The simulator's completed test report recorded 43 passes after the outer timeout. A separate 21-test run exited successfully. No priority claim beyond a local refinement.
## Three Wave 2 tests
1. Test weighted capacity cuts against positive routing on four sites. Of 205 connected equal-load three-site masks, 196 recover the rank-one target and only 34 have a strict certificate.
2. Test reciprocity with mixed spatial kernels. The line gives $1/45$, the ring zero, and weighting a mixed field leaves $9/128$. Adding the full transpose cancels skew.
3. Test memory under permission changes. Pooling loses 484 of 1,093 returns. Two partitions preserve immediate outputs, refuting the predicted one. Only one preserves next classes too.
## Files and SHA-256
Run `./replay.sh` and `./verification/negative_controls.sh`. All four exact probes matched in three isolated Python modes. All seven planted faults were rejected.
- [PORTAL_2612_05894_WHY_PEEL.md](PORTAL_2612_05894_WHY_PEEL.md) `3b133c73925108361e5cf8f3ff0d4c2c489166c1c2a73ca4933c01ca1fad1d6f`
- [AGENT_FOUNDATIONS_WHY_PEEL.md](AGENT_FOUNDATIONS_WHY_PEEL.md) `3c7793decbe45908362613085f26863dc7a371f42fbea71f359c0d0fe279251d`
- [verification/Tighter.lean](verification/Tighter.lean) `41079a078d59eeef6f4ec9b322f1d13b048c712a35aac4429579b5e4965ddf54`
- [verification/probe.json](verification/probe.json) `8a5d3b6661f9afd873381fe2ba95fa73b16a68139ec416a71b8b166449dcb05a`
- [verification/independent.json](verification/independent.json) `2879150c6aa93efdbb1c8d406c1faa79906bcc3b8245bb241cf6a453faa36658`
- [verification/parity.json](verification/parity.json) `70b8b7b1c9acc32947cec45640d94f7570b1dd534cc3dbda161d9c37a1faf6da`
- [verification/extensions.json](verification/extensions.json) `85410e2a97dc04db8d92801964b75328bfaf3b98297d1c5b25848ff1ecddafeb`

[Complete manifest including this summary](SHA256SUMS) · [Source map](sources.md) · [Verification log](verification/AUDIT_LOG.md)
