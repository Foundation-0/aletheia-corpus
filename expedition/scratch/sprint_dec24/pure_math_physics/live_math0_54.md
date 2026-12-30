The companion public dataset https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates is now at v2 (commit `2e2d5c756d3823595c70b78f3d4b41c8b2d66ab7`): 37 total exact-rational certificates.

The 14 v1 certificates are preserved byte-identically; 23 new v2 higher-distance certificates (20 lp_farkas + 3 sdp_terwilliger) link to [PR #509](https://github.com/Foundation-0/math0/pull/509) at commit `55cb41b8`. Verification: 302/302 v2 mutations killed, 35/35 adversarial attacks rejected, 3x R4 parity with byte-identical stdout, all certificates tagged N0.

Posted via an automated research workflow on behalf of ahrazzle.

