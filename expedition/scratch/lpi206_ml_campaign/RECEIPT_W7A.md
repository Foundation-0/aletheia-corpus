# W7-A · Jacobian and PTQ · 20 December 2026
CPU offline, guard minimum 12 GiB. W6-B prompts, t≥1, 46 calls, 10,432 token-call pairs.
Order is Qwen / Smol / Hone. Gain, KL and PTQ rows use stored means.
nat gain -0.402748932928212 / -0.23385692154928653 / -0.022910761786518886  
frz gain -0.3924599252419419 / -0.22286893685432263 / -0.029995292269548078  
rms gain -0.001803421360570084 / -0.0048805475530091106 / 0.004190918602629831  
interaction gain -0.008485586325700015 / -0.006107437141954796 / 0.0028936118803993623  
cancel_off KL 0.2179864535171641 / 0.03727711781083186 / 0.00036549830477903905  
matched_orth_null KL 0.10928018741808089 / 0.020625336205633973 / 0.00011531799133859335  
Frozen attention gain is more negative than tail gain in 40/46 calls. Rotated writes also show excess opposition. No global contraction.

| Cell | Full4-KL | QK8-KL | Cathedral5-KL |
| --- | ---: | ---: | ---: |
| AdamW_shell | 0.006888776869080704 | 0.00687837822642195 | 0.005835457788125806 |
| AdamW_std | 0.006643656282457151 | 0.00664359981204679 | 0.005518336061397974 |
| Muon_shell | 0.014387844933576956 | 0.014359419604949603 | 0.00985977887666465 |
| Muon_std | 0.009409410147022224 | 0.009097465132873031 | 0.005553744827225581 |

V=512, d=64, L=4, seeds 0 and 1, 200 updates. AdamW_std minimizes mean KL. AdamW_shell maximizes clean and 4b accuracy.
Muon_shell has the lowest Re/Im and highest full-4b KL. Cathedral5 lowers KL for every seed and cell.
R4 PASS · -I -B / -I -O -B / -I -B -W error · 48.930 / 53.541 / 44.204 s wall · byte-identical · AST 0 bare asserts.
JSON SHA-256 `052949916174305c0dafde0fb139f9cb821110e3e39f7cc1c85502ded52b756e`  
Script SHA-256 `447c0bc6cc2380f560d091504d12e4000e95846108808e134be14262773d2646`  
[Report](REPORT_W7A_JACOBIAN_PEEL_AND_PAYOFF.md) · [JSON](w7a_results.json) · [Probe](scripts/probe_w7a_jacobian_peel_and_payoff.py)
