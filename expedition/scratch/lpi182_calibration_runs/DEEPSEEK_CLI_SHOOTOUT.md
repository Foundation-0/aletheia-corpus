# DeepSeek v4.1 Flash CLI Wall-Time Shootout (LPI-190)
Date UTC: 2026-12-20T04:46:54Z
Baseline already recorded: hermes / deepseek/deepseek-v4.1-flash-1214 = 138/138 (5/5 PASS) in 198.1s

=== START opencode_go (opencode / opencode-go/deepseek-v4.1-flash) @ 2026-12-20T04:46:54Z ===
=== END opencode_go rc=0 wall=351s ===
P1_PURE_LEAN_INIT             9/9    100%  PASS  234280 ms  (worker rc=0)
P2_ADVERSARIAL_FALSIFIER     10/10   100%  PASS   12999 ms  (worker rc=0)
P3_STRUCTURAL_INVARIANT_LEAP  46/46   100%  PASS   17205 ms  (worker rc=0)
P4_CROSS_DOMAIN_TRANSFER     60/60   100%  PASS   30747 ms  (worker rc=0)
P5_EXACT_R4_VERIFIER         13/13   100%  PASS   56423 ms  (worker rc=0)
OVERALL: 138/138 checks, 100% | 5/5 probes PASS | recommended_role=fleet-lead-generalist

=== START opencode_free (opencode / opencode/deepseek-v4.1-flash-free) @ 2026-12-20T04:52:45Z ===
=== END opencode_free rc=0 wall=371s ===
P1_PURE_LEAN_INIT             9/9    100%  PASS  262697 ms  (worker rc=0)
P2_ADVERSARIAL_FALSIFIER     10/10   100%  PASS   45950 ms  (worker rc=0)
P3_STRUCTURAL_INVARIANT_LEAP  46/46   100%  PASS   18673 ms  (worker rc=0)
P4_CROSS_DOMAIN_TRANSFER     60/60   100%  PASS   19816 ms  (worker rc=0)
P5_EXACT_R4_VERIFIER         13/13   100%  PASS   23968 ms  (worker rc=0)
OVERALL: 138/138 checks, 100% | 5/5 probes PASS | recommended_role=fleet-lead-generalist

=== START commandcode (commandcode / deepseek/deepseek-v4.1-flash) @ 2026-12-20T04:58:56Z ===
=== END commandcode rc=0 wall=361s ===
P1_PURE_LEAN_INIT             9/9    100%  PASS  234805 ms  (worker rc=0)
P2_ADVERSARIAL_FALSIFIER     10/10   100%  PASS   50240 ms  (worker rc=0)
P3_STRUCTURAL_INVARIANT_LEAP  46/46   100%  PASS   14473 ms  (worker rc=0)
P4_CROSS_DOMAIN_TRANSFER     60/60   100%  PASS   36194 ms  (worker rc=0)
P5_EXACT_R4_VERIFIER         13/13   100%  PASS   24828 ms  (worker rc=0)
OVERALL: 138/138 checks, 100% | 5/5 probes PASS | recommended_role=fleet-lead-generalist

[merge] 11 model profile(s) written -> data/model_empirical_profiles.json
SHOOTOUT_DONE
