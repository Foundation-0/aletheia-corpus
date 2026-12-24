# W11-A · LPI-210 · Peel 4 · 20 December 2026
[Report and reproduction](SOP27_WHY_PEEL_W11A_COMPOSITIONAL_BIRTH.md) · [Probe](scripts/probe_w11a_compositional_birth.py) · [Results](w11a_results.json) · [Log](w11a_verification.log)
Guarded offline CPU FP32, minimum 12 GiB. Wall times include guard startup.
R4 PASS in order `-I -B` 80.355 s, `-I -O -B` 75.772 s, `-I -B -W error` 71.869 s.
cmp identical ×3, 5,005,737 bytes. AST asserts = 0.
JSON SHA-256 `72bb128c0e3cbe85c93dfe2073ea2d46ea422e8aaee500fa3625f300890efe70`
Probe SHA-256 `51ea5db88fcbc5dee4e7ce0814ab1683a3fe9b8285330dbd439106d665adc707`
Q0 · All five tied, L∞ 0. Bare PC3 .412–.989 versus framed .813–.989.
Q1 · Rank 0, variance 0. Q/B/I/S/H immediate digit hits ADD 0/2/2/0/1 of 36, SUB 0/4/5/0/1 of 7. Vocab hits all zero.
Q2 · ADD y₀ .724–.979, p ≤ 2/501. Echo .971–.996, all 1/501. Mean ADD/SUB h peaks .966/.821 at .1/.2.
Q3 · Max static cosine .26254, overlap .05755. Exit ADD↔SUB centered cosine .062–.205.
Q4 · Middle ADD gain less negative than passive 5/5. All-layer off Δln P₁₀ ADD −.260/−.339/−.362/+.005/−.004.
CERTIFIED_BEDROCK for zero lookup, echo counterexample and projection identity.
FALSE_BEDROCK_SUSPECT for arithmetic from shape alone, universal lock-in and universal sharpening.
OPEN_BOUNDARY for abstract value mediation and training mechanisms.
[Post hoc whitespace control](w11a_space_control.json) · ADD 19/34/35/3/0 of 36. SUB 1/7/7/0/0 of 7.
Control R4 PASS same order 15.758/19.356/15.700 s. cmp identical ×3. AST asserts = 0.
Control JSON SHA-256 `c372396ce3d0c6c4c104a1ad57a8d91ed073e1ecbb4e6ad665005dae495ea64a`
Control probe SHA-256 `26b95aecf2c3649129a59f547c2c05fcca5099189c6b6322dde9e6cb8fc008cb`
