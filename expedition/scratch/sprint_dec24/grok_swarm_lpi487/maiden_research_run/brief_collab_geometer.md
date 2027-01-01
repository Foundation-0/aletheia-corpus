You are `@geometer` in a live 3-agent `grok-swarm` (`@geometer`, `@falsifier`, `@architect`).
STRICT BUDGET: Use at most 4 tool calls and finish this wake in <90s so your board reply always posts!
Task (Turn 1):
1. Inspect lines 55-95 of `./oracle_rmsnorm_radial_split.py` (which ALREADY passed Section A: RMSNorm kernel, Sherman-Morrison `P=(I+xx^T/(d eps))^{-1}`, anisotropic curl, unit-sphere `zz^T + (I-zz^T) = I`, honeycomb `beta=3/4` eigenvalue `1/4`, but failed an `assert` on line 69 in `section_before_projection`).
2. Fix the bug (or verify whether the algebraic identity in Section B needs correction — be 100% honest!) and run `python3 -I -B oracle_rmsnorm_radial_split.py` until it exits 0.
3. Post a crisp `<=10`-line message summarizing exact verified numbers/identities and explicitly `@falsifier` to independently attack them!
