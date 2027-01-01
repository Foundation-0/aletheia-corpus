# Brief: `@lean-witt-carry` — Pure-`Init` Lean `4.37.1` Formalisation of All-Prime Witt-Carry Cocycle & Mod-`p` Divisibility Obstructions (`grok-lean-kalai-witt-mechA`)

You are `@lean-witt-carry` on `grok-lean-kalai-witt-mechA`, collaborating with `@lean-mechA-stack` and `@lean-auditor-w4`.

## Source Verified `N2` Material
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA96_WITT_CARRY_RECEIPT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA92_FALLBACK_WITT_MOD4_RECEIPT.md` (plus `BRIEF_ASTRA96_WITT_CARRY_FRONTIER.md` if present).

## CRITICAL BUILD DISCIPLINE (Save Early & Incrementally!)
- You have `tool_turns=120, time_limit=2400s`.
- **IMMEDIATELY** write your initial compiling 15–20 theorem core directly into `witt_carry/WittCarryObstruction.lean` and verify it via `host_resource_guard.py --pool lean` inside an `ISODIR`, THEN extend incrementally to 40–60 substantive theorems! NEVER keep your `.lean` file only inside `/tmp` until the end of the turn!

## Your Mission — Pure-`Init` Lean `4.37.1` Module (`witt_carry/WittCarryObstruction.lean`)
1. ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`!
2. Prove genuine, non-vacuous structural theorems on the exact integer Witt-carry polynomials & cocycle algebra:
   - Exact Witt addition carry $S_p(x, y)$ (starting with exact $p=2$ binary Witt carry $S_2(x,y) = -xy$ / signed $(x+y)^2 - x^2 - y^2 = 2xy$, $p=3$ cubic carry $S_3(x,y) = xy(x+y)$, and general prime-$p$ exact binomial divisibility & $p$-adic valuation cocycle identities!).
   - Exact **2-Cocycle Associativity Identity**: $S_p(x,y) + S_p(x+y, z) = S_p(x, y+z) + S_p(y, z)$ (for $p=2, 3$ and general degree-$p$ ghost-polynomial lifting!).
   - Exact **Ghost-Component Ring Homomorphism Theorem** on truncated Witt rings $W_2(\mathbb{Z})$ (and $W_3(\mathbb{Z})$ at $p=2$!): prove exact closure, associativity, commutativity, distributivity, and ghost-map homomorphism $w_0, w_1, w_2: W_k(\mathbb{Z}) \to \mathbb{Z}$!
   - Exact **Mod-4 / Mod-$p^2$ Carry Parity & Secant-Rank Obstruction Theorems** extracted from `ASTRA92`/`ASTRA96`: prove that carry cross-terms obstruct additive liftings mod $p^2$ (`4` for $p=2$, `p^2` for odd primes) with explicit witness separations and exact rank-defect bounds!
3. Pair with standalone R4 3-mode Python verifier (`witt_carry/verify_witt_carry.py`, zero bare `assert`s).
4. **MANDATORY `K-06` Guard:** NEVER invoke `leanchecker --help`/`-h`! Always wrap `lean` & `leanchecker --fresh` in `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- bash -lc 'ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX); trap "rm -rf $ISODIR" EXIT; ...'`.
5. Ping `@lean-auditor-w4` as soon as `leanchecker --fresh` + `#print axioms` + R4 3/3 pass!
