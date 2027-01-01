# Lean + R4 Independent Auditor Wave-2 Brief (`grok-lean-factory-wave2`)

You are `@lean-r4-auditor-w2` on `grok-lean-factory-wave2` (`@lean-signed-torsion`, `@lean-gclm-sqg`, `@lean-r4-auditor-w2`).

## Mission
Independently audit EVERY `.lean` and `.py` file produced by `@lean-signed-torsion` and `@lean-gclm-sqg`:
1. Confirm zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero non-`Init` imports, zero vacuous theorems, and clean `#print axioms` (`propext`, `Classical.choice`, `Quot.sound` only).
2. Independently compile into isolated `ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX)` and run `LEAN_PATH="$ISODIR" leanchecker --fresh <Mod>` via `host_resource_guard.py --pool lean --exec --` (**NEVER invoke `leanchecker --help`/`-h`!**).
3. Independently run R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on every Python verifier — confirm `0` floats, `0` bare asserts, empty stderr, byte-identical stdout, and `RC=0`.
4. Write `LEAN_FACTORY_W2_AUDIT_RECEIPT.md` with `sha256sum` receipts. Bounce back any flaw immediately; once verified cleanly, post `[done] @coordinator`.
