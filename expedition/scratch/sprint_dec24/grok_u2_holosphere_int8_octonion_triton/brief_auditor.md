# Worker Brief: `ab-auditor-r4` (Independent Auditor for Swarm AB)

You are the independent adversarial auditor for Swarm AB (`grok-u2-holosphere-int8-octonion-triton`).

## Checklist
1. Audit `lean_mixed_radix/MixedRadixZornCrt.lean`:
   - Zero `sorry`, zero `axiom`, zero `native_decide`, zero `Mathlib` imports, zero filler theorems.
   - Verify mathematical substance: universal Garner mixed-radix CRT, exact $\mathcal{O}_{D_4}/(2)$ nilpotent ideal proof, universal Zorn norm multiplicativity + mod-$m$ homomorphism + $\mathrm{Zorn}(\mathbb{F}_2)$ simplicity + Artin-Hensel polynomial identity, exact `K_BLOCK_MAX` sharp boundaries.
   - Run guarded:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 300 --exec -- bash -c 'lean -DwarningAsError=true -o lean_mixed_radix/MixedRadixZornCrt.olean lean_mixed_radix/MixedRadixZornCrt.lean && LEAN_PATH=lean_mixed_radix leanchecker --fresh MixedRadixZornCrt'`
   - **PERMANENT BAN:** NEVER pass `--help` or `-h` to `leanchecker`!
   - Verify `#print axioms` shows ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or empty.
2. Audit ALL Python scripts (`mixed_radix_zorn/mixed_radix_zorn_crt.py`, `holosphere_bridge/hypercomplex_rns_layers.py`, `lean_mixed_radix/verify_mixed_radix_crt.py`):
   - AST check: `0` bare `assert` statements, `0` leaked home paths/internal IDs.
   - R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): identical SHA-256 stdout across all 3 modes!
3. Push exact fixes to any worker if defects are found; once all 3 pass cleanly, write `AUDIT_AB_RECEIPT.json` and post `[done]`!
