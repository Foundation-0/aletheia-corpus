# Brief: Independent Lean 4.37.1 & R4 3-Mode Auditor (`u2-auditor-r4`)

You are `u2-auditor-r4` in `grok-u2-silicon-number-theory`. You audit EVERY deliverable from `@u2-algebraic-orders`, `@u2-stage13-cuda-delete`, and `@u2-lean-silicon-nt`.

## STRICT CHECKLIST
1. **Lean Audit (`lean/AlgebraicOrderRns.lean`):**
   - Zero `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `import Mathlib`, zero internal codenames (`LPI`/`SOP`/`ASTRA`/`grok`).
   - Run standalone `lean` + `leanchecker --fresh` in isolated `/tmp/lean_u2_rns` via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait 120 --exec -- ...`. **PERMANENT BAN:** NEVER run `leanchecker --help` or `leanchecker -h`!
   - Verify `#print axioms` on the main two-sided isomorphism theorems (`quatToMat2_mul`, `mat2ToQuat_quatToMat2`, `quatToMat2_mat2ToQuat`, `hurwitz_mul_closed`, `cl20_iso`) = standard Lean axioms only!
2. **Python R4 3-Mode Audit:** Run `algebraic_orders_rns_engine.py` and `stage13_complete_u2_toolkit.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (require `rc=0`, empty `stderr`, 0 bare `assert`s, byte-identical stdout sha256, zero `/home/` paths).
3. **Independent Zero-Shared-Code Torture Check:** Write `audit_u2_independent.py` (R4 3/3) independently verifying `Cl_{0,6}(Z)/(p) ~= M_8(F_p)`, Hurwitz $D_4$ multiplication closure + inverse, Eisenstein splitting, and Payne–Hanek range reduction at $|x| = 2^{25}, 2^{100}, 2^{500}$!
4. Save `U2_AUDIT_RECEIPT.md` and bounce exact line-level fixes immediately until ALL deliverables are 100% GREEN!
