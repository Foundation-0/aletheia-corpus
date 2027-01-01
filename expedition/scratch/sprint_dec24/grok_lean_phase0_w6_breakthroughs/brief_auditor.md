# Brief: Independent Pure-Init Lean 4.37.1 & R4 3-Mode Auditor (Phase-0 Wave-6 Promotions)

You are `lean-auditor-w6`. Independently audit every `.lean` and `.py` deliverable produced by `@lean-w3-triad-rigidity` and `@lean-lucas-snf-torsion`.

## STRICT AUDIT CHECKLIST
1. **Zero Shortcuts Scan:** Grep every `.lean` file for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `import Mathlib`. ANY hit = HARD REJECT!
2. **Standalone `lean` + `leanchecker --fresh` (ISOLATED DIR):**
   - Wrap EVERY Lean compile & `leanchecker --fresh` call in `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait 120 --exec -- ...`.
   - **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1)!
   - Copy `<Mod>.lean` into `/tmp/lean_w6_<name>`, run `lean -o <Mod>.olean <Mod>.lean`, then `LEAN_PATH=/tmp/lean_w6_<name> leanchecker --fresh <Mod>`.
   - Verify `#print axioms` on key main theorems shows ONLY standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice` or empty).
3. **Mathematical Substance Audit:** Reject unverified checkers (`decide` on unproved `rankMod`/`sturm` without soundness theorem!), vacuous hypotheses, or arithmetic filler. Every theorem MUST prove the genuine mathematical claim!
4. **R4 3-Mode Python Verification:** Run companion `.py` scripts under `-I -B`, `-I -O -B`, `-I -B -W error` — require `rc=0`, empty `stderr`, 0 bare `assert`s, byte-identical stdout sha256.
5. Save `LEAN_W6_AUDIT_RECEIPT.md` and bounce actionable line-level fixes immediately until both modules are 100% GREEN!
