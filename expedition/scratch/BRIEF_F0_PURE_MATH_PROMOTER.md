# Worker Brief: `f0-pure-math-promoter` (`SOP-14`/`SOP-15`/`SOP-24` Promotion of 844 Blinded-Verified Pure-`Init` Math Theorems across `bayt-al-hikma`, `incentre-lattices`, & `math0`)

**Mission:** Surface the **`844/844 []` Pure-`Init` Lean `4.36.0`** pure-math breakthroughs from `$HOME/Projects/expedition/studies/f0-pure-math-frontier/` (`#7030`, audited `#7039` in `AUDIT_F0_PURE_MATH_DEC06.md`: `0 P0`, `6/6` `leanchecker --fresh RC=0`) directly to the team across their 3 exact `Foundation-0` home repos:

1. **Strike 2 -> `Foundation-0/bayt-al-hikma` (`$HOME/Projects/bayt-al-hikma`, UNANIMOUS `BLINDED_PASS 0|0`):**
   - Port `AlKashiIterativeCert` (`295/295 []` Pure-`Init` Lean `4.36.0`: exact-$\mathbb{Q}$ al-Kāshī $\sin(1^\circ)$ contraction $\rho = 1/625$, all-$k$ base-60/base-10 bounds, telescopic error-absorption `625/624`) + exact-$\mathbb{Q}$ Python verifier/tests (fix audit P2 `test_alkashi_cert.py:10` `-I` import cleanly!).
   - Clean branch `feat/alkashi-iterative-cert`, open `apros`-vetted PR (`[BLINDED PASS]`) + comment on `Foundation-0/bayt-al-hikma#14`!

2. **Strike 3 -> `Foundation-0/incentre-lattices` (`$HOME/Projects/incentre-lattices`, UNANIMOUS `BLINDED_PASS 0|0`):**
   - Port `IncentreCWCBridge` (`243/243 []` Pure-`Init` Lean `4.36.0`: $\mathbb{Z}[\sqrt{2}]$ shell bound `4c^2 = 8r^2 <= d^2` for `A(24,8,6)`, cyclic link `{0,1,3,8,14} mod 23`, `|C_0| <= 59 => |C| <= 82 <= 88`, honestly scoping non-cyclic links as open!) + exact-$\mathbb{Q}$ Python verifier/tests.
   - Clean branch `feat/incentre-cwc-bridge`, open `apros`-vetted PR (`[BLINDED PASS]`) + comment on `Foundation-0/incentre-lattices#103`!

3. **Strike 1 -> `Foundation-0/math0` (`$HOME/Projects/math0`, `N1` Record `|P|+|Q| = 148 < 154 < 157`, `q = 149`, Math/Kernel `PASS 0 P0`):**
   - First close the 1-line `P1-doc` note in `$HOME/Projects/expedition/studies/f0-pure-math-frontier/` (`STRIKE1_RECEIPT.md:8-9` unformalized `154` prose wording -> match the Lean proof cleanly!).
   - Create clean branch `feat/sum-or-gap-148-q149` off `origin/main` (separate from PR `#79` so zero conflict!), port `SumOrGap154Tighten` (`306/306 []` Pure-`Init` Lean `4.36.0`: `|P|=63, |Q|=85, |P|+|Q|=148`, `q=149`, `N=22,351`, `83,771,548 < 83,816,250`, gap `44,702`) + exact-$\mathbb{Z}$ verifier/tests, open `apros`-vetted PR + comment on `Foundation-0/math0#54`!

**Read Profiles & Mandatory `apros` Skill First (Bounded `<=120L` slices!):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`
- `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (**MANDATORY `SOP-24` on ALL repo docs, PRs, and issue comments!**)

## Strict Hygiene & Verification Gates (ALL 3 Repos)
- **NEVER run unbounded `grep -R`**.
- Check `gh api repos/Foundation-0/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` before touching any workflow (`SOP-14`).
- **ZERO internal IDs anywhere in public repos:** NO `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`, `/home/<user>`, vendor/model/CLI names!
- On EACH of the 3 repos: full `lake build` (`RC=0`, `0` warnings) + live `VerifyAxioms` (`literal []`) + `$HOME/.local/bin/leanchecker --fresh RC=0` + `3x -I` Python tests (`0 B` err, `0` bare asserts) + clean `.lake/` & `__pycache__/` + `$HOME/.local/bin/aletheia audit-check` (`PASS`, `ELF=0`, `WEIGHTS=0`, `0` `/home/` leaks).
- Save multi-PR SHA receipt to `$HOME/Projects/expedition/scratch/F0_PURE_MATH_PROMO_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, all 3 PR URLs + tracker comment URLs, total Lean `leanchecker --fresh RC=0` count (`844/844 []`), `3x -I` + `audit-check PASS`, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
