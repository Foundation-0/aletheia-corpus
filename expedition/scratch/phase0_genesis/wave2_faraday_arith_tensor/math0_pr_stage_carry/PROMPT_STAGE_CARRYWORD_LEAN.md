# Phase-2 Lean 4.37.1 Staging (2027 Trophy PR #7): `CarryWordTransducerHorizon`

Stage a clean, self-contained, pure-`Init` Lean `4.37.1` study for `Foundation-0/math0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/math0_pr_stage_carry` formalizing the cross-family-cleared `N2` Carry-Word Horizon theorem from:
- `../analytic_proof/WAVE2B_ANALYTIC_PROOFS.md` (Anomaly A — 3-state OR-transducer proof of $H(n)$ for ALL $n$)
- `../carbon_guillotine/CARBON_GUILLOTINE_W2B.md` (OBDD exact certification up to $n=131$, $2^{131}-2$ words, $H(131)=135$)
- `../analytic_proof/verify_wave2b_proofs.py`

## Mathematical Content to Formalize in `studies/carry-word-transducer-horizon/CarryWordTransducerHorizon.lean` (`import Init` ONLY, `0` `sorry`/`admit`/`axiom`)
1. Define the $n$-bit carry-word map $F_n(x) = (x + (r_n(x) \oplus C_n(x))) \bmod 2^n$ (exact definition as verified in `../analytic_proof/WAVE2B_ANALYTIC_PROOFS.md` — read it carefully so every bit-indexing convention matches 100% verbatim!).
2. Formalize the exact **3-State OR-Transducer** characterization of the single-step carry propagation and prove:
   - Exact equivalence between the arithmetic map $F_n$ and the 3-state transducer on $n$-bit words;
   - Exact all-$n$ absorption / horizon upper bound $H(n) = \max(2\lfloor n/2 \rfloor, n + \lfloor \log_2(n-3) \rfloor - 3)$ (matching the exact formula and small-$n$ cases in `WAVE2B_ANALYTIC_PROOFS.md`!);
   - Constructive sharpness witnesses attaining $H(n)$ for every $n$ (and explicit verified cases up to large $n$, including the exact threshold transition where $n + \lfloor \log_2(n-3) \rfloor - 3$ overtakes $2\lfloor n/2 \rfloor$!).

## Verification & Public-Hygiene Gates (ALL MANDATORY!)
- **MUST wrap ALL `lean`/`leanchecker` calls with `host_resource_guard.py --pool lean`, NEVER call `leanchecker --help`/`-h`!**
- Compile cleanly:
  `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- lean -DwarningAsError=true -o /tmp/CarryWordTransducerHorizon.olean CarryWordTransducerHorizon.lean`
- Verify standalone `leanchecker --fresh` (`LEAN_PATH=/tmp`) via `host_resource_guard.py --pool lean`, and run `#print axioms` confirming `0` `sorryAx` or custom axioms!
- Write a clean standalone exact Python verifier `studies/carry-word-transducer-horizon/verify_carry_horizon.py` (`0` floats, `0` bare `assert`s) and verify R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, `RC=0`).
- Write `studies/carry-word-transducer-horizon/README.md` and `math0_pr_stage_carry/PR_BODY.md` strictly following `apros`: British English, plain ASCII punctuation ONLY (no Unicode em-dashes, smart quotes, or arrows in prose), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `W2B`, `Anomaly A`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names.
- Include at the top of `PR_BODY.md`:
  `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
- Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `README.md` and `PR_BODY.md` until **`0/0` PASS**!
- Generate `studies/carry-word-transducer-horizon/SHA256SUMS.txt` (`3/3 OK`), run leak scan (`0` hits), and write `STAGE_RECEIPT.md` (`<=40L`) in `math0_pr_stage_carry/`.
