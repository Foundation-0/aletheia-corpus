# Independent Blinded Audit — Direct G1 Tensor-Compression & Qutrit Relaxation Bundle

You are an independent adversarial referee auditing the self-contained mathematical and verification bundle in the current working directory. You are running in read-only mode (no file writes, no shell execution if disabled). Inspect EVERY file in the bundle thoroughly.

## Audit Scope
1. **Mathematical rigor & completeness (`MANUSCRIPT.md` + `README.md`):**
   - Independently re-derive the tensor-compression necessity proof, the G1 relaxation constraints, the qutrit specialization / exact dual bounds, and every finite algebraic/matrix identity claimed in the manuscript.
   - Check whether all hypotheses are stated explicitly, whether any claimed uniqueness/sharpness/impossibility or relaxation equality actually follows without hidden assumptions, and whether scope limits or open gaps are disclosed honestly.
   - Check for symbol clashes, unquoted prior claims, or imprecise attributions.
2. **Verification & oracle independence (all `.py` files + `.json` certificates/receipts):**
   - Verify whether the primary verifier and independent oracle derive the claimed checks from first principles using genuinely independent algorithms (zero self-comparisons of typed expressions, zero shared helper imports, zero hardcoded passes, zero floating-point shortcuts or hidden float casts like `int ** negative`).
   - Verify whether the mutation suite separates source-logic semantic mutants cleanly from certificate-tamper refusals, whether every semantic mutant meaningfully perturbs a real mathematical/algorithmic step and is killed by BOTH primary and independent oracle, and whether crash controls (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError`, etc.) enforce `crash_as_kill == 0`.
   - Verify read-only & manifest integrity hygiene: binary manifest reading (rejecting CRLF tampering), symlinked `--root` rejection BEFORE `.resolve()`, `TMPDIR`-inside-root guard, unlisted file/dir/dangling-symlink rejection, Python version/platform requirements, and zero internal tracking-prefix lists or stray tracking tokens in public code or prose.
3. **Honest execution reporting:**
   - Clearly state which files you read, which steps you re-derived analytically vs inspected statically, and what you could not execute without shell access.

## Required Output Format
Start your final response with this exact single header line:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`
Followed by concise sections:
- `## Method and execution limits`
- `## P0` (mathematical errors, false theorems, vacuous/tautological verification, or broken guarantees; write `None.` if 0)
- `## P1` (material mathematical presentation/scope gaps, weak mutants, self-comparisons, or verifier/oracle defects)
- `## P2` (minor hygiene, portability, edge-case hardening, or notation polish)
