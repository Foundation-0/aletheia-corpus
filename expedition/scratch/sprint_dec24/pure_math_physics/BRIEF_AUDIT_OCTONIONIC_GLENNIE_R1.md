# Independent Blinded Mathematical & Verification Audit

You are an independent adversarial referee auditing a self-contained pure-mathematics / mathematical-physics study bundle in your current read-only working directory (9 files: `README.md`, `MANUSCRIPT.md`, `verify_glennie_slot.py`, `independent_oracle.py`, `mutate_glennie_slot.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).

Read ALL 9 files in full and perform a thorough, skeptical, independent mathematical and engineering audit.

## What to Check
1. **Mathematical Soundness (Check Every Derivation by Hand!):**
   - Octonion Fano triple multiplication conventions (`123, 145, 246, 347, 176, 257, 365`), alternativity, Moufang identities, norm multiplicativity, and Albert algebra $J_3(\mathbb{O})$ Hermitian Jordan product $X \circ Y = \frac{1}{2}(XY + YX)$.
   - Exact definition of the Glennie polynomial $G_8$ (and the degree-9 pairing / operational invariant $Q$) on $A = F_{12}(a e_1) + F_{23}(b)$, $B = F_{12}(c e_2) + F_{31}(d)$, $C = F_{23}(H) + F_{31}(e e_2) + F_{12}(f)$ for arbitrary $H \in \mathbb{O}$.
   - Verify by hand (or trace the exact symbolic algebra / monomial expansion carefully) whether $Q = 2 a^2 b c d (d e + c f)(h_4^2 + h_5^2 + h_6^2 + h_7^2)$ holds identically with all signs and factors exact, and whether every quaternionic term ($h_0, h_1, h_2, h_3$) genuinely vanishes identically.
   - Verify by hand every inequality in the double cubic-deficit / SOS sharp bound $|Q| \le 4/27$ on the unit-norm slice $a^2+b^2 = c^2+d^2 = \|H\|^2 + e^2 + f^2 = 1$, AND verify the exact saturation witnesses and complete equality characterization over the transverse 3-sphere.
   - Check prior-art attribution and honesty of scope claims in `README.md` and `MANUSCRIPT.md`.
2. **Independence, Exactness & Mutation Discipline:**
   - Verify `independent_oracle.py` shares ZERO code/imports with `verify_glennie_slot.py` and uses genuinely independent exact algorithms (no floats, no hidden approximate arithmetic, no circular checking).
   - Verify ALL source-logic mutations run in pure-math mode (killed by live mathematics, not certificate comparison or SHA checks) and test genuine mathematical obligations rather than tautological literal checks.
   - Verify certificate-tamper refusals check both engines independently, and verify `crash_as_kill` is genuinely measured dynamically (not hardcoded `0`) across all crash classes including certificate-stage crashes.
   - Audit the AST exactness scanner for bypasses (`eval`, `exec`, `compile`, `getattr`, `setattr`, `__import__`, `importlib`, `builtins`, `vars`, `globals`, `locals`, `__float__`, aliased `math.*`, `json.loads` without `parse_float`/`parse_constant`, true division `/` creating floats, etc.).
   - Audit filesystem & platform guards in ALL 4 entrypoints: `os.lstat` walk on EVERY unresolved path component (root, ancestor, file symlinks), `TMPDIR`/`TEMP`/`TMP` pure path containment without writing inside `--root`, binary CRLF manifest check, read-only `0444/0555` compatibility, 3-mode determinism (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Check prose hygiene: zero host paths, zero internal tracking jargon, zero unexplained acronyms or dangling citations.

## Required Output Format
Start your very first line with EXACTLY:
`VERDICT: PASS | P0:0 | P1:0 | P2:<n>`
or
`VERDICT: PASS_WITH_FIXES | P0:0 | P1:<n> | P2:<n>`
or
`VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`

Then clearly document:
- Method and execution limits (explicitly state what was checked by hand vs not executed due to read-only environment).
- Findings grouped strictly under `### P0` (mathematical errors / false theorems / unsound proofs), `### P1` (substantive verification/soundness/attribution gaps), and `### P2` (minor hardening or polish items), citing exact `file:line` locations and concrete fixes.
- Confirmed strengths (only what you directly verified).
