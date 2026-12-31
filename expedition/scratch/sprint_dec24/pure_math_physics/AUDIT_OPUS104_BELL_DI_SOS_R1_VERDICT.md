VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:4

The mathematics is correct: I found no error in the identity, the bound, the equality family, the witness table or the Hardy section. The one P1 is the exactness scanner, which has real bypasses, although the shipped code uses none of them.

## Method and execution limits

**Nothing was executed.** This session had only file-read and search tools, with no shell or Python. All results below come from hand derivation and source tracing. I did not:
- run the verifiers, the mutation suite, or the `-O` replays
- recompute the SHA-256 digests
- inspect the 0444/0555 mode bits
- look up the citations online; I checked them from memory

**Files read in full (all 9):** `MANUSCRIPT.md`, `README.md`, `verify_bell_sos.py`, `independent_oracle.py`, `mutate_bell_sos.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

**Checked by hand:**
- the operator identity and every step of the bound
- the dilation, the two-qubit family and its eigenvector relation
- the rational parametrisation and all 9 table rows
- the Hardy example and the Laurent faithfulness argument
- the coefficients in all seven certificate operator blocks
- all 34 mutants, 14 certificate edits and 12 crash injections, traced to their first failing check

**Searches:** there are no carriage returns in any file, and no host paths or internal tags.

## Findings

### P0
None.

### P1

**P1-1. The AST exactness scanner is an incomplete blocklist, so inexact arithmetic and dynamic evaluation can pass it** (`mutate_bell_sos.py:92-124`; controls at `:127-146`).

The audit scope requires it to catch inexact arithmetic, aliased `math.*` and dynamic-eval bypasses. By reading `scan`, each of these returns no violations:

| Bypass | Why it passes |
|---|---|
| `n = 2; n **= -1` gives `0.5`; `x **= Q(1, 2)` gives a float | Line 106 checks `Pow` only inside `ast.BinOp`. Augmented assignment is an `ast.AugAssign`, so its exponent is never checked. |
| `from math import hypot as f`, `import math as m; m.tan(1)`, `math.pi`, `math.log2`, `math.cbrt` | Only `sqrt`, `cos`, `sin`, `exp`, `log` and `pow` are blocked, while the whole `math` module is allowed. |
| `from math import *` followed by `tan(1)` | The alias `*` is not rejected. |
| `complex(1)`, `json.loads("0.5")` | Neither name is blocked. |
| `vars(__builtins__)["ev" + "al"]("...")`, `math.__dict__["sq" + "rt"](2)` | `vars`, `__builtins__`, `__dict__` and `globals` are not blocked. |

- **Impact:** the shipped results are not affected. The only `math` import in the bundle is `isqrt`, the only power is `(1+t2)**2`, and there are no `/` operators or float literals. The gap is in regression protection: "PASS 27 exactness controls" shows only that the listed samples behave.
- **Fix:**
  - Allow only `from math import isqrt`, and reject `import math` and star imports.
  - Apply the exponent rule to `ast.AugAssign`.
  - Block `complex`, `vars`, `globals`, `locals`, `__builtins__`, `__dict__`, `setattr` and `from_float`.
  - Add each row of the table as a negative control.

### P2

**P2-1. `crash_as_kill` is a constant, not a measurement** (`mutate_bell_sos.py:260-261`; `verify_bundle.py:86-88`).
- The value is the literal `0`, so the check `trials["crash_as_kill"] == 0` can never fail. Likewise, `certificate_rejections` is computed as `2*certificate_count` and then checked against twice that count.
- The property itself does hold. Line 232 requires the exact result `("math", label)`, so a crash aborts the suite.
- **Fix:** count both from the classified outcomes, or describe them as structural guarantees.

**P2-2. The temporary-directory guard can briefly write inside the root** (`mutate_bell_sos.py:83-89`; `verify_bundle.py:41-46`).
- Only `TMPDIR` is checked in advance. If it is unset and `TEMP` or `TMP` points inside a writable root, `tempfile.gettempdir()` creates and deletes a probe file there before the guard rejects the location.
- A read-only root is not affected.
- **Fix:** check all three variables before calling `gettempdir()`.

**P2-3. Several live checks and all filesystem guards have no negative control.**
- No mutant targets these mathematical checks: cross-party commutation, Eve commutation, factor commutation, matrix commutation, field parameters, Pythagorean relations, state norm, correlations, tilted value, Hardy projectors and Hardy success. Deleting one would go unnoticed.
- The suite also never tests symlinked roots, a CRLF manifest, or `TMPDIR` inside the root. Those guards are correct on reading, but nothing protects them from regression.
- "Hardy cross terms" (`verify_bell_sos.py:280-283`, `independent_oracle.py:254-256`) follows automatically from the annihilation check just before it, so it is not independent evidence.

**P2-4. The body text does not attribute known constructions** (`MANUSCRIPT.md:78-151`, `:211-221`).
- Line 211 honestly calls the curve "established", and the reference list is relevant. However, no reference is cited where it is used.
- The state and measurement family in Section 4 is the standard optimal strategy for tilted CHSH, associated with Acín–Massar–Pironio and Bamps–Pironio. Section 4 does not say so.
- The text also does not say how this sum of squares relates to the Bamps–Pironio decompositions.
- **Fix:** add inline citations and one sentence stating what is new and what is known.

## Confirmed strengths

### Operator identity
- $S^2 = 4I - 4ZW$ and $S(ag)+(ag)S = 2g[(c+d)+X(c-d)]$ both hold, so $R = -ZW + (\tau/2)\,gH$ with $H=(1+X)c+(1-X)d$.
- $Z$ commutes with $X$ and $W$ anticommutes with $c,d$, so the cross term in $R^2$ cancels.
- $R^2 = (1-X^2)(1-Y^2) + 2u[1+X^2+(1-X^2)Y]$. The claimed identity then matches in degrees 0, 1 and 2 of $u$.
- $I-X^2 = Z^\dagger Z$ because $X^2-Z^2=I$ and $Z^\dagger=-Z$.

### Positivity and the full bound
- The right side equals $L^\dagger L + M^\dagger M$ with $L=(1-u)X$ and $M=Z(Y-u)$. This is genuinely positive because $[Z,Y]=0$ and $X,Y,u$ are self-adjoint.
- It follows that $-(1+u)\le R\le 1+u$, and so $T^2\le 8+2\tau^2$.
- Cauchy–Schwarz ($\langle T\rangle^2\le\langle T^2\rangle$) gives $s+\tau\langle ag\rangle\le\sqrt{8+2\tau^2}$. The manuscript uses this step without naming it.
- With $\tau=2x/h$, both $s+\tau x$ and $\sqrt{8+2\tau^2}$ equal $4/h$, so $\langle ag\rangle\le x$ and $G(s)\le\tfrac12\big(1+\sqrt{2-s^2/4}\big)$.
- The endpoint $s=2\sqrt2$, where $\tau=0$ would divide by zero, is handled correctly by a limit. No Jensen or convexity step is needed.
- The projective dilation for general binary effects is valid.

### Equality family and Hardy example
- $\langle S\rangle=2h$, $\langle ag\rangle=x$ and $T|\psi_\theta\rangle=(4/h)|\psi_\theta\rangle$ hold for all $0\le t\le1$, including both endpoints.
- The rational parametrisation, its range $\sqrt2-1<k\le1$, and all nine table rows are correct. For example, $t^2=14/15$ gives $x=1/29$, $h=41/29$ and $G=15/29$.
- All three forbidden projectors annihilate $\phi$, and $\langle P\rangle=1/12$. The projector requirement and its counterexample are correct.

### Independence and exactness
- The two verifiers import only the standard library and share no code.
- One reduces words and uses $\mathbb{Q}(\sqrt D)$ matrices. The other uses Laurent matrices at $g=\pm1$ and a rescaled rational metric. The faithfulness argument is sound.
- They do share the same definitions and proof outline, so they are independent implementations rather than independent proofs.
- Neither engine uses floats, approximations or `assert`. The stored operator coefficients match my expansion.

### Mutants, certificate edits and crash controls
- All 34 mutants (17 pairs) have a unique source anchor. By trace, each reaches its expected `MATH REJECT` label in `--pure-math` mode, where the certificate is never read.
- One subtle case is the "curve expectations" pair. It passes the first witness, where $z=0$, and dies at the second.
- Several mutants flip the check itself rather than the mathematics, such as the commutator sign. These show that the check is active.
- All 14 certificate edits are rejected separately as `CERTIFICATE REJECT` in both engines. The first engine does this by exact byte comparison with a regenerated certificate; the second parses and re-evaluates it.
- All 12 crash controls (6 exception classes in 2 engines) inject into executed, guarded code and return `CRASH`, status 3.
- The receipt counts (17, 34, 14, 28, 12, 27) match the source tables.

### Filesystem and platform handling
- All four entry points call `os.lstat` on every path component before `.resolve()`, including parents and `..`, so symlinked roots are rejected.
- The manifest is compared byte for byte, and carriage returns are rejected in every bundle file.
- `--check` contains no write to the root, apart from the probe case in P2-2, so it should work on a read-only bundle.
- All four entry points check for POSIX and Python 3.10 or later.
