# Verification findings

**Verdict: PASS.** Local commit prepared for review.

## Mathematical scope

For $2b$ rows and any width $n\equiv2\pmod4$, `obstruction` gives $E(A)=4b(b-1)+4x$ with $x\ge0$ and $x\bmod4\in\{0,1\}$. For $b\ge2$ and $n=2^{k+1}+2$ with $2b\le2^k$, `realize` attains every such $x$ up to $b^2+4b-4$. The integer energy statement implies fourth Schatten moments $2bn^2+8b(b-1)+8x$ through the trace identity. The guaranteed interval need not be maximal. Literature priority remains unverified.

## Proof checks

- Lean 4.36.0, imports only `Init`, warning-as-error compilation exit 0 and empty diagnostic output.
- `leanchecker -v` and `leanchecker --fresh` both exit 0 with the 4.36.0 library explicitly selected.
- All 14 theorem dependencies audited using `#print axioms`. `cat` uses `propext` alone. `signP`, `size` and `width` use `propext` and `Quot.sound`. The remaining ten use `propext`, `Classical.choice` and `Quot.sound`. No other axioms occur.
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx` or `unsafe` tokens in the proof source.
- A single trailing space was removed for the staged source. Recompilation produced an artefact and axiom report byte-identical to those of the extracted source, so both successful replays apply directly to the staged proof.

## Oracle checks

The Python source was extracted byte-for-byte. Its syntax tree contains zero assertion statements, floating-point or complex literals, floating-point or complex constructors, and true-division operators. Each run checks 2,401 Walsh constructions across 33 parameter pairs, 2,367 interval membership comparisons, all 32,768 normalised $4\times6$ sign matrices, a minimum witness and six excluded excesses.

| Execution | Exit | Output | Standard error |
|---|---:|---|---|
| `python3 -I -B` | 0 | `OK` | empty |
| `python3 -I -O -B` | 0 | `OK` | empty |
| `python3 -I -B -W error` | 0 | `OK` | empty |

All three outputs are byte-identical, including the final line feed.

## Integrity and local commit

- Extracted Lean SHA-256 `3670836836c9546975012692297250461153a3dff94aa09e2ad78ac30f53ae53`.
- Staged Lean SHA-256 `aad265bf979f879ecdba5117238a3719672e88a2a673ea42b26311d2db033838`.
- Oracle SHA-256 `ded6fc805b686364caa6f6cd241e73f083379e158c7a39d0229aef5b314b6b34`.
- Oracle output SHA-256 `a12b7cb43c9d9134b5bb1b35e9096b66775d9e92e7611d1cc92b02edd6782a87`.
- Branch `feat/schatten4-sign-matrix-quadratic-spectrum`, commit `9d4e0524a7ecae4abdfe03372d55e32acf2a1597`, author and committer Ahraz Arifuddin <ahraz.arifuddin@gmail.com>.
- Seven files confined to `studies/schatten4-sign-matrix-quadratic-spectrum/`. SHA-256 manifest, whitespace check and headliner structure pass. Working tree clean, zero `.olean` files, zero internal identifiers, private home paths, model attribution or additional authorship trailers in the added files and review prose.
- The temporary-directory quota required moving the checkout to disk-backed storage. The requested checkout path resolves to it through a symlink. Commit held locally.
