Build, verify, and ship a 100% clean-room Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact Python study in `Foundation-0/aletheia` formalizing **BEP 52 Dyadic Merkle Trees (Zero-Hash Padding & Parametric Uncle-Proof Soundness) and BEP 3 Canonical Bencode (Round-Trip Injectivity & Empty-vs-Scalar Nesting-Depth Separation)**!

STRICT CLEAN-ROOM RULE:
- Derive EVERY definition, proof, and test 100% from first principles and public BitTorrent RFC specifications (BEP 3 Bencode & BEP 52 BitTorrent v2 Merkle trees).
- DO NOT reference, inspect, or copy any third-party AGPL repository.
- ZERO internal IDs, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/vendor/CLI names, ZERO `Co-Authored-By` trailers.

Study path: `studies/bep52-merkle-canonical-bencode`
Target repo: `Foundation-0/aletheia`
Branch name: `feat/bep52-merkle-canonical-bencode-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/aletheia_bep52_bencode`

First inspect an existing `studies/` sibling in `Foundation-0/aletheia` (and `.github/workflows/`) to match the repo's exact Lean `v4.36.0` toolchain, `lakefile.toml`, and layout conventions.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Parametric Dyadic Merkle Tree & Zero-Hash Padding (BEP 52):**
   - Define `nextPow2 : Nat → Nat` and prove general bounds for ALL `n >= 1`: `n ≤ nextPow2 n`, `nextPow2 n < 2 * n`, `IsPow2 (nextPow2 n)`, and `padCount n = nextPow2 n - n < n`.
   - Define height-indexed complete binary trees `MTree α : Nat → Type` (leaf / node), parametric compression `H : α → α → α`, `root H t`, and `zeroHash H z0 h`.
   - Prove the **General Zero-Hash Subtree Collapse Theorem** (for ALL `h : Nat`, ALL `H`, ALL `z0`): any height-`h` tree whose leaves are identically `z0` satisfies `root H t = zeroHash H z0 h`.
   - Prove **Parametric Collision-Free Root Injectivity** (for ALL `h : Nat`, ANY injective binary combiner `H`): `root H t1 = root H t2 → t1 = t2`, and hence `leafAt t1 idx = leafAt t2 idx` for every leaf index `idx < 2^h`.
   - Define `extractProof` and `verifyProof` (uncle hash path of exact length `h`) and prove BOTH:
     - **Uncle-Proof Completeness** (ALL `h`, ALL trees `t`, ALL `idx < 2^h`): `verifyProof H (root H t) idx (leafAt t idx) (extractProof H t idx) = true` (or exact equality `foldProof H idx (leafAt t idx) (extractProof H t idx) = root H t`).
     - **Uncle-Proof Soundness under Injective `H`** (ALL `h`, ALL trees `t`, ALL `idx < 2^h`, ALL `leaf'`): `foldProof H idx leaf' (extractProof H t idx) = root H t → leaf' = leafAt t idx`!
2. **Canonical Bencode Grammar & Exact Nesting-Depth Separation (BEP 3):**
   - Define Pure-`Init` Bencode values `BVal` (`bint Int`, `bbytes (List Nat)`, `blist (List BVal)`, `bdict (List (List Nat × BVal))`), canonicality predicate `IsCanonical` (no `-0`, strictly ascending unique dictionary keys under lexicographic byte order), canonical serializer `encode`, and structural parser `decode`.
   - Prove **Canonical Encoding Determinism & Round-Trip / Prefix-Free Injectivity**: canonical integers (`0`, positive, negative without `-0` or leading zeros) and canonical `BVal` trees round-trip cleanly (`decode (encode v ++ rest) = some (v, rest)` for all canonical `v`!), proving prefix-free unambiguous serialization!
   - Define **Container Depth** `cdepth : BVal → Nat` (0 on scalars, `1 + max child cdepth` on containers — with empty list/dict having `cdepth = 1`) and **Scalar-Guarded Nesting Depth** `sdepth : BVal → Nat` (the depth reached by a parser that checks `depth > D` on container entry vs on every value entry), and prove the **Exact Empty-vs-Scalar Nesting-Depth Separation Theorem**:
     - For ANY `D : Nat`, a pure empty-container tower `emptyTower (D + 1)` (e.g., `[[...[]...]]` of `D + 1` nested empty lists) has `hasScalar = false`, `cdepth = D + 1`, and passes an entry-checked-on-nonempty-child / scalar-only depth bound `D`, whereas ANY scalar-bearing container of `D + 1` enclosing containers reaches scalar depth `D + 1` and is rejected! Instantiate cleanly at the RFC/codec boundary `D = 32` (`33` empty containers vs `32` scalar-bearing containers)!
3. **Standalone Exact Python Verifier (`verify_bep52_canonical_bencode.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `BEP52_CANONICAL_BENCODE_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
   - Verify SHA-256 BEP 52 Merkle roots, zero-hash tower padding across leaf counts `1..65`, uncle-proof completeness + forged-leaf rejection across thousands of adversarial cases, and BEP 3 canonical bencode round-trip + malformed rejection (`-0`, leading zeros, unsorted/duplicate dict keys, trailing garbage, empty-depth `33` vs scalar-depth `32` boundary)!
4. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/bep52-merkle-canonical-bencode` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (`apros`, author **Ahraz Arifuddin**, `git config user.name "Ahraz Arifuddin"`, ZERO internal IDs, ZERO host paths, ZERO AI/vendor names, ZERO `Co-Authored-By`).
   - Commit on branch `feat/bep52-merkle-canonical-bencode-lean`, push (`git push -q -u origin feat/bep52-merkle-canonical-bencode-lean`), open PR on `Foundation-0/aletheia` using `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt (`<=15` lines)** to `$HOME/Projects/expedition/scratch/aletheia_bep52_bencode_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
