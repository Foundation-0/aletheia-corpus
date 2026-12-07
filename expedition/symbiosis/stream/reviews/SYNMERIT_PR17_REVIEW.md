# Review Draft — `Moissanite-Labs/synmerit#17`

- **PR:** `Moissanite-Labs/synmerit#17` — *Publish portable signed interoperability vectors*
- **Author:** `@ahrazzle`
- **State:** Open (non-draft), `MERGEABLE` / `BLOCKED` (awaiting approving review), `0` prior reviews
- **Head SHA:** `f641327b271a` (`42` files, `+6,670/-0`; `0` `.github/workflows/` changes)
- **CI:** `6/6` green (`Node 22` & `Node 24` across Ubuntu / macOS / Windows)
- **Recommended GitHub Action:** **`APPROVE`**

---

## Independent Clean-Room Verification Summary

1. **Test suite & vector runner (Node v26.13.1):**
   - `node --test`: **`34/34` pass, `0` fail** (`13.94s`), including all `test/vectors.test.mjs` assertions (manifest completeness, independent Ed25519 + SHA-256 signature verification across all `31` non-structural cases, exact semantic rejection diagnostics, coverage of all `10` event kinds).
   - `node scripts/verify-vectors.mjs`: **`Portable vectors: 14 accepted with exact state; 22 rejected.`**
2. **Independent WebCrypto cross-check (`web/verify.mjs` `verifyCryptography`):**
   - Executed `verifyCryptography(c.bundle)` across all `36` JSON vectors:
     - **`14/14`** `accept` cases pass WebCrypto SHA-256 + Ed25519 + chain/timestamp verification.
     - **`7/7`** structural/envelope/time `reject` cases (`noncanonical-time`, `backward-time`, `tampered-body`, `bad-signature`, `reordered-history`, `unknown-field`, `unsupported-format`) fail as expected.
     - **`15/15`** policy/pin `reject` cases pass WebCrypto envelope/signature verification, independently confirming every semantic negative vector reaches its targeted policy rule rather than failing early on bad crypto or broken hashes.
3. **Ed25519 small-order key & canonical encoding audit (relation to `#9` / `#10`):**
   - Independently inspected every actor key across all `36` vectors in Python against exact Ed25519 curve arithmetic ($p = 2^{255}-19$, checking torsion points $y \bmod p \in \{0, 1, p-1\}$ and $d y^4 + 2 y^2 - 1 \equiv 0 \pmod p$ plus canonical $y < p$):
     - `unique_actors = 3`, **`small_order_hits = 0`**, **`non_canonical_y = 0`**.
   - `conformance/README.md:50` accurately scopes this against open issue `#9` / PR `#10` (*Reject small-order Ed25519 actor keys*): *"Still missing: ... the small-order-key suite dependent on #9/#10. No accepted vector uses a small-order key, and the corpus must not imply that the main-branch verifier fixes that open issue."*
4. **Hygiene & safety scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):**
   - **`PASS`** across `conformance/` (`38` files, `37` JSON), `scripts/` (`4` files), `test/vectors.test.mjs`, and `CONTRIBUTING.md`: `0` leaks, `0` safety findings, `0` CRLF, `0` JSON errors.
   - `scripts/verify-vectors.mjs` enforces strict fixture path regex (`/^cases\/[a-z0-9-]+\.json$/`), manifest-to-directory bijection, no duplicate entries, and no implicit adapter discovery or network fetches.
   - `scripts/generate-vectors.mjs` keeps synthetic private keys strictly in memory (never written to disk).

---

## Copy-Paste GitHub Review Body (`APPROVE`)

Clean, well-scoped interoperability corpus. Verified locally against `f641327b271a`:

- `node --test`: **34/34 passing**, including independent Ed25519/SHA-256 envelope checks and semantic-diagnostic checks in `test/vectors.test.mjs`.
- `node scripts/verify-vectors.mjs`: **14 accepted with exact state; 22 rejected** across all 36 cases (covering all 10 event kinds).
- Independent check against `web/verify.mjs` (`verifyCryptography`): all **14/14** positive cases pass WebCrypto verification, all **7/7** envelope/crypto/time negative cases fail, and all **15/15** policy/pin negative cases carry valid SHA-256 digests and Ed25519 signatures so they genuinely reach their target policy rules.
- Checked all actor public keys across the 36 vectors directly against Ed25519 curve/torsion criteria: `0` small-order keys and `0` non-canonical `y` coordinates. Appreciate the explicit scoping in `conformance/README.md` noting that the small-order-key suite stays gated on `#9`/`#10`.
- `scripts/verify-vectors.mjs` path validation (`/^cases\/[a-z0-9-]+\.json$/`), manifest bijection, and no-auto-discovery adapter boundary are solid, and synthetic keys in `scripts/generate-vectors.mjs` stay in memory.

Two tiny non-blocking follow-up notes (no changes needed to merge):
1. In `scripts/verify-vectors.mjs`, asserting `c.options` is a plain object (rather than allowing `undefined`/non-object if a third-party case is ever edited) would tighten the schema check slightly.
2. Once `#10` lands on `main`, adding the planned small-order-key reject vector(s) into `conformance/cases/` will close that remaining item cleanly.

Approving!
