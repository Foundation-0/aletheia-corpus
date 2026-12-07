# Update Comment Note for `Moissanite-Labs/synmerit#10`

Fast-forward follow-up commit `c33128c92fbac9373e46740f00ded976794c9d03` on branch `ccr-c1f1d879-tihnwl` (parent `317684ccde3d23edac388918a331497e3416395d`, `3 files changed, +100/-8`, `0` workflow changes) closes the non-canonical `y >= p` catch from `#issuecomment-7083493188`:

- **`src/protocol.mjs`:** Decodes `y` (sign bit cleared) once in `decodeY(raw)` and enforces both `SMALL_ORDER_Y.has(y % FIELD)` (`"Small-order actor key"`) and `y >= FIELD` (`"Noncanonical actor key"`) before `createPublicKey(...)`, blocking all `19` non-canonical `y` values (`p..p+18 = 2^255 - 1`, both sign bits) in `verifyBundle()`, `createBundle()`, and `createRecord()`.
- **`web/verify.mjs`:** Independently decodes `y` in `decodeY(raw)` and enforces both `weakY.includes(y % p)` (`"Small-order public key"`) and `y >= p` (`"Noncanonical public key"`) before `crypto.subtle.importKey(...)`, preserving zero imports from `src/protocol.mjs`.
- **`test/protocol.test.mjs`:** Added exhaustive regression test covering all `19` non-canonical `y = p..2^255 - 1` values across both sign bits (`38` encodings, including `y = p + 3`, `y = p + 2`, and `y = 2^255 - 1`) for `verifyBundle()`, `verifyCryptography()`, and `createRecord()` participant registration, plus a canonical positive control.

### Verification (Node `v26.13.1`)
- `npm run check`: `Syntax checked 13 JavaScript files.`
- `node --test`: `31/31` passed (`0` failures).
- `npm run conformance`: `8` independent hash/signature checks, `2` supplied evidence digests, `6` rejection checks passed.
- `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: `PASS` on `src/protocol.mjs`, `web/verify.mjs`, `test/protocol.test.mjs`, and `docs/protocol.md` (`0` leaks, `0` CRLF, `0` safety findings).
