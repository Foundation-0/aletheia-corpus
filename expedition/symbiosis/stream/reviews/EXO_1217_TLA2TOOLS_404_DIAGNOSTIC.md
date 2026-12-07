# Ready-to-Post Technical Diagnostic Comment: `Moissanite-Labs/exo#1217`

- **Visibility Check (Public Hygiene Gate):** `Moissanite-Labs/exo` verified **`isPrivate=False` (`PUBLIC`)** via GitHub API. Comment cites public repository and upstream `tlaplus/tlaplus` release metadata only.
- **Target Issue:** `Moissanite-Labs/exo#1217` (*"Pinned mutable release assets can silently change upstream (tla2tools v1.8.0 re-published in place)"*; also relates to `#1195` and open PR `#1218`).

---

## Ready-to-Post Comment Body

Live check on `main` (`ead184373a1b0e7aaa16a2719042b742b55cd07d`) confirms that `tla2tools.jar` asset **`718777374`** now returns **`HTTP 404`**, breaking `spec-conformance.yml` on any cache miss (most recent run `43717261415` on `2026-11-15` failed).

### Root Cause
Upstream `tlaplus/tlaplus` leaves the `v1.8.0` release mutable (`"immutable": false`) and re-published `v1.8.0` in-place again on **`2026-11-19T18:06:51Z`**, deleting asset `718777374` and replacing it with:
- **Asset ID:** `768714348` (`https://api.github.com/repos/tlaplus/tlaplus/releases/assets/768714348`, returns `HTTP 302`)
- **Tag URL:** `https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar` (returns `HTTP 302`)
- **SHA-256:** `fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713` *(currently identical to `rolling` asset `768736730`)*

### Affected Files on `main @ ead18437`
All three files still pin deleted asset `718777374` and its superseded SHA-256 (`e1f11b75c4b5bc4478ba0ac5cb6ae28e40a01b0016bc33e0aa97da22dfdbcd7f`):
1. `.github/workflows/spec-conformance.yml` (lines `34`, `44`, `45`, `50`)
2. `specs/seat-binding/conformance/replay.py` (lines `23`–`24`)
3. `specs/seat-binding/conformance/CI-INTERFACE.md` (lines `21`, `23`–`24`, `31`–`32`, `43`–`44`) *(note: `specs/seat-binding/README.md:93` references the mutable `v1.8.0` tag URL)*

### Status of Open PR `#1218`
Open PR `#1218` (`655cec72`) does not resolve this: it was opened `2026-11-06` against base `012b1b4b`, is `CONFLICTING` with `main`, fails `seat-binding-conformance`, still uses the pre-asset-ID tag URL with the already-superseded `2026-11-06` digest (`7a0a1e90628ebff2e3e8733375f8b684fa59504d2e02bddc4cb51a7679bb7e04`), and omits `specs/seat-binding/conformance/replay.py`.

### Recommended Fix
- **Durable fix (prevents repeat breakage):** Either pin a stable historical upstream release such as **`v1.7.4`** (`2024-08-05`, asset **`184694200`**, returns `HTTP 302`, after verifying `SeatBinding.tla` / `TraceSeatBinding.tla` replay compatibility under TLC `v1.7.4`; note GitHub also reports `"immutable": false` on `v1.7.4`), or host a hash-pinned mirror asset under an immutable `Moissanite-Labs` release (the only GitHub-enforced guarantee).
- **Immediate unblock on `v1.8.0` (temporary until the next upstream republish):** Repin all three files above to asset **`768714348`** and SHA-256 **`fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713`**, superseding `#1218`.
