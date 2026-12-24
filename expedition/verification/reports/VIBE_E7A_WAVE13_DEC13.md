# VIBE-E7a Blinded European RO Audit Digest — Wave-13 PRs (2026-12-13)

- **Auditor:** `vibe/mistral-large-4-0` via `ext_worker_run.py --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, 0 bash tools, 0 model/vendor/CLI names in prompt).
- **Run Receipt:** `rc=0`, `107.4s`, `56` `file_system.read_file` calls, `47/47` snapshot files inspected (large files read in slices; 0 files skipped).
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/w13_e7a_audit/` unlocked (`chmod -R u+w`), purged, and removed (`rmdir`).

## Verdicts & Raw Auditor Digest

### 1. `Foundation-0/bayt-al-hikma#33` (`feat/ibn-sahl-anaclastic-optics` @ `2e95f2d5187b`) — **PASS**
- **Coverage:** `16/16` files (`IbnSahlAnaclastic.lean` 1619L in 3 slices).
- **Lean / Oracle / C11:** 153/153 `#print axioms` (`VerifyAxioms.lean:4-154`, 46 domain + 107 arith/reflection) matching `README.md`; 0 `sorry`/`axiom`/`native_decide`/tautologies; exact `Fraction`/`isqrt` oracle + hand-rolled `u128_t` C11 kernel (`double` disclosed in `bench_compare.c:26-30` only); 0 bare `assert`s; RO `check.sh` verifies `SHA256SUMS` before/after.
- **Hygiene:** 0 internal IDs, host paths, AI/vendor names, or secrets; `lean-toolchain` (`v4.36.0`) matches SHA-256-pinned workflow. NOTE: generic lockfile `/tmp/lean_build.lock` (`check.sh:4`; auditor cited `:6`), not project-named.

### 2. `aska-physical/optifab#37` (`feat/athermal-tolerance-stackup` @ `5c74419a1970`) — **PASS**
- **Coverage:** `19/19` files (`IntCore.lean` 629L in 2 slices, `athermal_tolerance_cert.c` 1480L in 3 slices, `verify_athermal_tolerance.py` 881L in 2 slices).
- **Lean / Oracle / C11:** 89/89 `#print axioms` (`AthermalTolerance.lean`, 15+15+10+8+14+13+14) matching `README.md`/`check.sh`; 0 escapes/tautologies; exact `int`/`Fraction` verifier (`float`/`math.ldexp` disclosed at `verify_athermal_tolerance.py:815-831` for IEEE-754 sign-flip study); overflow-checked C11 rejecting JSON floats (`athermal_tolerance_cert.c:317-321`); 0 bare `assert`s; 83 mutants (76 C kills).
- **Hygiene:** 0 internal IDs, host paths, AI/vendor names, or secrets. NOTE: `check.sh:12` (auditor cited `:11`) uses `mktemp -d "${TMPDIR:-/tmp}/athermal_check.XXXXXX"` (cleaned via trap, not a lockfile); NOTE: no `.github/workflows/` file in PR diff.

### 3. `Moissanite-Labs/hone#19` (`feat/tikhonov-whitened-spectral-dmo-certs` @ `274531be1916`) — **PASS**
- **Coverage:** `12/12` files (`TikhonovDmoCert.lean` 2094L in 3 slices, `tikhonov_dmo_cert.c` 1043L in 2 slices).
- **Lean / Oracle / C11:** 45/45 `#print axioms` (`VerifyAxioms.lean:4-48`) matching `README.md`/`check.sh`; 0 escapes/tautologies; pure `int`/`Fraction` Bareiss verifier + exact `int64_t` C11 verify path (`double` in disclosed `--bench` only); 0 bare `assert`s. NOTE: `tikhonov_dmo_cert.c:1030-1032` (auditor cited `:1036-1038`) writes `certificate.json` in cwd on bare 0-arg run (never invoked that way by `check.sh`).
- **Hygiene:** 0 internal IDs, host paths, AI/vendor names, or secrets; Lean `v4.36.0` SHA-256-verified in workflow. NOTE: `tikhonov-whitened-spectral-dmo-certs.yml:24` pins `actions/checkout@v4` by tag (not SHA) with no `timeout-minutes`; generic `/tmp/lean_build.lock` (`check.sh:57`).

| PR | Commit | Files | Verdict | Blockers / Polish / Non-Blocking Notes |
|---|---|---|---|---|
| `Foundation-0/bayt-al-hikma#33` | `2e95f2d5187b` | 16/16 | **PASS** | 0 blockers, 0 polish; NOTE: generic `/tmp/lean_build.lock` (`check.sh:4`) |
| `aska-physical/optifab#37` | `5c74419a1970` | 19/19 | **PASS** | 0 blockers, 0 polish; NOTE: `/tmp/athermal_check.*` trap tempdir (`check.sh:12`), no workflow in diff |
| `Moissanite-Labs/hone#19` | `274531be1916` | 12/12 | **PASS** | 0 blockers, 0 polish; NOTE: 0-arg C default cwd write (`tikhonov_dmo_cert.c:1030-1032`), `checkout@v4` tag (`yml:24`) |
