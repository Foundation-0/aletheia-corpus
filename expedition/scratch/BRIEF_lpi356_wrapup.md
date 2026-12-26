# Fast Verification & Receipt Seal for `LPI-356` (`PhiKeystone.lean` + `verify_phi_keystone.py` + `PHI_KEYSTONE_EXPLORATION.md`)

**Context:** Astra Ultra already created and checked:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/PhiKeystone.lean` (18 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/PHI_KEYSTONE_LEAN_AUDIT.txt` (3.6 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/verify_phi_keystone.py` (35 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/test_phi_keystone_faults.py` (2.1 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/PHI_KEYSTONE_CERTIFICATE.json` (34 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/PHI_KEYSTONE_EXPLORATION.md` (47 KB)
Only `LPI356_PHI_RECEIPT.md` is missing! Do NOT rewrite completed files.

**Steps:**
1. Verify `PhiKeystone.lean` has ZERO `sorry`/`admit`/`axiom`/`implemented_by`/`opaque` and verify `PHI_KEYSTONE_LEAN_AUDIT.txt` (or re-run quick check in `/tmp/lpi356_lean_check` with `leanchecker --fresh` if `.olean` is built/fast).
2. Run `verify_phi_keystone.py` and `test_phi_keystone_faults.py` in 3-mode isolated parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) -> confirm exit 0, empty stderr, byte-identical stdout + SHA-256, 0 bare `assert`s, 0 floats.
3. Confirm `PHI_KEYSTONE_EXPLORATION.md` numbers match `PHI_KEYSTONE_CERTIFICATE.json` and `PHI_KEYSTONE_LEAN_AUDIT.txt` (including the 120-quaternion $2I$ minimal 11-design vs 24-quaternion $2T$ 5-design theorem, $\pi \to \varphi$ inversion, 44% width penalty, metallic-mean controls, and all 8 falsifiers `F1–F8`!).
4. Write compact receipt (`<=30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/LPI356_PHI_RECEIPT.md` with exact SHAs, Lean theorem count & axiom audit, 3-mode verifier SHA-256, and top breakthroughs.
