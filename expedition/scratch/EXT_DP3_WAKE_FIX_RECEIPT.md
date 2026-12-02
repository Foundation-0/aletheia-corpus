# EXT DP-3 Wake-on-Resume Fix — Receipt (2026-12-01)
- Scope: `publish/aletheia-shell-s52-display-guard/` — bin/aletheion_therm_display_guard.py (Dp3WakeReconciler, DPMS poll 0.2s asleep/1s awake + socket2 listener w/ reconnect), bin/aletheion_display.py (25..255 restore clamp), BarWidget.qml, i18n/en.json, tests (r5 tweak + new test_dp3_wake_resume.py, 21 tests).
- Tests: 31/31 OK (6 shell_r5 + 4 thermal_r5 + 21 dp3_wake) in each mode: `-I -B`, `-I -O -B`, `-I -B -W error`. Self-tests `all_passed: true` (installed copies too).
- Install: ~/.local/bin/aletheion-display, ~/.local/bin/aletheion-therm-display-guard (byte-identical to bin/). Pre-change backups: ~/.local/state/aletheion/backup-dp3wake/ (verified = old installed).
- Service: `aletheion-therm-display-guard.service` restarted 08:54:44Z, `is-active` = active, journal shows `dp3_wake_watch_started`, no warnings.
- DP-3 live: enabled, DPMS on, asus_screenpad actual_brightness 115/255 (45% ≥ 40%), stable over ~45s; saved_screenpad_brightness learned = 115.
- Note: daemon steady-state CPU ≈2% of one core (was ≈0.6%) due to fast DPMS polling; Nice=15.
- Not yet verified: a real suspend/resume or DPMS-off→on cycle on hardware (covered only by unit tests with fake I/O + fake UNIX sockets).
- Rollback: `install -m755 ~/.local/state/aletheion/backup-dp3wake/aletheion-* ~/.local/bin/ && systemctl --user restart aletheion-therm-display-guard.service`.
- Changes uncommitted in the publish repo.
