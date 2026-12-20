# RECEIPT — SOP-26 Gate Upgrade + LPI-189 Ledger & Preregistration
timestamp_utc=2026-12-20T04:22:00Z
SPEC_PATH=scratch/lpi189_anti_holosphere/SPEC_lpi189_anti_holosphere.md
SPEC_SHA256=8afae8b0152f4b0fedb9a1d33122d57f3c16bf1a36214c0b440d5967633d55c6
SELF_TEST_3X_R4_SHA256=110378b162a645d86bcea76e33dbf183b51de965acb109f77e709f6fdffd6d51
SELF_TEST_3X_R4_MODES=-I -B; -I -O -B; -I -B -W error (all RC=0, "self_test":"PASS")
SELF_TEST_NEG_CONTROLS=bad_peel FAIL; T1-T4-heading-only fails G7; missing-Q1/Q2/Q3 fails G8; full positive PASS G1..G8
GATE_UPGRADE=G7 per-wall T1..T4 + G8 Gestalt Q1..Q3 + inverse/cancellation self-peel + G4 multi-extension (.lean/.py/.md/.tex/.rs/.c)
LEGACY_LPI188_PEEL_VERDICT=FAIL (RC=1)
LEGACY_GATES_FAILED=G1,G2,G3,G4,G5,G6,G7,G8
LEGACY_GATES_FAILED_EXPECTED_MATCH=G1,G4,G6,G7,G8 all among failed set
OPEN_WIP_COUNT=20/25 (<= 25; no archive needed; 19 open before +1 added)
UPDATED_FILES=tools/sop27_generative_gate.py
UPDATED_FILES+=cartography/PI_INBOX.jsonl (valid JSONL, jq PASS)
UPDATED_FILES+=cartography/PI_IDEAS_LEDGER.md (LPI-189 ALIVE + SOP-26 Oversight Entry)
UPDATED_FILES+=cartography/EXPERIMENTATION_QUEUE.md (EXP-LPI189-ANTI-HOLOSPHERE IN_PROGRESS, 20/25)
UPDATED_FILES+=verification/AUDIT_LOG.md (PREREG-LPI-189-V1)
UPDATED_FILES+=KAIZEN_CHANGELOG.md (SOP-26 systemic fix)
UPDATED_FILES+=scratch/lpi189_anti_holosphere/RECEIPT_SOP26_LEDGER.md
VERDICT=PASS
