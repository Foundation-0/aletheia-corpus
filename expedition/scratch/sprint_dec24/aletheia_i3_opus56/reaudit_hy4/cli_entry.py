#!/usr/bin/env python3
"""Read-only CLI entry shim: runs aletheia.cli from publish without touching it."""
from __future__ import annotations

import sys
from pathlib import Path

PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))
from aletheia.cli import main  # noqa: E402

raise SystemExit(main())
