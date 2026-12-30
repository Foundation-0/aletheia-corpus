#!/usr/bin/env python3
"""Count forbidden tokens across staged files, PR bodies and comments."""
import re
import sys
from pathlib import Path

TOKENS = [
    "[REDACTED_SECRET:unix_home_path]", "/tmp/", "LPI-", "SOP-", "EXP-Q", "CS-", "AUDIT-",
    "Track S", "KG-", "Opus", "Claude", "Astra", "Codex", "Hermes",
    "Gemini", "hy4", "—", "__pycache__", ".pyc",
]


def main():
    total = 0
    for name in sys.argv[1:]:
        text = Path(name).read_text(encoding="utf-8")
        for tok in TOKENS:
            count = text.count(tok)
            if count:
                total += count
                print(f"HIT {name}: {tok!r} x{count}")
    print(f"SYNC4_FORBIDDEN_TOTAL {total}")
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
