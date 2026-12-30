#!/usr/bin/env python3
"""Round-3 independent driver: run aletheia CLI with every internal
lake/lean/leanchecker invocation wrapped in host_resource_guard.py."""
import subprocess
import sys
from pathlib import Path

PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
sys.path.insert(0, str(PUBLISH))

from aletheia import claims_lock as cl  # noqa: E402

GUARD = [
    sys.executable, "-I", "-B",
    str(Path.home() / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"),
    "--exec", "--pool", "lean", "--min-mem-gib", "8", "--timeout-seconds", "300", "--",
]

_orig_run = cl._run


def _guarded_run(command, cwd, timeout, stdout=subprocess.PIPE):
    cmd = list(command)
    if cmd and cmd[0] in ("lake", "lean", "leanchecker"):
        cmd = GUARD + cmd
    return _orig_run(cmd, cwd, timeout, stdout)


cl._run = _guarded_run

from aletheia.cli import main  # noqa: E402

sys.exit(main(sys.argv[1:]))
