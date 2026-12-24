#!/usr/bin/env python3
"""Bounded status + tail check for the Muse Glimmer 1.5 H200 HF Job."""
import json
import subprocess
import sys

JOB_ID = sys.argv[1] if len(sys.argv) > 1 else "ahrazzle/6b281d19b24e6835cb5c750c"


def main() -> None:
    ins = subprocess.run(
        ["hf", "jobs", "inspect", JOB_ID],
        capture_output=True,
        text=True,
        check=False,
    )
    if ins.returncode != 0:
        print(f"inspect_rc={ins.returncode} err={ins.stderr.strip()[:200]}")
        sys.exit(ins.returncode)
    try:
        data = json.loads(ins.stdout)
        if isinstance(data, list) and data:
            data = data[0]
        status = data.get("status", {})
        print(
            json.dumps(
                {
                    "id": data.get("id"),
                    "stage": status.get("stage"),
                    "message": status.get("message"),
                    "createdAt": data.get("createdAt"),
                    "flavor": data.get("flavor"),
                }
            )
        )
    except Exception:
        print(ins.stdout[:400])

    logs = subprocess.run(
        ["hf", "jobs", "logs", JOB_ID],
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    lines = [ln.rstrip() for ln in logs.stdout.splitlines() if ln.strip()]
    print(f"log_lines={len(lines)}")
    for ln in lines[-20:]:
        print(ln[:160])


if __name__ == "__main__":
    main()
