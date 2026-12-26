"""Verify the release entry point with a manifest for a synthetic fixture."""
from hashlib import sha256
from pathlib import Path
from shutil import copy2
from subprocess import run
from tempfile import TemporaryDirectory

evidence = Path(__file__).resolve().parent
repo = evidence.parent / "repo"
with TemporaryDirectory(prefix="marsmv4-release-gate-") as directory:
    root = Path(directory)
    (root / "tools").mkdir()
    (root / "data").mkdir()
    payload = b"synthetic integrity fixture\n"
    fixture = root / "data" / "one.egd4"
    fixture.write_bytes(payload)
    (root / "data" / "SHA256SUMS.txt").write_text(sha256(payload).hexdigest() + "  one.egd4\n")
    copy2(repo / "tools" / "check_clean_release.sh", root / "tools")
    copy2(repo / "Makefile", root)

    def check_clean():
        return run(["make", "check-clean"], cwd=root, capture_output=True, text=True, check=False)

    base = check_clean()
    if base.returncode != 2 or "Permission denied" not in base.stderr:
        raise RuntimeError(f"Unexpected upstream result: {base!r}")
    run(["git", "apply", str(evidence / "patches" / "06-release-check-mode.patch")], cwd=root, check=True)
    fixed = check_clean()
    if fixed.returncode != 0 or "[CHECK-CLEAN PASS]" not in fixed.stdout:
        raise RuntimeError(f"Patched entry point failed: {fixed!r}")
    fixture.write_bytes(b"changed\n")
    invalid = check_clean()
    if invalid.returncode == 0 or "one.egd4: FAILED" not in invalid.stdout:
        raise RuntimeError(f"Mismatch was accepted: {invalid!r}")
    print(f"release script permission: before={base.returncode}; after={fixed.returncode}; changed digest={invalid.returncode}")
