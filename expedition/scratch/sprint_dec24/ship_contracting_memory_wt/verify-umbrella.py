from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

module = "ContractingMemory"
output = Path(sys.argv[1])
output.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
root = Path(".lake/build/lib/lean").resolve()
search = env["LEAN_PATH"].split(os.pathsep)
if [Path(path).resolve() for path in search].count(root) != 1:
    raise SystemExit("Expected one project directory on the search path")
with tempfile.TemporaryDirectory(dir=output) as temporary:
    exact = Path(temporary).resolve()
    # Copy the umbrella so file enumeration associates it with this directory.
    # Imports still resolve through the symlink to the real submodules.
    # Their real paths are outside the search path used to enumerate targets.
    for obj in root.glob(f"{module}.olean*"):
        if obj.name in {f"{module}.olean", f"{module}.olean.server", f"{module}.olean.private"}:
            shutil.copy2(obj, exact)
    (exact / module).symlink_to(root / module, target_is_directory=True)
    env["LEAN_PATH"] = os.pathsep.join(
        str(exact) if Path(path).resolve() == root else path for path in search
    )
    result = subprocess.run(["leanchecker", "-v", module], env=env, capture_output=True, text=True)
    report = result.stdout + result.stderr
    (output / "ContractingMemory.exact.log").write_text(report)
    if result.returncode != 0 or report.splitlines() != [f"replaying {module}"]:
        raise SystemExit(report)
    print(report, end="")
