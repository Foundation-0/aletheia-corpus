from pathlib import Path
import subprocess
import sys
import tempfile

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out) as temporary:
    path = Path(temporary).resolve()
    source = path / "FalseControl.lean"
    obj = source.with_suffix(".olean")
    source.write_text("""import Lean
open Lean Elab Command in
run_cmd do
  liftCoreM <| Lean.addDecl <| .thmDecl {
    name := `falseControl
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }
""")
    direct = subprocess.run(
        ["lean", "-DwarningAsError=true", "-DElab.async=false", "-o", str(obj), source.name],
        cwd=path, capture_output=True, text=True,
    )
    report = direct.stdout + direct.stderr
    (out / "kernel.log").write_text(report)
    if direct.returncode != 1 or "(kernel)" not in report or "falseControl" not in report or obj.exists():
        raise SystemExit(report)
    print(f"Lean kernel rejected falseControl (exit {direct.returncode})")
    unchecked = subprocess.run(
        ["lean", "-DwarningAsError=true", "-DElab.async=false", "-Ddebug.skipKernelTC=true",
         "-o", str(obj), source.name],
        cwd=path, capture_output=True, text=True, check=True,
    )
    (out / "fixture.log").write_text(unchecked.stdout + unchecked.stderr)
    replay = subprocess.run(
        ["leanchecker", "-v", "FalseControl"], cwd=path, capture_output=True, text=True,
        env={**__import__("os").environ, "LEAN_PATH": str(path)},
    )
    report = replay.stdout + replay.stderr
    (out / "leanchecker.log").write_text(report)
    if replay.returncode != 1 or "(kernel)" not in report or "falseControl" not in report:
        raise SystemExit(report)
    print(f"leanchecker rejected falseControl (exit {replay.returncode})")
