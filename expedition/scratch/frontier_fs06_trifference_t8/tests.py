from pathlib import Path
import subprocess
import sys
import time
import resource
script = Path(sys.argv[1])
cert = script.with_name(script.stem.removeprefix("verify_").upper()+"_CERT.json")
if not cert.exists() or not cert.stat().st_size:
    cert.write_bytes(subprocess.check_output([sys.executable, "-I", "-B", str(script), "--emit"]))
for flags in ["-I -B", "-I -O -B", "-I -B -W error"]:
    t=time.monotonic()
    result=subprocess.check_output([sys.executable,*flags.split(),str(script)])
    duration=time.monotonic()-t
    print(flags, "PASS" if result==cert.read_bytes() else "FAIL", round(duration,3), "s", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, "KiB",flush=True)
    if result!=cert.read_bytes() or duration>=20:
        raise SystemExit("verification failure")
