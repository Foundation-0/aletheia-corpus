"""Exercise original and hardened certificate policies on equivalent encodings."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
snapshot = Path("[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1")
original = json.loads(snapshot.joinpath("cert/hagihara_certificate.json").read_bytes())
rows = []
with TemporaryDirectory(dir=base) as scratch:
    for name, accept in (("unsorted", [1, 0]), ("duplicate", [1, 0]),
                         ("trailing_zero_Q", [1, 0]), ("cutoff_12", [0, 1])):
        obj = json.loads(json.dumps(original))
        if name == "unsorted":
            obj["g"]["terms"].reverse()
        if name == "duplicate":
            obj["witnesses"].append(obj["witnesses"][0])
        if name == "trailing_zero_Q":
            obj["telescoper_Q"].append({"vars": ["n", "t"], "terms": []})
        if name == "cutoff_12":
            obj["sanity_N"] = 12
        path = Path(scratch).joinpath("policy.json")
        path.write_text(json.dumps(obj, separators=(",", ":"), sort_keys=True)+"\n", encoding="ascii")
        for version, root in (("original", snapshot), ("patched", base.joinpath("patched"))):
            for i, script in enumerate(("verify_conjectures_exact.py", "independent_recheck.py")):
                flags = ["-I", "-B", "-W", "error"]
                if sys.flags.optimize:
                    flags.append("-O")
                result = subprocess.run([sys.executable, *flags, root.joinpath(script), path],
                                        capture_output=True, check=False)
                last = result.stdout.decode("ascii").splitlines()[-1]
                rc = accept[i] if version == "original" else 1
                if result.returncode != rc or result.stderr or not last.startswith(("ACCEPT", "REJECT")[rc]):
                    raise RuntimeError((script, version, name))
                rows.append([name, version, script, rc, last])
print(json.dumps(rows, indent=2))
