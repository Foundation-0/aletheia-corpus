"""Apply the local vector sets to a fixed-bytes comparison via an explicit path adapter."""
import json
from pathlib import Path
import runpy
import tempfile

here=Path(__file__).resolve().parent
fuzz=runpy.run_path(str(here.parent.parent/'publish'/'aletheia-s168-velocity-engine'/'aletheia'/'zone_b_fuzzer.py'))
v=runpy.run_path(str(here/'study'/'verify_radix.py'))
expected=v['render']()
def compare(raw):
    v['verify'](expected,raw)
def path_check(path):
    # The study has no user-provided path. The adapter protects this extra boundary.
    fuzz['require_no_symlink_path'](path)
    compare(v['read_certificate'](path,len(expected)))

compare(expected)
path_check(here/'study'/'certificate.json')
results=[]
with tempfile.TemporaryDirectory(dir=here) as d:
    for run,cases in [(path_check,fuzz['build_cli_attack_cases'](expected,Path(d))),
                      (compare,fuzz['build_memory_attack_cases'](json.loads(expected)))]:
        for key,name,item in cases:
            try:
                run(item)
            except (OSError, ValueError, TypeError) as e:
                results.append([key,name,type(e).__name__])
            else:
                raise RuntimeError((key,name))
print(json.dumps({'rejected':len(results),'cases':results},sort_keys=True))
