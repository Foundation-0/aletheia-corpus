"""Replay CPU work from the kernels CI workflows, without a Lean build."""
import os
from pathlib import Path
import subprocess
import sys

import yaml

root = Path(sys.argv[1]).resolve()
workflows = root / ".github/workflows"
selected = {
    "ci": None,
    "verify-exact16-freivalds-secded": 2,
    "verify-had16-avx512-rht": 2,
    "verify-holosphere-kernels": 2,
    "verify-monarch2-fwht-head": 1,
    "verify-smem-canary-folded-fwht": 1,
    "verify-sm120-nvfp4-fwht-sass": 2,
}
env = dict(os.environ)
env.update(CUDA_VISIBLE_DEVICES="", WEIGHTS="0", HF_HUB_OFFLINE="1",
           TRANSFORMERS_OFFLINE="1", HF_HOME="/nonexistent", HF_HUB_CACHE="/nonexistent",
           PYTHONDONTWRITEBYTECODE="1")
for name, count in selected.items():
    doc = yaml.load((workflows / f"{name}.yml").read_text(), Loader=yaml.BaseLoader)
    for job in doc["jobs"].values():
        shell_steps = [step for step in job["steps"] if "run" in step][:count]
        for step in shell_steps:
            if any(word in step["run"] for word in ("lake build", "--live-lean", "run-live-gpu")):
                raise RuntimeError(f"Non-CPU step {step['name']}")
            print(f"{name}: {step['name']}", flush=True)
            subprocess.run(["bash", "-e", "-c", step["run"]], cwd=root, env=env | step.get("env", {}), check=True)
for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
    for path, args in (("verify/verify_v720_packet_lut.py", ["--check"]), ("tests/test_v720_packet_lut_r5.py", [])):
        subprocess.run(["python3", *flags, path, *args], cwd=root, env=env, check=True)
print("KERNELS_CPU_CI_CHECKS=PASS")
