"""Fail-closed HF Jobs admission. No retry, no forwarded secrets, metrics only on return."""
import argparse
import base64
import hashlib
import json
import os
import runpy
import subprocess
import zlib
from decimal import Decimal
from pathlib import Path


HERE = Path(__file__).resolve().parent
WORKER = HERE/"hf_stage2_hone_e8_scale3.py"
IMAGE = "pytorch/pytorch@sha256:417bd75df6365104c283ea4c1651fb3530d9eb5a4c2fafa51943cff2a94e6385"


def main():
    p = argparse.ArgumentParser()
    g = p.add_mutually_exclusive_group()
    g.add_argument("--dry-run", action="store_true", help="resolve HF configuration without submitting (default)")
    g.add_argument("--submit", action="store_true", help="on PASS, mount the existing checkpoint read-only and submit one job")
    p.add_argument("--flavor", choices=("rtx-pro-6000", "h200"), default="rtx-pro-6000")
    a = p.parse_args()
    if a.submit:
        result = runpy.run_path(str(HERE/"gates.py"))["evaluate"](HERE)
        if result["verdict"] != "PASS":
            raise SystemExit("NO SUBMISSION: Stage-1 "+result["verdict"])
        verify = json.loads((HERE/"verification.json").read_text())
        if verify.get("status") != "PASS" or verify.get("modes_passed") != 3:
            raise SystemExit("NO SUBMISSION: incomplete verification")
    # Reuse the original public paper's training job; never copy local weights,
    # forward a credential or create a new store. The worker pins both SHA-256s.
    parent, = json.loads(subprocess.check_output(
        ["hf", "jobs", "inspect", "ahrazzle/6b1b8df51d2c2e31c0b4f111", "--format", "json"], timeout=45))
    vol, = [v for v in parent["volumes"] if v["mount_path"] == "/mnt" and v["type"] == "bucket"]
    mount = "hf://buckets/"+vol["source"]+"/hone-scale2/stage"
    files = json.loads(subprocess.check_output(["hf", "buckets", "list", mount, "--format", "json"], timeout=45))
    sizes = {v["path"].split("/")[-1]: v["size"] for v in files}
    if (sizes.get("manifest.json"), sizes.get("hone_scale2_167bpw.hsram")) != (29558, 33639504):
        raise SystemExit("original Scale-2 inputs missing or wrong size")
    prices = json.loads(subprocess.check_output(["hf", "jobs", "hardware", "--format", "json"], timeout=45))
    row, = [r for r in prices if r["name"] == a.flavor]
    hour = Decimal(row["cost/hour"].removeprefix("$"))
    minute = Decimal(row["cost/min"].removeprefix("$"))
    # CLI rounds rates. Add one billing minute and half-last-digit margins.
    ceiling = 46*max((hour+Decimal(".005"))/60, minute+Decimal(".00005"))
    if not (0 < hour and 0 < minute and ceiling < 4):
        raise SystemExit("NO SUBMISSION: rate/timeout exceeds strict USD cap")
    data = WORKER.read_bytes()
    payload = base64.b64encode(zlib.compress(data)).decode("ascii")
    cmd = ("import base64,zlib;exec(compile(zlib.decompress(base64.b64decode("
           +repr(payload)+")),'stage2','exec'))")
    argv = ["hf", "jobs", "run", "--flavor", a.flavor, "--attempts", "1", "--timeout", "45m",
            "--name", "hone-e8-scale3", "--volume", mount+":/input:ro", "--env", "HONE_JOB=REMOTE"]
    if not a.submit:
        argv += ["--dry-run"]
    argv += [IMAGE, "python", "-u", "-c", cmd]
    info = dict(flavor=a.flavor, attempts=1, timeout="45m", nominal_usd=str(hour*Decimal(".75")),
                guarded_usd=str(ceiling), input_mount="CHECKED_READ_ONLY", worker_sha256=hashlib.sha256(data).hexdigest())
    if not a.submit:
        resolve = subprocess.check_output(argv, text=True, timeout=60)
        if not all(s in resolve for s in ("Job not submitted", "45m", a.flavor, IMAGE)):
            raise SystemExit("unverified Jobs dry-run response")
        print(json.dumps(dict(info, hf_dry_run="VERIFIED_NOT_SUBMITTED")))
        return
    # Stream remote logs; the exact JSON line is also recoverable via hf jobs logs.
    print(json.dumps(info), flush=True)
    got = False
    with subprocess.Popen(argv, text=True, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if line.startswith("HONE_STAGE2_METRICS="):
                metrics = json.loads(line.split("=", 1)[1])
                target = HERE/"stage2_metrics.json"
                stage = target.with_suffix(".tmp")
                stage.write_text(json.dumps(dict(metrics, admission=info), indent=2)+"\n")
                os.replace(stage, target)
                got = True
        if proc.wait() or not got:
            raise SystemExit("No complete run; recover any partial metrics from Jobs logs. Do not retry automatically.")


if __name__ == "__main__":
    main()
