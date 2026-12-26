"""Assemble the spherical paired pilot; admission in Wave 2 is dry-run only."""
import argparse
import base64
import hashlib
import json
import runpy
import subprocess
import zlib
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path


HERE = Path(__file__).resolve().parent
S1 = HERE.parent/"track3_hone_e8_scale3"
SOURCE = "72d203533d5538582bef3f44362f2af851e570a4a033fd85d83df33e3c223155"
IMAGE = "pytorch/pytorch@sha256:417bd75df6365104c283ea4c1651fb3530d9eb5a4c2fafa51943cff2a94e6385"


def worker():
    source = (S1/"hf_stage2_hone_e8_scale3.py").read_bytes()
    if hashlib.sha256(source).hexdigest() != SOURCE:
        raise ValueError("wrong Stage 1 worker")
    q = json.loads((HERE/"shaping.json").read_text())
    arm = q["books"]["e8p16"]
    if not (F(q["laws"]["gaussian"]["e8p16"]["ratio_ternary"]) < F(929, 1920)
            and arm["decoder_LUT_bytes"] <= 8192):
        raise ValueError("strict spherical shaping gate failed; no dry run")
    impl = (HERE/"stage2_projection.py").read_text()
    geom = runpy.run_path(str(HERE/"shaping.py"))
    t = geom["table"](16)
    if geom["sha"](geom["shifted_book"](t)) != arm["q4_sha256"]:
        raise ValueError("wrong wire table")
    src = source.decode()
    prologue = ("D2 = "+repr(t.tolist())+"\nBOOK_SHA = "+repr(arm["q4_sha256"])+
                "\nPLAN.update(codec='shifted_e8p16', cpu_q4_sha256=BOOK_SHA)\n")
    src = (src[:src.index("def e8_project(")] + prologue + impl + "\n\n" +
           src[src.index("def add_qat("):src.index("def gpu_codec_check(")] +
           src[src.index("def experiment("):])
    return src.replace('"e8"', '"e8p16"').replace('"e8_minus_ternary_nll"', '"e8p16_minus_ternary_nll"')


def main():
    p = argparse.ArgumentParser()
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--cpu-codec-check", action="store_true")
    g.add_argument("--plan", action="store_true")
    p.add_argument("--flavor", choices=("rtx-pro-6000", "h200"), default="rtx-pro-6000")
    a = p.parse_args()
    src = worker()
    ns = {"__name__": "spherical_worker"}
    exec(compile(src, "<E8P-worker>", "exec"), ns)
    info = dict(worker_sha256=hashlib.sha256(src.encode()).hexdigest(), plan=ns["PLAN"],
                submission_enabled=False)
    if a.cpu_codec_check:
        import torch
        ns["codec_check"](torch, "cpu")
        info["cpu_pytorch_check"] = "65536 round trips, 64 exhaustive nearest probes"
    if a.dry_run:
        def cli(*args):
            return json.loads(subprocess.check_output(["hf", *args, "--format", "json"], timeout=60))
        parent, = cli("jobs", "inspect", "ahrazzle/6b1b8df51d2c2e31c0b4f111")
        vol, = [v for v in parent["volumes"] if v["mount_path"] == "/mnt" and v["type"] == "bucket"]
        mount = "hf://buckets/"+vol["source"]+"/hone-scale2/stage"
        sizes = {r["path"].split("/")[-1]: r["size"] for r in cli("buckets", "list", mount)}
        if (sizes.get("manifest.json"), sizes.get("hone_scale2_167bpw.hsram")) != (29558, 33639504):
            raise ValueError("original mounted inputs missing")
        rate, = [r for r in cli("jobs", "hardware") if r["name"] == a.flavor]
        hour, minute = (Decimal(rate[k].removeprefix("$")) for k in ("cost/hour", "cost/min"))
        ceiling = 46*max((hour+Decimal(".005"))/60, minute+Decimal(".00005"))
        if not (0 < hour and 0 < minute and ceiling < 4):
            raise ValueError("strict <$4 cap")
        payload = base64.b64encode(zlib.compress(src.encode())).decode()
        cmd = "import base64,zlib;exec(compile(zlib.decompress(base64.b64decode("+repr(payload)+")),'stage2','exec'))"
        text = subprocess.check_output(["hf", "jobs", "run", "--dry-run", "--flavor", a.flavor,
            "--attempts", "1", "--timeout", "45m", "--name", "hone-e8p16-w2", "--volume", mount+":/input:ro",
            "--env", "HONE_JOB=REMOTE", IMAGE, "python", "-u", "-c", cmd], text=True, timeout=60)
        if not all(v in text for v in ("Job not submitted", "45m", a.flavor, IMAGE)):
            raise ValueError("unverified HF dry run")
        info.update(status="VERIFIED_NOT_SUBMITTED", attempts=1, timeout="45m", nominal_usd=str(hour*Decimal(".75")),
                    guarded_usd=str(ceiling), flavor=a.flavor, input_mount="CHECKED_READ_ONLY")
    print(json.dumps(info, indent=2))


if __name__ == "__main__":
    main()
