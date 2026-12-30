#!/usr/bin/env python3
"""Sealed Door 16 stage 1. CPU smoke and full CUDA have separate atomic receipts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback

ROOT = Path(__file__).resolve().parent
VERIFIER = "verify_door16_fano_toric_exact.py"
PREREG = "PREREG_SHA256SUMS"
SEALED = {VERIFIER, "fano_toric_layer.py", "door16_tasks.py", "door16_protocol.py",
          "door16_engine.py", "run_door16_gpu_bench.py", "test_door16.py",
          "PREREG_DOOR16_STAGE1.md", "r4-default.json", "r4-optimized.json", "r4-warnings.json"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(name,required,strict):
    body = (ROOT/name).read_bytes()
    seen = set()
    for line in body.decode().splitlines():
        expected,filename = line.split("  ",1)
        if filename in seen or filename != Path(filename).name or filename in (".",".."):
            raise RuntimeError("invalid manifest entry")
        seen.add(filename)
        if sha((ROOT/filename).read_bytes()) != expected:
            raise RuntimeError("seal mismatch "+filename)
    if not required <= seen or (strict and required != seen):
        raise RuntimeError("incomplete seal")
    return sha(body)


def verify_r4():
    data = []
    for flags,ref in (([], "r4-default.json"), (["-O"],"r4-optimized.json"),
                      (["-W","error"],"r4-warnings.json")):
        result = subprocess.run([sys.executable,"-I","-B",*flags,str(ROOT/VERIFIER)],
                                check=True,capture_output=True,timeout=120)
        if result.stderr or result.stdout != (ROOT/ref).read_bytes():
            raise RuntimeError("R4 mismatch "+ref)
        data.append(result.stdout)
    if len(set(data)) != 1 or json.loads(data[0])["status"] != "PASS":
        raise RuntimeError("R4 rejected")
    return [sha(buf) for buf in data]


def write_receipt(target,body):
    data = json.dumps(body,sort_keys=True,indent=2,allow_nan=False)+"\n"
    temp = target.with_suffix(".json.tmp")
    with temp.open("w",encoding="utf-8") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    temp.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device",choices=("cpu","cuda"),required=True)
    parser.add_argument("--smoke",action="store_true")
    args = parser.parse_args()
    cpu = args.device == "cpu"
    if cpu:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
    os.environ["PYTORCH_ALLOC_CONF"] = "expandable_segments:True"
    os.environ.pop("PYTORCH_CUDA_ALLOC_CONF",None)
    os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
    os.environ["HF_HUB_OFFLINE"] = "1"
    destination = ROOT if cpu else ROOT/"gpu"
    destination.mkdir(exist_ok=True)
    path = destination/"STAGE1_VERDICT.json"
    record = dict(device=args.device,stage1_pass=False,verdict="INCOMPLETE",
                  gates={f"KG-{k}":"UNVERIFIED" for k in range(1,6)})
    write_receipt(path,record)
    try:
        if cpu != args.smoke:
            raise ValueError("use --device cpu --smoke or --device cuda")
        if not sys.flags.isolated or not sys.dont_write_bytecode:
            raise RuntimeError("use python3 -I -B")
        if not cpu:
            record["prep_sha256"] = manifest("SHA256SUMS",SEALED | {PREREG,"STAGE1_VERDICT.json",
                        "DOOR16_FANO_TORIC_PREP_AND_CPU_SMOKE_REPORT.md"},False)
        seal = manifest(PREREG,SEALED,True)
        record["prereg_sha256"] = seal
        record["r4_sha256"] = verify_r4()
        sys.path.insert(0,str(ROOT))
        from door16_engine import execute
        execute(cpu,record)
        if manifest(PREREG,SEALED,True) != seal:
            raise RuntimeError("preregistration changed during execution")
        write_receipt(path,record)
    except BaseException as exc:
        error = {"failure":f"{type(exc).__name__} {exc}","verdict":"ERROR","stage1_pass":False,
                 "device":args.device,"gates":{f"KG-{k}":"UNVERIFIED" for k in range(1,6)}}
        for key in ("telemetry","r4_sha256","prereg_sha256","prep_sha256","replay_sha256"):
            if key in record:
                error[key] = record[key]
        write_receipt(path,error)
        traceback.print_exc()
        return 1
    print(json.dumps({k:record[k] for k in ("device","verdict","stage1_pass","gates","r4_sha256",
                                           "prereg_sha256","replay_sha256")},sort_keys=True))
    return 0 if cpu or record["stage1_pass"] else 2


if __name__ == "__main__":
    sys.exit(main())
