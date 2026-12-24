#!/usr/bin/env python3
"""Background freezer: parallel reflink copies for old-vs-new compiler A/B testing."""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

FB = "[REDACTED_SECRET:unix_home_path]/.frozen_ab"
SRC = "[REDACTED_SECRET:unix_home_path]/Projects/expedition"
DST = FB + "/proj/expedition"
BRAIN = "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain"

CIDS = [
    "e0430754-5639-4194-91e2-3172eb96863c", "2f5a253c-10e0-40dd-a9ee-adff3b44243f",
    "40fe71e1-1798-440a-8a0b-516260cb4c44", "8aea70a1-a3f0-43ad-86a9-47b5406603c7",
    "b4a245c3-29f4-4317-ae00-76c1bcc091eb", "e6aa0023-deed-4ba9-ae59-fcac91b8c2c6",
    "edae1a3c-80f1-48fb-8b5e-5e075f974d6c", "ea081131-074a-4546-9efd-5e9f98aae631",
    "8e8e6de6-96bd-4023-a883-9c8990f33994", "f9f34ce2-f417-4baf-96d5-8e35c43eda5e",
    "0a8480ed-76f6-43b4-9a8f-7bc2a2f7417f", "5e6258a0-1a0a-4f38-a720-b6855d3882d2",
    "b720d372-9405-4717-8141-53b8fc8e061b", "99ff3821-4401-44f0-9d50-d58a01659e7b",
    "0eec5607-efa2-44f3-839c-730c80cd00ff", "7fd2f9d6-76d6-42dc-a988-3a4b7a42831c",
    "ae7aefe7-471d-416f-a487-1fa0b6d0a462", "16592a10-a783-44ad-9460-bac27298afaa",
    "c89c46d0-073a-485c-bdc3-e6cea074d5a1", "564c4c2d-f8db-4b7b-a533-0a3bdb713321",
    "2ab8fe19-02c0-430d-9dcd-31f69e315130", "9af34250-1f7e-452e-87d2-75a90eee2d49",
    "3dce9742-32b4-4a9a-83c1-7811e979fd0d", "0c1a6192-ee94-43af-8f49-feb84cf1a6b6",
    "d59948fe-4bac-4c7d-9ffa-1e9996cd1ea0", "9d563908-35e8-4f79-b359-9d29f81b1c0e",
]
SIBLINGS = [
    "holoemit", "holosphere", "siligemma", "silikernels", "sililoop", "siliquant",
    "silisense", "silistack", "silitok", "silitrain", "silqing", "tokenpage",
    "transverse-interp", "siliqwen", "fractal-neural-synthesis",
]


def cp(src, dst):
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    r = subprocess.run(["cp", "-a", "--reflink=always", src, dst], capture_output=True)
    if r.returncode != 0:
        print("FAIL", src, r.stderr.decode()[:300], flush=True)
    return r.returncode


def main():
    os.makedirs(DST, exist_ok=True)
    os.makedirs(FB + "/proj", exist_ok=True)
    os.makedirs(FB + "/brain", exist_ok=True)
    units = []
    for e in sorted(os.listdir(SRC)):
        p = os.path.join(SRC, e)
        if os.path.isdir(p) and not os.path.islink(p):
            try:
                children = sorted(os.listdir(p))
            except OSError:
                children = []
            if len(children) > 300:
                for c in children:
                    units.append((os.path.join(p, c), os.path.join(DST, e, c)))
            else:
                units.append((p, os.path.join(DST, e)))
        else:
            units.append((p, os.path.join(DST, e)))
    print(f"expedition units: {len(units)}", flush=True)
    with ThreadPoolExecutor(12) as ex:
        list(ex.map(lambda u: cp(*u), units))
    print("EXPEDITION DONE", flush=True)

    jobs = []
    for cid in CIDS:
        s = os.path.join(BRAIN, cid, ".system_generated")
        if os.path.isdir(s):
            jobs.append((s, os.path.join(FB, "brain", cid, ".system_generated")))
    coord = os.path.join(BRAIN, CIDS[0])
    for fn in ("learning_proposal.md", "learning_proposal.md.metadata.json"):
        s = os.path.join(coord, fn)
        if os.path.exists(s):
            jobs.append((s, os.path.join(FB, "brain", CIDS[0], fn)))
    jobs.append(("[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research", FB + "/plugin"))
    jobs.append(("[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros", FB + "/apros"))
    for name in SIBLINGS:
        s = os.path.join("[REDACTED_SECRET:unix_home_path]/Projects", name)
        if os.path.isdir(s):
            jobs.append((s, os.path.join(FB, "proj", name)))
    sq = "[REDACTED_SECRET:unix_home_path]/Projects/publish/siliqwen"
    if os.path.isdir(sq) and not os.path.isdir("[REDACTED_SECRET:unix_home_path]/Projects/siliqwen"):
        jobs.append((sq, FB + "/proj/publish/siliqwen"))
    with ThreadPoolExecutor(8) as ex:
        list(ex.map(lambda u: cp(*u), jobs))
    print("BRAIN/PLUGIN/SIBLINGS DONE", flush=True)
    print("ALL FREEZE DONE", flush=True)


if __name__ == "__main__":
    main()
