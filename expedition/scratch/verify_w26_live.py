#!/usr/bin/env python3
"""Verify live GitHub readback and hygiene across ground0 PR #37 and 11 Issue #1 trackers."""

import json
import re
import subprocess

REPOS = [
    ("Foundation-0/polytope-ehrhart-pick-volume-certs", "9cd7ef57e09709d4d01905948cad2c6f7f6ada74"),
    ("Foundation-0/order-theory-birkhoff-dilworth-certs", "87f37ff876000cf9a72d90ba14ba6bff4bd30c11"),
    ("aska-physical/optics-diffraction-fraunhofer-grating-certs", "0060bdaa25e6b985c12617c3565b9be3a541d363"),
    ("Moissanite-Labs/chunked-prefill-ttft-tpot-certs", "a0e6bbb16549fe1f80b14f157d22b2ab98732881"),
    ("Foundation-0/network-flow-maxflow-mincut-certs", "76c6c76eb1f4e5f6384acd79f6f008236d613186"),
    ("aska-physical/astrophysics-lane-emden-polytrope-certs", "f4e1f8a60d8e466b98e3cf28778d45bea2065a89"),
    ("Moissanite-Labs/flash-decoding-splitk-merge-certs", "82e48e8afacaa402aded9b8fc25adfd2503d34fc"),
    ("Moissanite-Labs/linear-attention-deltanet-state-certs", "40a666544eb9aa9b6d714dd529c001a5a5c75222"),
    ("aska-physical/boltzmann-transport-chapman-enskog-certs", "dce5918008849ed9b45afb43cab0e40aa1e2bd0b"),
    ("aska-physical/hydrodynamics-shallow-water-kdv-certs", "52d0d870742c8fe4784092c7885dbfde17af83f6"),
    ("Moissanite-Labs/fp4-nvfp4-block-scale-certs", "c5a10dbfa46a9ecff510ff983462198b4cb75846"),
]

HYGIENE_RE = re.compile(
    r'(/home/|/tmp/|Wave\s+\d|Track\s+S|SOP-\d|LPI-\d|Cycle\s+\d|'
    r'\b(?:10[S-Z]|11[A-D])\b|claude|codex|qwen|gemini|astra|devin|vibe|'
    r'openai|anthropic|aletheia|deepseek|mistral|hermes|opencode|gho_|chabi)',
    re.I,
)


def gh_json(args: list[str]) -> dict:
    res = subprocess.run(["gh", *args], capture_output=True, text=True, check=True)
    return json.loads(res.stdout)


pr = gh_json([
    "pr", "view", "37", "-R", "Foundation-0/ground0",
    "--json", "number,url,state,mergeable,baseRefName,headRefName,headRefOid,title,body",
])
assert pr["state"] == "OPEN", pr
assert pr["mergeable"] == "MERGEABLE", pr
assert pr["baseRefName"] == "feat/exact-cert-foundations-5-lean", pr
assert pr["headRefName"] == "feat/exact-cert-foundations-6-lean", pr
assert pr["headRefOid"] == "a7731dc44c19877f3447c111096a50f2acd761c2", pr
pr_hits = HYGIENE_RE.findall(pr["title"] + "\n" + pr["body"])
assert not pr_hits, f"PR #37 hygiene hits: {pr_hits}"
print(f"PR #37 OK: {pr['url']} state={pr['state']} mergeable={pr['mergeable']} sha={pr['headRefOid'][:12]}")

for repo, sha in REPOS:
    iss = gh_json(["issue", "view", "1", "-R", repo, "--json", "number,url,state,title,body"])
    assert iss["number"] == 1, (repo, iss)
    assert iss["state"] == "OPEN", (repo, iss)
    assert iss["title"] == "Breakthrough tracker", (repo, iss["title"])
    assert sha in iss["body"], (repo, "missing commit SHA", sha)
    hits = HYGIENE_RE.findall(iss["title"] + "\n" + iss["body"])
    assert not hits, f"{repo}#1 hygiene hits: {hits}"
    print(f"ISSUE #1 OK: {iss['url']} state={iss['state']} sha={sha[:12]} bytes={len(iss['body'])}")

print("ALL 12/12 LIVE READBACK & HYGIENE CHECKS PASSED")
