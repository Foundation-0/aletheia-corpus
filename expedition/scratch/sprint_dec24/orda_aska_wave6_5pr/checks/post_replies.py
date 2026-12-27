"""Publish the approved targets and preserve byte-exact GitHub readbacks."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT.parents[2] / "scripts/verify_apros_gate.py"
TARGETS = {
    "weft-loom_55": ("Moissanite-Labs", "weft-loom", 55, "pr", True),
    "weft-loom_56": ("Moissanite-Labs", "weft-loom", 56, "pr", True),
    "kernels_56": ("Moissanite-Labs", "kernels", 56, "pr", True),
    "silic0n_11": ("Foundation-0", "silic0n", 11, "pr", True),
    "definition_21": ("Foundation-0", "definition", 21, "pr", False),
    "kernels_52": ("Moissanite-Labs", "kernels", 52, "issue", False),
}
FOOTER = "Automated posting by agentic team with human oversight."
CLEAN = "summary: 0 failure(s), 0 warning(s)"


def must(condition, label):
    if not condition:
        raise RuntimeError(label)


def gh(*args):
    return subprocess.check_output(["gh", *args], cwd=ROOT)


def gate(file, log):
    result = subprocess.check_output([sys.executable, "-I", "-B", str(GATE),
                                      "--dupes", "--strict", str(file)], cwd=ROOT)
    must(CLEAN in result.decode().splitlines(), f"Prose gate did not report 0/0 on {file.name}")
    log.write_bytes(result)


def pages(*args):
    return [item for page in json.loads(gh("api", "--paginate", "--slurp", *args)) for item in page]


def archived(name, kind):
    path = ROOT / "raw" / f"{name}_{kind}.json"
    return [item for page in json.loads(path.read_bytes()) for item in page]


def publish(name):
    org, repo, number, kind, fixed = TARGETS[name]
    short = f"{org}/{repo}"
    stem = f"repos/{short}"
    check = ROOT / "checks"
    path = ROOT / "replies" / f"reply_{name}.md"
    data = path.read_bytes()
    gate(path, check / f"{name}_pre_apros.log")
    fields = "number,state,url,body"
    if kind == "pr":
        fields += ",headRefOid,headRepositoryOwner,isCrossRepository"
    meta = json.loads(gh(kind, "view", str(number), "-R", short, "--json", fields))
    expected_path = f"/{short}/{'pull' if kind == 'pr' else 'issues'}/{number}"
    must(urlsplit(meta["url"]).path == expected_path and meta["number"] == number, "unexpected destination")
    must(meta["state"] == "OPEN", f"{name} closed during review")
    if kind == "pr":
        sha_file = check / f"{name}_pushed_sha.txt"
        want_head = sha_file.read_text().strip() if fixed else json.loads(
            (ROOT / "raw" / f"{name}_pr.json").read_bytes())["headRefOid"]
        must(meta["headRefOid"] == want_head, f"{name} changed head during review")
        must(meta["headRepositoryOwner"]["login"] == org and not meta["isCrossRepository"],
             f"{name} is not an org branch")
    entries = pages(f"{stem}/issues/{number}/comments?per_page=100")
    snapshot = {"comments": entries}
    if kind == "pr":
        snapshot["reviews"] = pages(f"{stem}/pulls/{number}/reviews?per_page=100")
        snapshot["inline"] = pages(f"{stem}/pulls/{number}/comments?per_page=100")
    all_entries = [x for entries_of_kind in snapshot.values() for x in entries_of_kind]
    for key, live_entries in snapshot.items():
        def peer(entries_of_kind):
            return {x["id"]: x.get("body") for x in entries_of_kind if x["user"]["login"].lower() == "orda-aska"}
        must(peer(live_entries) == peer(archived(name, key)), f"New or edited peer text on {name}")
    has_footer = any("automated posting" in body.lower()
                     for body in [meta["body"], *(x.get("body") or "" for x in all_entries)])
    if has_footer:
        must(FOOTER.encode() not in data, f"Repeated attribution in {name}")
    else:
        must(data.decode().splitlines()[-1] == f"> {FOOTER}", f"Missing attribution in {name}")
    existing = [x["html_url"] for x in entries if (x.get("body") or "").encode() == data
                and x["user"]["login"] == "ahrazzle"]
    must(len(existing) <= 1, f"Duplicate live copies for {name}")
    url = existing[0] if existing else gh(kind, "comment", str(number), "-R", short,
                                          "--body-file", str(path)).decode().strip()
    parsed = urlsplit(url)
    match = re.fullmatch(r"issuecomment-(\d+)", parsed.fragment)
    must(parsed.scheme == "https" and parsed.netloc == "github.com" and parsed.path == expected_path and match,
         f"Unexpected comment URL for {name}")
    response = gh("api", f"{stem}/issues/comments/{match[1]}")
    live = json.loads(response)
    must(live["html_url"] == url and live["user"]["login"] == "ahrazzle", "unexpected readback")
    (ROOT / "raw" / f"{name}_posted_comment.json").write_bytes(response)
    readback = ROOT / "replies" / f"live_{name}.md"
    readback.write_bytes(live["body"].encode())
    must(readback.read_bytes() == data, f"Byte mismatch on {url}")
    gate(readback, check / f"{name}_live_apros.log")
    (check / f"{name}_comment_url.txt").write_text(url + "\n")
    print(f"{name} exact readback and 0/0 {url}", flush=True)


if __name__ == "__main__":
    os.environ.update(CUDA_VISIBLE_DEVICES="", WEIGHTS="0", GH_PROMPT_DISABLED="1")
    for name in sys.argv[1:]:
        publish(name)
