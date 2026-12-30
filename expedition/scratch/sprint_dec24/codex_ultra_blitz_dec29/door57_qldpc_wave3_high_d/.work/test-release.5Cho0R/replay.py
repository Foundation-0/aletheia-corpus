"""Regenerate each matrix from its recipe, replay the C proof and check the official lower bounds."""

import json, sys
from pathlib import Path
from css_io import MAIN, cert
from package import derive, digest, check_hash
from cpm.export import expand

sys.path.insert(0, str(MAIN / "verify"))
from qldpc_verify import verify, checks_sha256

LP = {13: (3, 5, 1, 11), 15: (4, 6, 7, 4), 20: (4, 7, 2, 11), 22: (4, 8, 2, 12)}


def lifted(p):
    u, v, a, b = LP[p]
    entries = [
        (0, 0, 0),
        (0, 1, 0),
        (0, 2, 0),
        (1, 0, 0),
        (1, 0, u),
        (1, 2, a),
        (2, 1, 0),
        (2, 1, v),
        (2, 2, b),
    ]
    x = []
    z = []
    for h in range(3):
        for j in range(p):
            x.append(
                sorted(
                    [col * p + (j + shift) % p for row, col, shift in entries if row == h]
                    + [(3 + h) * p + (j - i) % p for i in (0, 1)]
                )
            )
            z.append(
                sorted(
                    [h * p + (j + i) % p for i in (0, 1)]
                    + [(3 + row) * p + (j - shift) % p for row, col, shift in entries if col == h]
                )
            )
    return {"X": x, "Z": z}


def run():
    cpm = {}
    for line in Path("cpm/selected.txt").read_text().splitlines():
        rec = expand(line)
        cpm["{n}-{k}-{d}".format(**rec)] = rec["checks"]
    paths = sorted(Path("candidates").glob("*/codes/*.json"))
    selected = set(Path("selection.txt").read_text().splitlines())
    for path in paths:
        root = path.parents[1]
        doc = json.loads(path.read_bytes())
        slug = path.stem
        x = json.loads((root / "exact.json").read_bytes())
        bound = json.loads((root / "certs" / path.name).read_bytes())
        origin = Path(x["input"])
        selected.remove(str(origin))
        if origin.parent.name == "recipes":
            c = derive(json.loads(origin.read_bytes()))[0]
        elif origin.parent.name == "lp":
            c = lifted(doc["n"] // 6)
        else:
            c = cpm[origin.stem]
        if c != doc["checks"] or check_hash(c) != x["checks_sha256"]:
            raise ValueError(slug + " formula")
        if checks_sha256(doc) != bound["verification"]["checks_sha256"]:
            raise ValueError(slug + " binding")
        if digest(Path("exact_css_dist.c").read_bytes()) != x["solver_sha256"]:
            raise ValueError(slug + " solver")
        if x["solver"] != bound["solver"]:
            raise ValueError(slug + " provenance")
        result = cert(doc["n"], c)
        for k, v in result.items():
            if not k.endswith("_cpu_seconds") and v != x[k]:
                raise ValueError((slug, k))
        if not bound["d_exact"] or bound["d_lower"] != result["d"]:
            raise ValueError(slug + " lower")
        for side in "XZ":
            info = bound["sides"][side]
            if (
                info["witness"] != result["L" + side]
                or info["witness"] != doc["distance"][side]["witness"]
            ):
                raise ValueError(slug + " witness")
            rows = result[side + "_search"][:-1]
            if any(q["hit"] for q in rows) or len(rows) + 1 != result["d" + side.lower()]:
                raise ValueError(slug + " ladder")
            if [(u["W"], u["status"], u["note"]) for u in info["ladder"]] != [
                (q["cap"], "UNSAT", str(q["visits"]) + " branch nodes") for q in rows
            ]:
                raise ValueError(slug + " certificate")
        rep = verify(doc, refute=False, cert=bound)
        if not rep["ok"]:
            raise ValueError(slug + " verification")
        sec = rep["computed"].get("sector_distances", rep.get("sector_distances"))
        if sec is None:
            raise ValueError(list(rep))
        if not all(
            sec[s]["exact"] and sec[s]["lower"] == sec[s]["upper"] == result["d"]
            for s in ["X", "Z", "d"]
        ):
            raise ValueError(sec)
        print(
            slug, "formula OK, C transcript OK, official certificate bounds", result["dx"], result["dz"]
        )
    if selected or not paths:
        raise ValueError(selected)


if __name__ == "__main__":
    run()
