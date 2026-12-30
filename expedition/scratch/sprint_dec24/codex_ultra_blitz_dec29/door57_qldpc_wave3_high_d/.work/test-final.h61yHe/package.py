"""Reconstruct candidate checks, execute the exact C proof and stage QEC JSON."""

from css_io import MAIN, read, cert, matrix
from refine import change
from shorten import strip, mask, indices, thin
from pathlib import Path
import hashlib, json, math, sys, subprocess

sys.path.insert(0, str(MAIN / "verify"))
from check_codes_format import canonical


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_hash(c):
    return digest(json.dumps(c, sort_keys=True, separators=(",", ":")).encode())


def derive(a):
    src = a["source"]
    base = read(src)
    family = base["family"]
    c = base["checks"]
    n = base["n"]
    if "steps" in a:
        for step, (s, i, j) in enumerate(a["steps"]):
            c = change(c, n, a["k"], s, i, j, step == len(a["steps"]) - 1)
            n -= 1
        recipe = f"Contract codes/{src}.json by {a['steps']}. At (S,i,j) with i<j XOR column j into i on side S. Keep opposite rows with equal bits i and j. For i=j keep only opposite rows avoiding j and skip the XOR. Delete j on both sides, close the index gap and omit zero rows. At the end keep the first independent rows on each side in input order."
    else:
        i = a["moves"][0]
        s = a["side"]
        recipe = f"Puncture codes/{src}.json on {s} at column {i}. Drop opposite checks meeting that column. Delete the column on both sides and close the index gap. "
        for k in "XZ":
            opts = [strip(mask(r), i) for r in c[k] if s == k or i not in r]
            keep = [opts[j] for j in a["order"][k]] if "order" in a else thin(opts)
            c[k] = [list(indices(x)) for x in keep] + a["add"][k]
        if "order" in a:
            recipe += f"The parent is the SmallGroup(32,21) two-block construction with GAP supports [1,2,3,17] and [1,7,22,31]. Keep these zero-based rows of the filtered lists in this order {a['order']}. "
        else:
            recipe += "Keep the first independent rows in input order. "
        recipe += f"Append these logical supports as checks in the new numbering {a['add']}."
    return c, family, recipe


def layout(n, c):
    run = subprocess.run([".work/layout"], text=True, input=matrix(n, c), capture_output=True)
    if run.returncode == 1:
        return None
    run.check_returncode()
    pts = json.loads(run.stdout)
    return dict(
        coordinates=[[x + y / 2, y * math.sqrt(3) / 2] for x, y in pts],
        layers=2,
        interaction_radius=7.0,
    )


def build(p):
    a = json.loads(p.read_bytes())
    n = a["n"]
    if p.parent.name == "recipes":
        c, fam, recipe = derive(a)
    else:
        c = a["checks"]
        recipe = a["construction"]
        fam = "lifted-product" if p.parent.name == "lp" else "pair-partition-cpm"
    c = {s: c[s] for s in "XZ"}
    r = cert(n, c)
    if any(a[k] != r[k] for k in "nkdw"):
        raise ValueError((p, r))
    k, d, w = r["k"], r["d"], r["w"]
    name = f"[[{n},{k},{d}]]"
    original = f"{n}-{k}-{d}"
    slug = original
    for suffix in ("-b", "-c", "-d", "-e"):
        if not (MAIN / "codes" / (slug + ".json")).exists():
            break
        slug = original + suffix
    dest = Path("candidates", slug)
    for sub in ("codes", "certs", "notes"):
        (dest / sub).mkdir(parents=True, exist_ok=True)
    r["checks_sha256"] = check_hash(c)
    r["solver_sha256"] = digest(Path("exact_css_dist.c").read_bytes())
    r["method"] = (
        "Ascending exhaustive CSS syndrome branch and bound, one first-qubit root per column. See PROOF.md."
    )
    r["input"] = str(p)
    r["solver"] = "exact_css_dist.c sha256 " + r["solver_sha256"]
    (dest / "exact.json").write_text(canonical(r))
    distance = {"d": d}
    sides = {}
    for s in "XZ":
        side = r["d" + s.lower()]
        distance[s] = {"value": side, "confidence": "upper_bound", "witness": r["L" + s]}
        ladder = [
            dict(W=row["cap"], status="UNSAT", note=f"{row['visits']} branch nodes")
            for row in r[s + "_search"]
            if row["cap"] < d and not row["hit"]
        ]
        if len(ladder) != d - 1:
            raise ValueError("unclosed ladder")
        sides[s] = dict(
            value=side,
            proved_min=d,
            exact=True,
            secs=r[s + "_cpu_seconds"],
            witness=r["L" + s],
            ladder=ladder,
        )
    notes = "Code distance only. No memory circuit or circuit-level distance claimed."
    if slug == "120-2-13":
        notes += " The similar check graph signature of codes/120-2-12.json does not imply equivalence. Its weight-12 logical cannot exist here."
    if slug == "150-30-11-b":
        notes += " The graph signature also occurs at codes/150-30-10-b.json. Its weight-10 logical excludes equivalence by permutation or single-qubit Clifford operations."
    if slug == "63-13-8":
        fam = "2bga-nonabelian"
    doc = dict(
        schema_version="0.2",
        name=name,
        code_type="CSS",
        n=n,
        k=k,
        checks=c,
        distance=distance,
        provenance=dict(
            authors=["@ahrazzle"],
            construction=recipe,
            origin="submission",
            date="2026-12-29",
            model="GPT-6",
            harness="Codex",
            notes=notes,
        ),
        family=fam,
    )
    loc = layout(n, c)
    if loc:
        doc["locality"] = loc
    (dest / "codes" / f"{slug}.json").write_text(canonical(doc))
    v = dict(
        level="solver",
        checks_sha256=check_hash({s: sorted(c[s]) for s in "XZ"}),
        note="Exhaustive integer syndrome search with row-space filtering, repeated by an independent pure Python search with a tail table. See the note for the completeness argument.",
    )
    record = dict(
        name=name,
        d=d,
        d_lower=d,
        d_exact=True,
        encoding="CSS support branch and bound",
        solver=r["solver"],
        symmetry=False,
        sides=sides,
        verification=v,
    )
    (dest / "certs" / f"{slug}.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(slug, fam, "w", w, "q", r["q"], "dx/dz", r["dx"], r["dz"], "bilayer", bool(loc), flush=True)


if __name__ == "__main__":
    paths = (
        [Path(p) for p in sys.argv[1:]]
        if sys.argv[1:]
        else [
            Path(line.strip())
            for line in Path("selection.txt").read_text().splitlines()
            if line.strip()
        ]
    )
    for p in paths:
        build(p)
