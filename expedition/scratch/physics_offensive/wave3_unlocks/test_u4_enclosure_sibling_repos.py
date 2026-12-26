"""Audit stored rational Frobenius-enclosure records at pinned Git refs."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from math import comb, lcm
from pathlib import Path
import re
import subprocess


def inertia(matrix, shift=Q(0)):
    """Exact Sylvester counts, including a 2 by 2 pivot when all diagonals vanish."""
    a = [[v + (shift if i == j else 0) for j, v in enumerate(row)]
         for i, row in enumerate(matrix)]
    positive = negative = zero = 0
    while a:
        size = len(a)
        diagonal = next((i for i in range(size) if a[i][i]), None)
        if diagonal is not None:
            pivot = a[diagonal][diagonal]
            positive += pivot > 0
            negative += pivot < 0
            rest = [i for i in range(size) if i != diagonal]
            a = [[a[i][j]-a[i][diagonal]*a[j][diagonal]/pivot for j in rest] for i in rest]
            continue
        pair = next(((i, j) for i in range(size) for j in range(i+1, size) if a[i][j]), None)
        if pair is None:
            zero += size
            break
        u, v = pair
        positive += 1
        negative += 1
        rest = [i for i in range(size) if i not in pair]
        a = [[a[i][j]-(a[i][u]*a[j][v]+a[i][v]*a[j][u])/a[u][v]
              for j in rest] for i in rest]
    return [positive, negative, zero]


def classify(matrix, radius):
    signs = inertia(matrix)
    lower = inertia(matrix, -radius)
    upper = inertia(matrix, radius)
    if lower[0] == len(matrix):
        return signs, "FORCED_PD", False, None
    if upper[1] or upper[2]:
        return signs, "FORCED_NON_PD", False, None
    if signs[1] < 2:
        return signs, "FORCED_ABSTAIN", False, None

    rho_sq = radius**2
    if signs[0] == 0:
        negative_sq = sum(value*value for row in matrix for value in row)
        is_non_pd = negative_sq >= rho_sq
        return signs, "FORCED_NON_PD" if is_non_pd else "FORCED_ABSTAIN", is_non_pd, str(negative_sq)

    # Isolate each negative eigenvalue using exact inertia at rational cuts.
    spectral_bound = max(sum(map(abs, row)) for row in matrix)
    # Scale the eigenvalues to algebraic integers. A nonzero difference
    # from the threshold then has a nonzero integer field norm and bounded
    # conjugates indexed by the subsets of distinct eigenvalue positions.
    scale = lcm(*(value.denominator for row in matrix for value in row))
    scaled_threshold = rho_sq*scale**2
    denom = scaled_threshold.denominator
    bound = denom*len(matrix)*(scale*spectral_bound)**2 + abs(scaled_threshold.numerator)
    separation = 1/(denom*scale**2 * max(Q(1), bound)**(comb(len(matrix), signs[1])-1))
    intervals = [(-spectral_bound, Q(0)) for _ in range(signs[1])]
    while True:
        for index, (lo, hi) in enumerate(intervals):
            mid = (lo+hi)/2
            _, n_less, n_equal = inertia(matrix, -mid)
            if n_less <= index < n_less+n_equal:
                intervals[index] = (mid, mid)
            elif index < n_less:
                intervals[index] = (lo, mid)
            else:
                intervals[index] = (mid, hi)
        lower_sq = sum(hi*hi for _, hi in intervals)
        upper_sq = sum(lo*lo for lo, _ in intervals)
        bounds = [str(lower_sq), str(upper_sq)]
        if lower_sq >= rho_sq:
            return signs, "FORCED_NON_PD", True, bounds
        if upper_sq < rho_sq:
            return signs, "FORCED_ABSTAIN", False, bounds
        if rho_sq-separation < lower_sq and upper_sq < rho_sq+separation:
            return signs, "FORCED_NON_PD", True, [str(rho_sq)]*2


MATRIX_NAMES = {
    "b", "h0", "hessian", "midpointhessian", "hessiancenter", "hessianmidpoint",
    "basematrix", "gram", "grammatrix", "midpointgram", "matrix", "center",
    "matrixcenter", "matrixmidpoint", "jacobian", "jacobiancenter",
}
RADIUS_NAMES = {
    "rho", "rhoq", "radius", "radiusq", "frobeniusradius", "frobeniusbound",
    "frobeniuserror", "enclosureradius", "matrixradius", "hessianradius",
    "gramradius", "frobeniusradiusq", "frobeniusnormbound", "normradius",
}
EXPLICIT_FROBENIUS = {key for key in RADIUS_NAMES if key.startswith("frobenius")}
TOPIC = re.compile(r"hessian|krawczyk|bareiss|voronoi|frobenius|\bgram\b|sylvester", re.I)
RADIUS = re.compile(r"frobenius|\brho\b|ρ|radius|enclos|perturbation|norm.bound", re.I)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def snapshot(repo, prs):
    pinned = {"HEAD": git(repo, "rev-parse", "HEAD").decode().strip()}
    for number, oid in sorted(prs.items()):
        ref = f"refs/audit/pr-{number}"
        actual = git(repo, "rev-parse", ref).decode().strip()
        if oid != actual:
            raise ValueError(f"PR {number} moved from {oid} to {actual}")
        pinned[ref] = oid
    blob_paths = defaultdict(set)
    for oid in pinned.values():
        for line in git(repo, "ls-tree", "-r", "-z", oid).split(b"\0"):
            if line:
                info, path = line.split(b"\t")
                _, kind, blob = info.split()
                if kind == b"blob":
                    blob_paths[blob].add(path.decode())
    return pinned, blob_paths


def records(value, location="$"):
    if isinstance(value, dict):
        normalized = {re.sub("[^a-z0-9]", "", key.lower()): raw for key, raw in value.items()}
        for matrix_name in sorted(normalized.keys() & MATRIX_NAMES):
            raw = normalized[matrix_name]
            if not isinstance(raw, list) or not raw or not all(
                isinstance(row, list) and len(row) == len(raw) for row in raw
            ):
                continue
            try:
                matrix = [[Q(entry) for entry in row] for row in raw]
            except (TypeError, ValueError, ZeroDivisionError):
                continue
            for radius_name in sorted(normalized.keys() & RADIUS_NAMES):
                try:
                    radius = Q(normalized[radius_name])
                except (TypeError, ValueError, ZeroDivisionError):
                    continue
                norm = normalized.get("norm", normalized.get("perturbationnorm", ""))
                explicit = radius_name in EXPLICIT_FROBENIUS or str(norm).lower() == "frobenius"
                yield location, matrix_name, radius_name, matrix, radius, explicit
        for key, child in value.items():
            yield from records(child, f"{location}.{key}")
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from records(child, f"{location}[{index}]")


def scan(repo, prs, check):
    pinned, blobs = snapshot(repo, prs)
    counts = Counter()
    topic_files = set()
    nearby_files = set()
    pairs = {}
    ambiguous = []
    format_counts = Counter()
    fingerprint = sha256()
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as cat:
        for oid, paths in sorted(blobs.items()):
            cat.stdin.write(oid+b"\n")
            cat.stdin.flush()
            printed_oid, kind, size = cat.stdout.readline().split()
            data = cat.stdout.read(int(size))
            separator = cat.stdout.read(1)
            check(printed_oid == oid and kind == b"blob" and len(data) == int(size)
                  and separator == b"\n", "complete blob read")
            paths = sorted(paths)
            fingerprint.update(oid + b"\0" + "\0".join(paths).encode() + b"\n")
            format_counts.update(Path(path).suffix or "(none)" for path in paths)
            if data.startswith(b"\x1f\x8b"):
                data = gzip.decompress(data)
                counts["gzip"] += 1
            try:
                source = data.decode()
            except UnicodeDecodeError:
                counts["binary"] += 1
                continue
            if "\0" in source:
                counts["binary"] += 1
                continue
            counts["text"] += 1
            if TOPIC.search(source):
                topic_files.update(paths)
                if RADIUS.search(source):
                    nearby_files.update(paths)
            if not any(path.endswith((".json", ".json.gz", ".jsonl")) for path in paths):
                continue
            counts["json"] += 1
            payloads = source.splitlines() if all(path.endswith(".jsonl") for path in paths) else [source]
            for payload in payloads:
                for location, mkey, rkey, matrix, rho, explicit in records(json.loads(payload, parse_float=Q)):
                    origin = {"blob": oid.decode(), "paths": paths, "record": location,
                              "matrix_key": mkey, "radius_key": rkey}
                    if not explicit:
                        ambiguous.append(origin)
                        continue
                    check(rho >= 0 and all(matrix[i][j] == matrix[j][i]
                                          for i in range(len(matrix)) for j in range(i)),
                          "symmetric centre with nonnegative radius")
                    key = tuple(map(tuple, matrix)), rho
                    if key not in pairs:
                        signs, verdict, recovery, bound = classify(matrix, rho)
                        pairs[key] = {"B": [[str(v) for v in row] for row in matrix],
                                      "rho": str(rho), "inertia": signs, "verdict": verdict,
                                      "recovery": recovery, "negative_square_bounds": bound,
                                      "origins": []}
                    pairs[key]["origins"].append(origin)
        cat.stdin.close()
        check(cat.wait() == 0, "git blob stream exited cleanly")
    return {"refs": pinned, "unique_blobs": len(blobs), "inventory_sha256": fingerprint.hexdigest(),
            "blob_counts": counts, "suffix_counts": format_counts, "topic_paths": sorted(topic_files),
            "topic_and_radius_paths": sorted(nearby_files), "ambiguous_records": ambiguous,
            "pairs": list(pairs.values())}


def verify(cache):
    checks = 0

    def check(condition, description):
        nonlocal checks
        if not condition:
            raise ValueError(description)
        checks += 1

    for entries, rho, expected, recovered in (
        ([[2, 0], [0, 3]], Q(1), "FORCED_PD", False),
        ([[1, 0], [0, -2]], Q(1), "FORCED_NON_PD", False),
        ([[-Q(4, 5), 0], [0, -Q(3, 5)]], Q(1), "FORCED_NON_PD", True),
        ([[-Q(4, 5), 0], [0, -Q(1, 5)]], Q(1), "FORCED_ABSTAIN", False),
        ([[-3, 1, 0], [1, -3, 0], [0, 0, 1]], Q(17, 4), "FORCED_NON_PD", True),
        ([[-3, 1, 0], [1, -3, 0], [0, 0, 1]], Q(9, 2), "FORCED_ABSTAIN", False),
        ([[-Q(84, 25), Q(12, 25), 0], [Q(12, 25), -Q(91, 25), 0], [0, 0, 1]], Q(5),
         "FORCED_NON_PD", True),
    ):
        _, verdict, found, _ = classify([list(map(Q, row)) for row in entries], rho)
        check(verdict == expected and found == recovered, "enclosure control")
    check(inertia([[Q(0), Q(1), Q(0)], [Q(1), Q(0), Q(0)], [Q(0)]*3]) == [1, 1, 1],
          "off-diagonal pivot and zero mode")

    repos = {}
    for name in ("point-charges", "incentre-lattices"):
        prs = {row["number"]: row["headRefOid"]
               for row in json.loads((cache/f"{name}-prs.json").read_text())}
        if name == "point-charges":
            prs[26] = "684284d94ec4de8d6ada39cfe8667869f82e0eb4"
        repos[name] = scan(cache/name, prs, check)
    pairs = [pair for repo in repos.values() for pair in repo["pairs"]]
    recovery_count = sum(pair["recovery"] for pair in pairs)
    unresolved = sum(pair["verdict"] == "UNRESOLVED_EXACT_COMPARISON" for pair in pairs)
    return {"verdict": ("UNRESOLVED" if unresolved else
                        "SURVIVES" if recovery_count else "KILL_GATE_TRIPPED"),
            "checks": checks, "stored_pairs": len(pairs), "recoveries": recovery_count,
            "unresolved": unresolved, "repositories": repos}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="directory of shallow clones and PR snapshots")
    print(json.dumps(verify(parser.parse_args().cache), sort_keys=True))
