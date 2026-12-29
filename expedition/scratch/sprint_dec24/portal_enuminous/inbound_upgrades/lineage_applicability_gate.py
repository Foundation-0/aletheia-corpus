"""Exact applicability gate for source-bound evaluation receipts (stdlib only).

Corpus scope counts independently sourced roots. Study scope also merges splits
under a common selection/evaluation family. Use canonical source identifiers and
dependencies verified against a manifest. Receipt labels do not establish lineage.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
from typing import Literal, Mapping

Scope = Literal["corpus", "study"]
Status = Literal["proposed", "accepted", "inapplicable", "vetoed_single_lineage"]
State = Literal["verified", "withdrawn", "unknown"]
Exact = Fraction | Decimal | int | str


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def exact(value: Exact) -> Fraction:
    require(isinstance(value, (str, Decimal, int, Fraction)) and not isinstance(value, bool),
            "Use an integer, Fraction, Decimal or exact numeric string")
    try:
        return Fraction(value)
    except (ValueError, OverflowError, ZeroDivisionError) as exc:
        raise ValueError("Expected a finite rational number") from exc


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def canonical(label: str) -> str:
    require(isinstance(label, str) and bool(label.strip()), "Empty lineage field")
    return label.strip().casefold()


def sha_field(value: str) -> str:
    require(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value),
            "Expected lowercase SHA-256")
    return value


@dataclass(frozen=True)
class Source:
    root: str
    artifact_sha256: str
    seed: int | str
    tokenizer_sha256: str
    split_family: str
    study: str

    def __post_init__(self):
        canonical(self.root)
        canonical(self.split_family)
        canonical(self.study)
        sha_field(self.artifact_sha256)
        sha_field(self.tokenizer_sha256)
        if type(self.seed) is not int:
            canonical(self.seed)

    def pipeline_id(self) -> str:
        """Fingerprint derivation details independently of any reported split label."""
        key = (canonical(self.root), self.artifact_sha256,
               self.seed if type(self.seed) is int else canonical(self.seed),
               self.tokenizer_sha256, canonical(self.split_family))
        return digest(json.dumps(key, separators=(",", ":")).encode())


@dataclass(frozen=True)
class Evidence:
    split: str
    source: Source | None
    gain: Exact
    applicable: bool | None
    # Each inner tuple is a sufficient derivation and requires every listed premise.
    derivations: tuple[tuple[str, ...], ...]


@dataclass(frozen=True)
class Gate:
    status: Status
    effective_lineages: int
    groups: tuple[tuple[str, tuple[str, ...]], ...]
    qualifying_lineages: int
    unresolved_splits: tuple[str, ...]


def lineage_groups(rows: list[Evidence], scope: Scope):
    """Merge shared roots/raw sources transitively, plus shared study in study scope."""
    buckets = []
    for row in sorted(rows, key=lambda r: r.split):
        source = row.source
        require(source is not None, f"{row.split}: missing source")
        keys = {("root", canonical(source.root)), ("artifact", source.artifact_sha256)}
        if scope == "study":
            keys.add(("study", canonical(source.study)))
        members, unlinked = [row], []
        for group_keys, group_rows in buckets:
            if keys & group_keys:
                keys |= group_keys
                members.extend(group_rows)
            else:
                unlinked.append((group_keys, group_rows))
        buckets = unlinked + [(keys, members)]
    # Prefer the study anchor at study scope. Identical roots ignore seed/tokenizer churn.
    anchor = "study" if scope == "study" else "root"
    return sorted((f"{anchor}:{min(value for axis, value in keys if axis == anchor)}", members)
                  for keys, members in buckets)


def assess(rows, premise_states: Mapping[str, State], *, scope: Scope = "study",
           min_lineages: int = 3, min_gain: Exact = 0) -> Gate:
    """Require at least min_lineages; each counted group must strictly exceed min_gain."""
    require(scope in ("corpus", "study"), "Unknown lineage scope")
    require(type(min_lineages) is int and min_lineages >= 2, "Minimum lineages must be an integer >= 2")
    require(all(s in ("verified", "withdrawn", "unknown") for s in premise_states.values()),
            "Unknown premise state")
    threshold = exact(min_gain)
    eligible, unresolved, seen = [], [], set()
    has_applicable = False
    for row in rows:
        require(canonical(row.split) not in seen, f"Duplicate split name {row.split}")
        seen.add(canonical(row.split))
        require(row.applicable is None or type(row.applicable) is bool, "Invalid applicability")
        if row.applicable is False:
            continue
        has_applicable = True
        exact(row.gain)
        verified = any(branch and all(premise_states.get(dep) == "verified" for dep in branch)
                       for branch in row.derivations)
        if row.applicable is True and row.source is not None and verified:
            eligible.append(row)
        else:
            unresolved.append(row.split)

    groups = lineage_groups(eligible, scope)
    qualifying = sum(all(exact(row.gain) > threshold for row in members) for _, members in groups)
    if not has_applicable:
        status = "inapplicable"
    elif unresolved:
        status = "proposed"
    elif len(groups) == 1:
        status = "vetoed_single_lineage"
    elif len(groups) >= min_lineages and qualifying == len(groups):
        status = "accepted"
    else:
        status = "proposed"
    return Gate(status, len(groups),
                tuple((key, tuple(sorted(r.split for r in members))) for key, members in groups),
                qualifying, tuple(sorted(unresolved)))


def matched_null():
    """Enumerate all fair sign assignments. Each clone inherits the first source sign."""
    verified = {"receipt": "verified"}
    template = Evidence("split", None, 1, True, (("receipt",),))
    source = Source("root-0", digest(b"corpus-0"), 7, digest(b"tokenizer"), "test", "run-0")
    totals = {}
    for n_sources in (3, 5):
        naive = clones = independent = 0
        for signs in product((-1, 1), repeat=n_sources):
            distinct = [
                replace(template, split=f"split-{i}", gain=sign, source=replace(
                    source, root=f"root-{i}", study=f"run-{i}", artifact_sha256=digest(bytes([i]))))
                for i, sign in enumerate(signs)
            ]
            # Stress changed seeds, tokenizers, run names and split family, with the same raw source.
            copies = [
                replace(template, split=f"clone-{i}", gain=signs[0], source=replace(
                    source, root=f"relabel-{i}", seed=i, tokenizer_sha256=digest(bytes([i])),
                    split_family=f"family-{i}", study=f"run-{i}"))
                for i in range(n_sources)
            ]
            naive += all(exact(row.gain) > 0 for row in copies)
            for scope in ("study", "corpus"):
                clone_gate = assess(copies, verified, scope=scope)
                require((clone_gate.effective_lineages, clone_gate.status) == (1, "vetoed_single_lineage"),
                        "Split cloning bypassed the veto")
                require(assess(reversed(copies), verified, scope=scope) == clone_gate,
                        "Input order changed the gate")
            clones += clone_gate.status == "accepted"
            independent += assess(distinct, verified, min_lineages=n_sources).status == "accepted"
        count = 2**n_sources
        require((naive, clones, independent) == (count // 2, 0, 1), "Matched-null count mismatch")
        totals[n_sources] = {"assignments": count, "naive_split_count": str(Fraction(naive, count)),
                             "lineage_gate_clones": str(Fraction(clones, count)),
                             "lineage_gate_independent": str(Fraction(independent, count))}

    eligible = [replace(template, split=str(i), gain="1/10", source=replace(
        source, root=str(i), artifact_sha256=digest(bytes([i])), study=str(i))) for i in range(3)]
    require(assess(eligible[:2], verified).status == "proposed", "Below the lineage minimum")
    require(assess(eligible, verified, min_gain="0.1").status == "proposed", "Exact strict equality")
    require(assess(eligible, verified, min_gain="0.09999999999999999999").status == "accepted",
            "Exact rational acceptance boundary")
    require(assess([replace(row, applicable=False) for row in eligible], verified).status ==
            "inapplicable", "Explicit inapplicability")
    for state in ({}, {"receipt": "withdrawn"}):
        require(assess(eligible, state).status == "proposed", "Blocked premise cleared release")
    alternate = replace(eligible[0], derivations=(("withdrawn", "receipt"), ("receipt",)))
    require(assess([alternate, *eligible[1:]], {**verified, "withdrawn": "withdrawn"}).status ==
            "accepted", "Verified alternate derivation failed")
    require(assess([replace(eligible[0], source=None), *eligible[1:]], verified).status ==
            "proposed", "Missing source cleared release")
    for invalid in (0.1, True, Decimal("NaN"), "1/0"):
        try:
            exact(invalid)
        except ValueError:
            continue
        raise ValueError(f"Accepted inexact or non-finite input {invalid!r}")
    bridge = replace(eligible[0], split="bridge", source=replace(
        eligible[0].source, artifact_sha256=eligible[1].source.artifact_sha256))
    require(assess([eligible[1], eligible[0], bridge, eligible[2]], verified, scope="corpus")
            .effective_lineages == 2, "Alias bridge failed to merge a shared raw source")
    return totals


def checksum_index(content):
    entries = (line.split(maxsplit=1) for line in content.decode().splitlines())
    return {name.lstrip("*").removeprefix("./"): sha_field(h) for h, name in entries}


def read_study(study: Path, names, frozen_names):
    parsed, hashes = {}, {}
    manifest = (study / "SHA256SUMS").read_bytes()
    pins = checksum_index(manifest)
    seal = "results/freeze.sha256"
    for name in [*names, seal]:
        data = (study / name).read_bytes()
        hashes[name] = digest(data)
        require(hashes[name] == pins.get(name), f"Manifest mismatch for {name}")
        parsed[name] = checksum_index(data) if name == seal else json.loads(data, parse_float=Decimal)
    for name in frozen_names:
        require(hashes[name] == parsed[seal].get(name), f"Selection freeze mismatch for {name}")
    hashes["SHA256SUMS"] = digest(manifest)
    return parsed, hashes


CORPORA = {"wiki": "wikitext-2-raw-v1", "math": "gsm8k/main", "arc": "ai2_arc/arc-challenge"}


def receipt_output(records, sources, hashes, metadata, *, previously_assessed=False, **extra):
    dependencies = tuple(sorted(hashes.values()))
    verified = dict.fromkeys(dependencies, "verified")
    rows = [Evidence(split, sources[split], gain, True, (dependencies,))
            for split, gain in records.items()]
    gates = {scope: assess(rows, verified, scope=scope).__dict__ for scope in ("corpus", "study")}
    if previously_assessed:
        gates["prospective"] = assess([replace(row, applicable=False) for row in rows],
                                      verified).__dict__
    return {"gates": gates, "sources_sha256": hashes, "splits": [
        {"split": row.split, **row.source.__dict__, "pipeline_id": row.source.pipeline_id(),
         "gain": str(exact(row.gain)), **metadata[row.split]} for row in rows], **extra}


def lfm3(study):
    names = ["pins.json", *(f"results/{tag}.json" for tag in
                           ("A", "BEST", "evaluation", "overlap", "selection"))]
    data, hashes = read_study(study, names, ("pins.json", "results/overlap.json", "results/selection.json"))
    ev = data["results/evaluation.json"]["result"]
    overlap = data["results/overlap.json"]
    sel = data["results/selection.json"]["result"]
    a, best = (data[f"results/{tag}.json"] for tag in ("A", "BEST"))
    tok = data["pins.json"]["source"]["tokenizer.json"]
    require(overlap["status"] == "verified" and tok == overlap["tokenizer_sha256"] and
            overlap["data_sha256"] == sel["data_sha256"] and overlap["splits"] == ev["overlap"]
            and ev["freeze"] == hashes["results/freeze.sha256"], "LFM3 data/selection binding mismatch")
    for tag in ("A", "BEST"):
        require(ev["files"][tag] == hashes[f"results/{tag}.json"], f"Unbound LFM3 {tag}")
    require(set(a) == set(best) == set(overlap["splits"]) == {"wiki", "long", "math", "arc"},
            "Unexpected LFM3 splits")
    scores, sources, metadata = {}, {}, {}
    for split, metric in a.items():
        root = "wiki" if split == "long" else split  # LFM3 inputs.py:75–82
        info = overlap["tests"][root]
        scan = overlap["splits"][split]
        targets = scan["windows"] * scan["width"]
        require(targets == metric["targets"] == best[split]["targets"] and
                scan["common_8grams"] == scan["common_64chars"] == 0, f"LFM3 split {split}")
        scores[split] = exact(metric["kl"]) - exact(best[split]["kl"])
        sources[split] = Source(CORPORA[root], info["file_sha256"], "fixed-offset",
                                tok, "upstream-test", ev["freeze"])
        metadata[split] = {"offset": 0 if split == "long" else info["offset"], "targets": targets,
                           "baseline_kl": str(metric["kl"]), "candidate_kl": str(best[split]["kl"])}
    return receipt_output(scores, sources, hashes, metadata, best=sel["best"],
                          dataset_bundle_sha256=overlap["data_sha256"])


def dory(study):
    names = ["pins.json", *(f"results/{tag}.json" for tag in
                           ("parity", "arms", "select", "overlap", "decision"))]
    data, hashes = read_study(study, names, ("pins.json", "results/select.json"))
    pins = data["pins.json"]
    overlap = data["results/overlap.json"]
    decision = data["results/decision.json"]
    winner = data["results/select.json"]["result"]["BEST"]
    require(winner == decision["BEST"] and
            overlap["freeze"] == decision["freeze"] == hashes["results/freeze.sha256"],
            "Dory selection binding mismatch")
    a = data["results/parity.json"]["result"]["scores"]["A"]
    best = data["results/arms.json"]["result"]["scores"][winner]
    require(set(a) == set(best) == set(overlap["splits"]) == {"eval_in", "eval_ood", "arc"},
            "Unexpected Dory splits")
    scores, sources, metadata = {}, {}, {}
    for split, info, root in zip(("eval_in", "eval_ood", "arc"), pins["samples"],
                                 ("wiki", "math", "arc"), strict=True):
        scan = overlap["splits"][split]
        require(info["part"] == ("test" if root == "wiki" else root) and
                scan["ids_sha256"] == info["ids_sha256"] and
                scan["full"]["all"] == scan["sample"]["all"] == [0, 0] and
                len(a[split]["windows"]) == len(best[split]["windows"]) == info["rows"],
                f"Dory split {split}")
        scores[split] = exact(a[split]["kl"]) - exact(best[split]["kl"])
        sources[split] = Source(CORPORA[root], info["file_sha256"], "fixed-offset",
                                pins["teacher"]["tokenizer.json"], "upstream-test", overlap["freeze"])
        metadata[split] = {"offset": info["offset"], "targets": info["rows"] * info["width"],
                           "baseline_kl": str(a[split]["kl"]), "candidate_kl": str(best[split]["kl"])}
    return receipt_output(scores, sources, hashes, metadata, previously_assessed=True,
                          best=winner, study_verdict=decision["verdict"])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sprint", type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    result = {"matched_null": matched_null()}
    result["lfm3"] = lfm3(args.sprint / "gpu_strike20_gauss_seidel_deconv" / "deliverable")
    dory_study = args.sprint / "gpu_strike22_dory_m2_deconv" / "deliverable"
    result["dory"] = dory(dory_study) if dory_study.is_dir() else "unavailable"
    if isinstance(result["dory"], dict):
        result["cross_study_shared_raw_sources"] = sorted(
            {split["artifact_sha256"] for split in result["lfm3"]["splits"]} &
            {split["artifact_sha256"] for split in result["dory"]["splits"]})
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
