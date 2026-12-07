#!/usr/bin/env python3
"""M2a-v2 vacuity corpus quality + anti-leakage suite (Track S254 / EXP-Q122).

Zero bare asserts (R4 -I -O -B parity). Verifies the v2 stratified track-grouped
corpus: zero track/file/content overlap, real_audit_catch stratified ~60/20/20
across train/val/test, span validity, mutant authenticity, and hygiene. Run:
  python3 -I -B test_build_vacuity_corpus.py
  python3 -I -O -B test_build_vacuity_corpus.py
  python3 -I -B -W error test_build_vacuity_corpus.py
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import build_vacuity_corpus as bvc

MAN_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dataset_manifest.json")
CORPUS_NAME = "vacuity_corpus_v2.jsonl"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def load_corpus():
    path = os.path.join(bvc.export_dir(), CORPUS_NAME)
    with open(path, "r", encoding="utf-8") as fh:
        examples = [json.loads(ln) for ln in fh if ln.strip()]
    with open(MAN_PATH, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    return examples, manifest, path


def t_schema_and_ids(examples, manifest):
    keys = {"id", "origin", "track_group", "source_file", "language", "split", "label", "spans", "snippet"}
    ids = set()
    for e in examples:
        require(keys.issubset(e.keys()), f"missing fields in {e.get('id')}")
        require(e["id"] not in ids, f"duplicate id {e['id']}")
        ids.add(e["id"])
        require(e["origin"] in bvc.ORIGINS, f"bad origin {e['origin']}")
        require(e["split"] in bvc.SPLITS, f"bad split {e['split']}")
        require(e["language"] in ("python", "lean"), f"bad language {e['language']}")
        require(len(e["snippet"].splitlines()) >= 1, "empty snippet")
    require(len(examples) == manifest["n_total"], "manifest n_total mismatch")


def t_track_group_disjoint(examples, manifest):
    by_split = {s: {e["track_group"] for e in examples if e["split"] == s} for s in bvc.SPLITS}
    for a in bvc.SPLITS:
        for b in bvc.SPLITS:
            if a < b:
                require(not (by_split[a] & by_split[b]), f"track_group overlap {a}/{b}")
    for e in examples:
        require(manifest["track_group_split"][e["track_group"]] == e["split"],
                f"split assignment inconsistent for {e['id']}")


def t_source_file_disjoint(examples, manifest):
    by_split = {s: {e["source_file"] for e in examples if e["split"] == s} for s in bvc.SPLITS}
    for a in bvc.SPLITS:
        for b in bvc.SPLITS:
            if a < b:
                require(not (by_split[a] & by_split[b]), f"source_file overlap {a}/{b}")


def t_spans_valid(examples, manifest):
    valid = set(bvc.CLASSES)
    for e in examples:
        n = len(e["snippet"].splitlines())
        if e["label"] == "CLEAN":
            require(e["spans"] == [], f"CLEAN with spans: {e['id']}")
            continue
        require(e["label"] in valid, f"bad class {e['label']}")
        require(len(e["spans"]) >= 1, f"positive without spans: {e['id']}")
        for sp in e["spans"]:
            require(1 <= sp["start_line"] <= sp["end_line"] <= n,
                    f"span out of bounds in {e['id']}: {sp} (n={n})")
            require(sp["vacuity_class"] == e["label"], f"span class mismatch in {e['id']}")


def t_label_coverage(examples, manifest):
    labels = {e["label"] for e in examples}
    require(labels == set(bvc.CLASSES) | {"CLEAN"}, "missing label coverage")
    origins = {e["origin"] for e in examples}
    require(origins == set(bvc.ORIGINS), "missing origin coverage")
    cc = Counter(e["label"] for e in examples)
    for cls in bvc.CLASSES:
        require(cc[cls] >= 4, f"class {cls} underrepresented: {cc[cls]}")


def t_obfuscated_headroom(examples, manifest):
    test_pos = [e for e in examples if e["split"] == "test" and e["label"] != "CLEAN"]
    obf = [e for e in test_pos if e["origin"] == "ast_mutant_obfuscated"]
    direct = [e for e in test_pos if e["origin"] == "ast_mutant_direct"]
    require(len(obf) >= 30, f"obfuscated test slice too small: {len(obf)}")
    require(len(direct) >= 30, f"direct test slice too small: {len(direct)}")
    def recall(subset):
        return sum(1 for e in subset if e["label"] in bvc.naive_hits(e["snippet"])) / len(subset)
    r_obf, r_direct, r_all = recall(obf), recall(direct), recall(test_pos)
    require(r_obf <= 0.5, f"naive regex solves obfuscated slice too well: {r_obf:.3f}")
    require(r_direct > r_obf, "direct mutants not easier than obfuscated for regex")
    reported = manifest["naive_regex_baseline_test"]
    require(abs(reported["obfuscated"] - r_obf) < 1e-3, "manifest obfuscated recall mismatch")
    require(abs(reported["overall"] - r_all) < 1e-3, "manifest overall recall mismatch")


def t_no_home_paths(examples, manifest):
    for e in examples:
        require("/home/" not in e["snippet"], f"raw home path in {e['id']}")
        require("/home/" not in e["source_file"], f"raw home path in source_file of {e['id']}")
    with open(os.path.join(bvc.export_dir(), CORPUS_NAME), "r", encoding="utf-8") as fh:
        raw = fh.read()
    require("/home/" not in raw, "raw home path in export")


def t_no_secrets(examples, manifest):
    for e in examples:
        for rx in bvc.SECRET_RES:
            require(not rx.search(e["snippet"]), f"secret pattern in {e['id']}")


def t_manifest_sha_and_counts(examples, manifest):
    path = os.path.join(bvc.export_dir(), CORPUS_NAME)
    with open(path, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    require(sha == manifest["corpus_sha256"], "corpus sha256 mismatch")
    require(manifest["schema_version"] == bvc.SCHEMA_VERSION, "manifest schema_version mismatch")
    require(dict(Counter(e["split"] for e in examples)) == manifest["split_counts"], "split counts mismatch")
    require(dict(Counter(e["origin"] for e in examples)) == manifest["origin_counts"], "origin counts mismatch")
    require(dict(Counter(e["label"] for e in examples)) == manifest["class_counts"], "class counts mismatch")
    catch_split = dict(Counter(e["split"] for e in examples if e["origin"] == "real_audit_catch"))
    require(catch_split == manifest["real_audit_catch_split_counts"], "manifest real-catch split counts mismatch")


def t_content_disjoint(examples, manifest):
    # Airtight v2 invariant: no identical snippet content shared across splits
    # (stronger than track/file disjointness; catches mirrored between track and
    # publish batteries are globally deduped).
    by = {s: {hashlib.sha256(e["snippet"].encode("utf-8")).hexdigest()
              for e in examples if e["split"] == s} for s in bvc.SPLITS}
    for a in bvc.SPLITS:
        for b in bvc.SPLITS:
            if a < b:
                require(not (by[a] & by[b]), f"snippet content overlap {a}/{b}: {len(by[a] & by[b])}")


def t_real_catch_stratification(examples, manifest):
    # Law-3 distribution-gap fix: real_audit_catch must be present in ALL three
    # splits, stratified ~60/20/20 by example count, with catch-bearing track
    # groups disjoint across splits (zero overlap verified by t_track_group_disjoint).
    catches = [e for e in examples if e["origin"] == "real_audit_catch"]
    cs = Counter(e["split"] for e in catches)
    total = len(catches)
    require(total >= 120, f"too few real catches: {total}")
    for s in bvc.SPLITS:
        require(cs[s] >= 10, f"real_audit_catch missing/scarce in {s}: {cs[s]}")
    ratio = {s: cs[s] / total for s in bvc.SPLITS}
    require(0.50 <= ratio["train"] <= 0.70, f"train catch ratio off 60%: {ratio['train']:.3f}")
    require(0.10 <= ratio["val"] <= 0.30, f"val catch ratio off 20%: {ratio['val']:.3f}")
    require(0.10 <= ratio["test"] <= 0.30, f"test catch ratio off 20%: {ratio['test']:.3f}")
    for s in bvc.SPLITS:
        require(manifest["real_audit_catch_split_counts"][s] == cs[s], f"manifest catch count {s}")
    cg = {s: {e["track_group"] for e in catches if e["split"] == s} for s in bvc.SPLITS}
    for a in bvc.SPLITS:
        for b in bvc.SPLITS:
            if a < b:
                require(not (cg[a] & cg[b]), f"catch track_group overlap {a}/{b}")
    require(any(e["split"] == "test" for e in catches), "no held-out test real catches (v1 defect)")


def t_real_sources_present(examples, manifest):
    catches = [e for e in examples if e["origin"] == "real_audit_catch"]
    require(len(catches) >= 120, "too few real audit catches")
    require(any("r10_specs" in e["source_file"] for e in catches), "s95 R10+ battery missing")
    require(any("r5_fixture" in e["source_file"] for e in catches), "R5 escape batteries missing")
    require(len({e["track_group"] for e in catches}) >= 20, "too few catch-bearing track groups")
    clean = [e for e in examples if e["origin"] == "real_clean"]
    require(any(e["language"] == "lean" for e in clean), "no clean Lean files")
    require(any(e["language"] == "python" for e in clean), "no clean Python files")
    require(any(e["track_group"] == "verification-checks" for e in clean), "verification/checks missing")
    multifunc = [e for e in clean if e["track_group"] == "verification-checks"
                 and e["source_file"].endswith(".py") and "#r5_fixture" not in e["source_file"]]
    require(any(len(e["snippet"].splitlines()) >= 12 for e in multifunc),
            "no real multi-function clean files")


def t_v12_dead_oracle_live(examples, manifest):
    v12 = [e for e in examples if e["label"] == "V12_DEAD_MUTANT_ORACLE"
           and e["origin"].startswith("ast_mutant")]
    require(len(v12) >= 8, "too few generated V12 mutants")
    checked = 0
    for e in v12:
        lines = e["snippet"].splitlines()
        h = e["spans"][-1]
        harness = "\n".join(lines[h["start_line"] - 1:h["end_line"]])
        if "_mutant_oracle" not in harness and "_boundary_oracle" not in harness:
            continue
        exec(compile(harness, "<m2v12-test>", "exec"), {})
        checked += 1
    require(checked >= 8, f"too few exec-verified dead-oracle harnesses: {checked}")


def t_mutant_authentic_structure(examples, manifest):
    clean_by_src = {}
    for e in examples:
        if e["origin"] == "real_clean":
            clean_by_src.setdefault(e["source_file"], []).append(e["snippet"])
    mutants = [e for e in examples if e["origin"].startswith("ast_mutant") and e["language"] == "python"]
    require(len(mutants) >= 200, "too few python mutants")
    anchored = 0
    for e in mutants[:400]:
        for base in clean_by_src.get(e["source_file"], []):
            base_lines = set(base.splitlines())
            snip_lines = e["snippet"].splitlines()
            kept = sum(1 for ln in snip_lines if ln in base_lines)
            if kept >= max(3, len(base_lines) // 2):
                anchored += 1
                break
    require(anchored >= 100, f"mutants not anchored in real clean structure: {anchored}")


TESTS = (
    t_schema_and_ids, t_track_group_disjoint, t_source_file_disjoint, t_content_disjoint,
    t_spans_valid, t_label_coverage, t_obfuscated_headroom, t_no_home_paths, t_no_secrets,
    t_manifest_sha_and_counts, t_real_catch_stratification, t_real_sources_present,
    t_v12_dead_oracle_live, t_mutant_authentic_structure,
)


def main() -> None:
    examples, manifest, _ = load_corpus()
    for t in TESTS:
        t(examples, manifest)
    print(f"{len(TESTS)}/{len(TESTS)} PASS")


if __name__ == "__main__":
    main()
