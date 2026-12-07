#!/usr/bin/env python3
"""Track S254 M5a — pure-stdlib Lean 4 goal-difficulty & tactic-family corpus builder.

Mines verified theorem/lemma declarations from expedition track-* Lean suites and
publish/ evidence copies (content-deduplicated), strips proof bodies BEFORE feature
extraction (strict R5 anti-leakage), labels proof_tier / tactic_family / proof_lines
from the stripped body only, and emits a strictly track/file-grouped 65/15/20 split.
CPU-only, zero model weights, deterministic bit-identical rebuilds, zero raw home paths.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import re
import sys
from pathlib import Path

SCHEMA_VERSION = "aletheia.m5.lean_triage_corpus.v1"
STAGE_LABEL = "M5a"
BUILD_DATE = "2026-12-01"
SEED = "m5-lean-triage-2026-12-01"
SPLIT_FRACS = {"train": 0.65, "val": 0.15, "test": 0.20}
TIERS = ("TIER_TRIVIAL_1LINE", "TIER_MEDIUM_MULTI", "TIER_HARD_STRUCTURAL")
FAMILIES = (
    "TF_DECIDE_RFL",
    "TF_OMEGA_ARITH",
    "TF_SIMP_RW",
    "TF_EXACT_APPLY",
    "TF_INDUCTION_CASES",
    "TF_TERM_OR_OTHER",
)
SKIP_DIRS = {".lake", "lake-packages", ".git", "node_modules", "__pycache__", ".qwen"}
EXPORT_REL = "~/hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl"

_DECL_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)[ \t]+)*"
    r"(theorem|lemma)[ \t]+([A-Za-z_][A-Za-z_0-9'.]*)"
)
_NS_RE = re.compile(r"^[ \t]*namespace[ \t]+([A-Za-z_][A-Za-z_0-9'.]*)")
_SECTION_RE = re.compile(r"^[ \t]*section\b")
_END_RE = re.compile(r"^[ \t]*end(?:[ \t]+[A-Za-z_][A-Za-z_0-9'.]*)?[ \t]*$")
_IMPORT_RE = re.compile(r"^[ \t]*import[ \t]+([A-Za-z_][A-Za-z_0-9'.]*)", re.MULTILINE)
_SORRY_RE = re.compile(r"\b(?:sorry|sorryAx|admit)\b")
_STRUCT_RE = re.compile(r"\b(?:induction|cases|rcases|obtain|calc|match|suffices)\b")
_FAM_RES = (
    ("TF_INDUCTION_CASES", re.compile(r"\b(?:induction|cases|rcases|obtain|calc|match)\b")),
    ("TF_OMEGA_ARITH", re.compile(r"\b(?:omega|linarith|nlinarith|norm_num|ring|ring_nf|norm_cast|positivity|arith)\b")),
    ("TF_SIMP_RW", re.compile(r"\b(?:simp|simp_rw|rw|rewrite|simpa)\b")),
    ("TF_EXACT_APPLY", re.compile(r"\b(?:exact|apply|assumption|refine|constructor|use)\b")),
    ("TF_DECIDE_RFL", re.compile(r"\b(?:rfl|decide|native_decide|trivial)\b")),
)
_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|[0-9]+|[^\sA-Za-z0-9_]")
_BINDER_RE = re.compile(r"[(\[{][^()\[\]{}]*:[^()\[\]{}]*[)\]}]")
_HYP_RE = re.compile(r"\(\s*([a-z_][A-Za-z_0-9']*)\s*:")
_TYPE_FLAGS = ("Fin", "Nat", "Int", "Rat", "Prop", "Real")


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_comments(src: str) -> str:
    """Mask Lean nested block comments, line comments, and string/char literals.

    Preserves newlines and column layout so indentation-based parsing stays valid.
    """
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\":
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip(" \t"))


def _split_goal_proof(block: str) -> tuple[str, str, str] | None:
    """Return (goal_signature, proof_body, style) with the proof strictly stripped.

    The split point is whichever comes FIRST: the first depth-0 ':=' or the first
    '|' equation line — a nested 'have :=' inside an equation proof must never be
    mistaken for the declaration's own assignment (R5 anti-leakage).
    """
    depth = 0
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    closers = set(pairs.values())
    assign_idx = -1
    for idx, ch in enumerate(block):
        if ch in pairs:
            depth += 1
        elif ch in closers:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and block.startswith(":=", idx):
            assign_idx = idx
            break
    lines = block.split("\n")
    eq_idx = -1
    pos = 0
    for line in lines:
        if line.lstrip().startswith("|"):
            eq_idx = pos
            break
        pos += len(line) + 1
    if eq_idx >= 0 and (assign_idx < 0 or eq_idx < assign_idx):
        cut = block[:eq_idx].rstrip("\n")
        goal = cut.strip()
        proof = block[eq_idx:].strip()
        if goal:
            return goal, proof, "equations"
        return None
    if assign_idx >= 0:
        return block[:assign_idx].strip(), block[assign_idx + 2 :].strip(), "assign"
    return None


def _strip_signature_proofs(goal: str) -> str:
    """Remove proof content embedded in the goal signature (R5).

    Two forms survive the depth-0 ':=' cut: binder defaults '(h : p := by ...)'
    and proof-term groups '(by ...)' / '\u27e8by ...\u27e9' (e.g. xs[i]'(by ...)).
    Both are proofs, never goal text, so they are stripped before features.
    """
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    closers = set(pairs.values())
    out: list[str] = []
    depth = 0
    i, n = 0, len(goal)
    while i < n:
        ch = goal[i]
        if ch in pairs:
            j = i + 1
            nested = 0
            while j < n:
                c = goal[j]
                if c in pairs:
                    nested += 1
                elif c in closers:
                    if nested == 0:
                        break
                    nested -= 1
                j += 1
            if re.match(r"by\b", goal[i + 1 : j].lstrip()):
                i = j + 1
                continue
            depth += 1
            out.append(ch)
            i += 1
        elif ch in closers:
            depth = max(0, depth - 1)
            out.append(ch)
            i += 1
        elif ch == ":" and depth > 0 and goal.startswith(":=", i):
            while out and out[-1] in " \t":
                out.pop()
            j = i + 2
            nested = 0
            while j < n:
                c = goal[j]
                if c in pairs:
                    nested += 1
                elif c in closers:
                    if nested == 0:
                        break
                    nested -= 1
                j += 1
            i = j
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _proof_lines(proof: str, style: str) -> int:
    lines = [ln for ln in proof.split("\n") if ln.strip()]
    if style == "assign" and lines and lines[0].strip() == "by":
        lines = lines[1:]
    return max(1, len(lines))


def _classify(proof: str, style: str, n_lines: int) -> tuple[str, str]:
    structural = style == "equations" or _STRUCT_RE.search(proof) is not None
    if structural or n_lines >= 7:
        tier = "TIER_HARD_STRUCTURAL"
    elif n_lines <= 1:
        tier = "TIER_TRIVIAL_1LINE"
    else:
        tier = "TIER_MEDIUM_MULTI"
    if style == "equations":
        family = "TF_INDUCTION_CASES"
    else:
        family = "TF_TERM_OR_OTHER"
        for fam, pat in _FAM_RES:
            if pat.search(proof) is not None:
                family = fam
                break
    return tier, family


def goal_features(goal: str) -> dict:
    norm = " ".join(goal.split())
    sig = norm
    last_colon = sig.rfind(":")
    if last_colon > 0:
        sig = sig[:last_colon]
    feats = {
        "n_forall": norm.count("\u2200") + len(re.findall(r"\bforall\b", norm)),
        "n_exists": norm.count("\u2203") + len(re.findall(r"\bexists\b", norm)),
        "n_binders": len(_BINDER_RE.findall(sig)),
        "n_hypotheses": len(_HYP_RE.findall(sig)),
        "n_arrow": norm.count("\u2192") + norm.count("->"),
        "n_arith": sum(norm.count(c) for c in "+*≤<≥>/") + len(re.findall(r"(?<![\w])-(?![\w])", norm)),
        "n_eq": len(re.findall(r"=(?![=>])", norm)),
        "goal_char_len": len(norm),
        "goal_token_len": len(_TOKEN_RE.findall(norm)),
    }
    for t in _TYPE_FLAGS:
        feats["has_" + t.lower()] = re.search(r"\b" + t + r"\b", norm) is not None
    return feats


def parse_file(cleaned: str) -> list[dict]:
    """Parse all theorem/lemma declarations; goal signature only, proof stripped."""
    lines = cleaned.split("\n")
    ns_stack: list[str | None] = []
    decls: list[dict] = []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        m_ns = _NS_RE.match(line)
        if m_ns is not None:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        if _SECTION_RE.match(line) is not None:
            ns_stack.append(None)
            i += 1
            continue
        if _END_RE.match(line) is not None and ns_stack:
            ns_stack.pop()
            i += 1
            continue
        m = _DECL_RE.match(line)
        if m is None:
            i += 1
            continue
        start_indent = _indent(line)
        j = i + 1
        while j < n:
            nxt = lines[j]
            if nxt.strip() and _indent(nxt) <= start_indent:
                break
            j += 1
        block = "\n".join(lines[i:j])
        split = _split_goal_proof(block)
        if split is not None:
            goal, proof, style = split
            goal_norm = " ".join(_strip_signature_proofs(goal).split())
            n_lines = _proof_lines(proof, style)
            tier, family = _classify(proof, style, n_lines)
            name = m.group(2)
            full_name = ".".join([s for s in ns_stack if s] + [name])
            decls.append(
                {
                    "decl_idx": len(decls),
                    "theorem_name": name,
                    "full_name": full_name,
                    "goal_text": goal_norm,
                    "proof_sha256": hashlib.sha256(proof.encode("utf-8")).hexdigest(),
                    "proof_style": style,
                    "proof_lines": n_lines,
                    "proof_lines_log1p": round(math.log1p(n_lines), 9),
                    "proof_tier": tier,
                    "tactic_family": family,
                    "features": goal_features(goal_norm),
                }
            )
        i = j
    return decls


def _track_of(rel_parts: tuple[str, ...]) -> tuple[str, str, str]:
    for k, part in enumerate(rel_parts):
        if part.startswith("track-"):
            return part, "/".join(rel_parts[k + 1 :]), "track" if k == 0 else "publish"
    if rel_parts[0] == "publish" and len(rel_parts) > 1:
        return "publish::" + rel_parts[1], "/".join(rel_parts[2:]), "publish"
    return "misc", "/".join(rel_parts), "misc"


def collect_sources(root: Path) -> tuple[list[dict], dict]:
    stats = {
        "files_scanned": 0,
        "files_duplicate_skipped": 0,
        "files_sorry_admit_skipped": 0,
        "files_kept": 0,
    }
    paths: list[Path] = []
    for base in ("track-*", "publish"):
        for p in root.glob(base):
            if p.is_dir():
                paths.extend(p.rglob("*.lean"))
    paths = [p for p in paths if not (set(p.relative_to(root).parts) & SKIP_DIRS)]
    paths.sort(key=lambda p: (0 if p.relative_to(root).parts[0].startswith("track-") else 1, str(p)))
    seen_sha: set[str] = set()
    kept: list[dict] = []
    for p in paths:
        stats["files_scanned"] += 1
        raw = p.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if sha in seen_sha:
            stats["files_duplicate_skipped"] += 1
            continue
        seen_sha.add(sha)
        cleaned = strip_comments(raw.decode("utf-8", errors="replace"))
        if _SORRY_RE.search(cleaned) is not None:
            stats["files_sorry_admit_skipped"] += 1
            continue
        rel_parts = p.relative_to(root).parts
        track_group, relpath, source = _track_of(rel_parts)
        imports = _IMPORT_RE.findall(cleaned)
        roots = {imp.split(".")[0] for imp in imports}
        kept.append(
            {
                "track_group": track_group,
                "file": relpath,
                "source": source,
                "content_sha256": sha,
                "cleaned": cleaned,
                "imports_mathlib": "Mathlib" in roots,
                "pure_init": roots <= {"Init", "Std", "Lean"},
            }
        )
    stats["files_kept"] = len(kept)
    return kept, stats


def _s95_pass_set(root: Path) -> tuple[set[str], int]:
    p = root / "track-s95-aletheia-specialist-foundry" / "rtx3080_s95_foundry_results.json"
    if not p.is_file():
        return set(), 0
    data = json.loads(p.read_text(encoding="utf-8"))
    passed: set[str] = set()
    prover = data.get("specialists", {}).get("aletheia_prover_0_5b", {})
    arms = list(prover.get("arms", {}).values())
    for arm in arms:
        passed.update(arm.get("tactics_eval", {}).get("passed_theorems", []))
    passed.update(prover.get("base_tactics_eval", {}).get("passed_theorems", []))
    n_eval = 0
    for arm in arms:
        n_eval = max(n_eval, int(arm.get("tactics_eval", {}).get("total", 0)))
    return passed, n_eval


def _macro_f1(pairs: list[tuple[str, str]], labels: tuple[str, ...]) -> dict:
    per_class = {}
    for cls in labels:
        tp = sum(1 for t, p in pairs if t == cls and p == cls)
        fp = sum(1 for t, p in pairs if t != cls and p == cls)
        fn = sum(1 for t, p in pairs if t == cls and p != cls)
        denom = 2 * tp + fp + fn
        per_class[cls] = {
            "support": tp + fn,
            "f1": round(2 * tp / denom, 6) if denom else 0.0,
        }
    macro = round(sum(v["f1"] for v in per_class.values()) / len(labels), 6)
    acc = round(sum(1 for t, p in pairs if t == p) / len(pairs), 6) if pairs else 0.0
    return {"macro_f1": macro, "accuracy": acc, "per_class": per_class}


def _b0_length_heur(rows: list[dict]) -> dict:
    """Goal-length/symbol null: tier terciles fit on TRAIN only; fixed symbol rules."""
    train = [r for r in rows if r["split"] == "train"]
    test = [r for r in rows if r["split"] == "test"]
    lens = sorted(r["features"]["goal_char_len"] for r in train)
    _require(len(lens) > 2, "B0 needs >2 train rows")
    q33 = lens[int(0.33 * (len(lens) - 1))]
    q66 = lens[int(0.66 * (len(lens) - 1))]
    median = lens[len(lens) // 2]

    def tier_pred(f: dict) -> str:
        if f["goal_char_len"] <= q33:
            return "TIER_TRIVIAL_1LINE"
        if f["goal_char_len"] <= q66:
            return "TIER_MEDIUM_MULTI"
        return "TIER_HARD_STRUCTURAL"

    def fam_pred(f: dict) -> str:
        if f["n_arith"] > 0:
            return "TF_OMEGA_ARITH"
        if f["n_forall"] + f["n_exists"] > 0:
            return "TF_INDUCTION_CASES"
        if f["n_eq"] > 0:
            return "TF_DECIDE_RFL" if f["goal_char_len"] <= median else "TF_SIMP_RW"
        return "TF_TERM_OR_OTHER"

    return {
        "name": "B0_length_heur",
        "fit_split": "train",
        "eval_split": "test",
        "test_n": len(test),
        "tier_thresholds_char_len": {"q33": q33, "q66": q66},
        "family_rule": "arith>0->OMEGA; quantifier>0->INDUCTION; eq&len<=median->DECIDE_RFL; eq->SIMP_RW; else OTHER",
        "family_median_char_len": median,
        "proof_tier": _macro_f1([(r["proof_tier"], tier_pred(r["features"])) for r in test], TIERS),
        "tactic_family": _macro_f1([(r["tactic_family"], fam_pred(r["features"])) for r in test], FAMILIES),
    }


def build_corpus(root: Path) -> tuple[list[dict], dict]:
    kept, stats = collect_sources(root)
    pass_set, s95_eval_n = _s95_pass_set(root)
    rows: list[dict] = []
    seen_thm: set[str] = set()
    n_unparsed = 0
    n_thm_dup = 0
    n_s95_matched = 0
    for rec in kept:
        decls = parse_file(rec["cleaned"])
        n_unparsed += rec["cleaned"].count("theorem") + rec["cleaned"].count("lemma") - len(decls)
        for d in decls:
            key = hashlib.sha256((d["goal_text"] + "\x00" + d["proof_sha256"]).encode("utf-8")).hexdigest()
            if key in seen_thm:
                n_thm_dup += 1
                continue
            seen_thm.add(key)
            matched = d["full_name"] in pass_set
            if matched:
                n_s95_matched += 1
            rid = hashlib.sha256(
                (
                    rec["track_group"] + "::" + rec["file"] + "::" + d["theorem_name"]
                    + "::" + str(d["decl_idx"]) + "::" + rec["content_sha256"]
                ).encode("utf-8")
            ).hexdigest()[:16]
            rows.append(
                {
                    "id": "m5-" + rid,
                    "track_group": rec["track_group"],
                    "file": rec["file"],
                    "source": rec["source"],
                    "theorem_name": d["theorem_name"],
                    "full_name": d["full_name"],
                    "goal_text": d["goal_text"],
                    "proof_tier": d["proof_tier"],
                    "tactic_family": d["tactic_family"],
                    "proof_lines": d["proof_lines"],
                    "proof_lines_log1p": d["proof_lines_log1p"],
                    "proof_style": d["proof_style"],
                    "features": d["features"],
                    "pure_init": rec["pure_init"],
                    "imports_mathlib": rec["imports_mathlib"],
                    "s95_prover_pass": True if matched else None,
                }
            )
    rows.sort(key=lambda r: (r["track_group"], r["file"], r["theorem_name"], r["id"]))
    _require(len(rows) >= 30, f"corpus too small: {len(rows)}")
    groups = sorted({r["track_group"] for r in rows})
    order = sorted(groups, key=lambda g: hashlib.sha256((SEED + "::" + g).encode("utf-8")).hexdigest())
    quota = {s: SPLIT_FRACS[s] * len(rows) for s in SPLIT_FRACS}
    counts = {s: 0 for s in SPLIT_FRACS}
    assign: dict[str, str] = {}
    for g in order:
        g_n = sum(1 for r in rows if r["track_group"] == g)
        split = max(("train", "val", "test"), key=lambda s: (quota[s] - counts[s]) / quota[s])
        assign[g] = split
        counts[split] += g_n
    for s in ("train", "val", "test"):
        _require(counts[s] > 0, f"empty split {s}")
    for r in rows:
        r["split"] = assign[r["track_group"]]
    b0 = _b0_length_heur(rows)
    corpus_bytes = serialize_rows(rows).encode("utf-8")
    tier_counts = {t: sum(1 for r in rows if r["proof_tier"] == t) for t in TIERS}
    fam_counts = {f: sum(1 for r in rows if r["tactic_family"] == f) for f in FAMILIES}
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "stage_label": STAGE_LABEL,
        "build_date": BUILD_DATE,
        "seed": SEED,
        "n_theorems": len(rows),
        "n_files": len({(r["track_group"], r["file"]) for r in rows}),
        "n_track_groups": len(groups),
        "split_policy": "track-group greedy largest-relative-deficit, sha256(seed::group) order, 65/15/20 targets",
        "split_counts": {s: counts[s] for s in ("train", "val", "test")},
        "split_track_groups": {s: sorted(g for g in groups if assign[g] == s) for s in ("train", "val", "test")},
        "proof_tier_counts": tier_counts,
        "tactic_family_counts": fam_counts,
        "proof_lines_log1p_range": [
            min(r["proof_lines_log1p"] for r in rows),
            max(r["proof_lines_log1p"] for r in rows),
        ],
        "labeling_policy": {
            "proof_tier": "HARD if equation-style or structural tactic (induction/cases/rcases/obtain/calc/match/suffices) or >=7 proof lines; TRIVIAL if 1 line; else MEDIUM (2-6)",
            "tactic_family": "priority scan INDUCTION_CASES > OMEGA_ARITH > SIMP_RW > EXACT_APPLY > DECIDE_RFL > TERM_OR_OTHER; equation-style forces INDUCTION_CASES",
            "proof_lines": "non-empty comment-stripped proof lines (bare 'by' header line dropped); log1p target rounded 1e-9",
            "anti_leakage": "goal_text cut at first depth-0 ':=' (or first '|' equation line) BEFORE feature extraction; depth>0 binder-default proofs ':= ...' and '(by ...)' proof-term groups stripped from the signature; proof body never exported",
        },
        "feature_keys": sorted(rows[0]["features"].keys()),
        "source_stats": stats,
        "theorem_duplicates_skipped": n_thm_dup,
        "unparsed_declaration_mentions": max(0, n_unparsed),
        "s95_prover_eval": {"eval_tasks_n": s95_eval_n, "passed_union_n": len(pass_set), "corpus_matched_n": n_s95_matched},
        "pure_init_theorems": sum(1 for r in rows if r["pure_init"]),
        "b0_length_heur": b0,
        "corpus_sha256": hashlib.sha256(corpus_bytes).hexdigest(),
        "export_path": EXPORT_REL,
        "weights_loaded": 0,
    }
    return rows, manifest


def serialize_rows(rows: list[dict]) -> str:
    return "".join(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n" for r in rows)


def serialize_manifest(manifest: dict) -> str:
    return json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def default_root() -> Path:
    return Path(os.environ.get("HOME", str(Path.home()))) / "Projects" / "expedition"


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    verify_only = "--verify-only" in args
    root = default_root()
    rows, manifest = build_corpus(root)
    corpus_text = serialize_rows(rows)
    manifest_text = serialize_manifest(manifest)
    out_corpus = Path(os.environ.get("HOME", str(Path.home()))) / "hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl"
    out_manifest = root / "track-s254-aletheia-micromodels/m5_lean_triage/dataset_manifest.json"
    if verify_only:
        ok = True
        for path, text in ((out_corpus, corpus_text), (out_manifest, manifest_text)):
            if not path.is_file():
                print(f"MISSING {path.name}")
                ok = False
                continue
            disk = path.read_text(encoding="utf-8")
            same = hashlib.sha256(disk.encode("utf-8")).hexdigest() == hashlib.sha256(text.encode("utf-8")).hexdigest()
            print(f"{'MATCH' if same else 'MISMATCH'} {path.name}")
            ok = ok and same
        return 0 if ok else 1
    out_corpus.parent.mkdir(parents=True, exist_ok=True)
    out_corpus.write_text(corpus_text, encoding="utf-8")
    out_manifest.parent.mkdir(parents=True, exist_ok=True)
    out_manifest.write_text(manifest_text, encoding="utf-8")
    b0 = manifest["b0_length_heur"]
    print(
        json.dumps(
            {
                "n_theorems": manifest["n_theorems"],
                "n_files": manifest["n_files"],
                "n_track_groups": manifest["n_track_groups"],
                "split_counts": manifest["split_counts"],
                "tier_counts": manifest["proof_tier_counts"],
                "family_counts": manifest["tactic_family_counts"],
                "b0_tier_macro_f1": b0["proof_tier"]["macro_f1"],
                "b0_family_macro_f1": b0["tactic_family"]["macro_f1"],
                "corpus_sha256": manifest["corpus_sha256"],
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
