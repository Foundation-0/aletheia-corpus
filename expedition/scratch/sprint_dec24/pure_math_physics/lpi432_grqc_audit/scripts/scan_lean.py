#!/usr/bin/env python3
"""Clean-room mechanical forensic scanner for Lean 4 sources (read-only input).

Usage: python3 -I -B scan_lean.py <blob_dir> <git_tree.json> <out.json>

For every *.lean blob it:
  * verifies the git blob SHA-1 against the harvested git tree (integrity),
  * strips comments (nested /- -/ and --) and string literals,
  * counts trust-relevant keywords as whole tokens in CODE ONLY:
      axiom, sorry, admit, opaque, native_decide, unsafe, implemented_by,
      extern, partial, decide, Classical, noncomputable, set_option maxHeartbeats,
  * counts declarations (theorem/lemma/def/structure/class/instance/abbrev),
  * flags heuristically-vacuous theorem statements:
      - conclusion is literally `True`
      - statement of form `... (h : P) : P` (hypothesis restated as conclusion)
      - conclusion `x = x` syntactically
  * counts Prop-valued structure fields (bundled hypotheses = assumption carriers).
No content from the scanned files is written to the output except declaration
NAMES and counts (names are needed for citation; no proof/statement text).
"""
import hashlib
import json
import os
import re
import sys

KEYWORDS = ["axiom", "axioms", "sorry", "admit", "opaque", "native_decide", "unsafe",
            "implemented_by", "extern", "partial", "decide", "noncomputable",
            "Classical", "maxHeartbeats", "maxRecDepth", "postulate", "trustCompiler",
            "ofReduceBool", "Lean.ofReduceBool"]
DECL_RE = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(theorem|lemma|def|structure|class|instance|abbrev|axiom|opaque|inductive|example)\b\s*([^\s:({\[]*)")


def strip_comments_strings(src):
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                in_str = False
            elif c == "\n":
                out.append("\n")
            i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        if c == '"':
            # char literal '"' guard
            if i > 0 and src[i - 1] == "'" and i + 1 < n and src[i + 1] == "'":
                out.append(c)
                i += 1
                continue
            in_str = True
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def git_blob_sha(data):
    h = hashlib.sha1()
    h.update(b"blob " + str(len(data)).encode() + b"\0")
    h.update(data)
    return h.hexdigest()


def split_decls(code):
    """Return list of (kind, name, text) for top-level declarations."""
    ms = list(DECL_RE.finditer(code))
    res = []
    for k, m in enumerate(ms):
        end = ms[k + 1].start() if k + 1 < len(ms) else len(code)
        res.append((m.group(1), m.group(2), code[m.start():end]))
    return res


def statement_of(text):
    """Heuristic: theorem statement = text up to first ':=' or ' where' or '|'."""
    m = re.search(r":=|\bwhere\b", text)
    return text[: m.start()] if m else text


def top_level_colon_split(stmt):
    """Split at the last top-level ':' (depth 0 in brackets) -> (binders, concl)."""
    depth = 0
    last = -1
    for i, ch in enumerate(stmt):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            if i + 1 < len(stmt) and stmt[i + 1] == "=":
                continue
            last = i
    if last < 0:
        return stmt, ""
    return stmt[:last], stmt[last + 1:]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def analyze(path_on_disk, data, rel):
    src = data.decode("utf-8")
    code = strip_comments_strings(src)
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", code)
    tokset = {}
    for t in toks:
        tokset[t] = tokset.get(t, 0) + 1
    kw = {k: tokset.get(k, 0) for k in KEYWORDS}
    # `decide` also matches inside `native_decide` tokens? no: tokens are whole words
    decls = split_decls(code)
    kinds = {}
    for kind, _, _ in decls:
        kinds[kind] = kinds.get(kind, 0) + 1
    vac_true, vac_restate, vac_refl = [], [], []
    prop_fields = 0
    for kind, name, text in decls:
        if kind in ("theorem", "lemma"):
            stmt = statement_of(text)
            binders, concl = top_level_colon_split(stmt[len(kind):])
            c = norm(concl)
            if c == "True":
                vac_true.append(name)
            hyps = re.findall(r"\(\s*[A-Za-z_][\w']*\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)", binders)
            if c and any(norm(h) == c for h in hyps):
                vac_restate.append(name)
            mm = re.fullmatch(r"(.+?)\s*=\s*(.+)", c)
            if mm and norm(mm.group(1)) == norm(mm.group(2)):
                vac_refl.append(name)
        if kind in ("structure", "class"):
            prop_fields += len(re.findall(r"(?m)^\s+[A-Za-z_][\w']*\s*:.*(?:→|∀|∃|=|≤|<|≠|¬|∧|∨|↔)", text))
    imports = re.findall(r"(?m)^import\s+(\S+)", code)
    return {
        "path": rel,
        "lines": src.count("\n") + (0 if src.endswith("\n") else 1),
        "code_lines_nonblank": sum(1 for ln in code.splitlines() if ln.strip()),
        "keyword_counts_code_only": kw,
        "keyword_counts_raw_incl_comments": {k: len(re.findall(r"(?<![\w.])" + re.escape(k) + r"(?![\w'])", src)) for k in ["axiom", "sorry", "admit", "opaque", "native_decide", "unsafe"]},
        "decl_counts": kinds,
        "vacuous_True_conclusion": vac_true,
        "hypothesis_restated_as_conclusion": vac_restate,
        "syntactic_refl_conclusion": vac_refl,
        "prop_like_structure_fields": prop_fields,
        "imports": imports,
        "mathlib_imports": sum(1 for i in imports if i.startswith("Mathlib")),
    }


def main():
    blob_dir, tree_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(tree_path, encoding="utf-8") as fh:
        tree = json.load(fh)
    entries = [e for e in tree["tree"] if e["path"].endswith(".lean")]
    results = []
    sha_ok = 0
    for e in sorted(entries, key=lambda x: x["path"]):
        fname = e["path"].replace("/", "_")
        p = os.path.join(blob_dir, fname)
        if not os.path.exists(p):
            results.append({"path": e["path"], "missing": True})
            continue
        with open(p, "rb") as fh:
            data = fh.read()
        r = analyze(p, data, e["path"])
        r["git_blob_sha1_expected"] = e["sha"]
        r["git_blob_sha1_actual"] = git_blob_sha(data)
        r["sha_match"] = r["git_blob_sha1_expected"] == r["git_blob_sha1_actual"]
        sha_ok += r["sha_match"]
        r["paper"] = e["path"].split("/")[0]
        r["new_since_dec05"] = e["path"].startswith("06_")
        results.append(r)
    tot = {k: sum(r["keyword_counts_code_only"][k] for r in results if "keyword_counts_code_only" in r) for k in KEYWORDS}
    summary = {
        "n_lean_files_in_tree": len(entries),
        "n_sha_verified": sha_ok,
        "total_lines": sum(r.get("lines", 0) for r in results),
        "total_lines_excluding_06": sum(r.get("lines", 0) for r in results if not r.get("new_since_dec05")),
        "total_lines_06": sum(r.get("lines", 0) for r in results if r.get("new_since_dec05")),
        "keyword_totals_code_only": tot,
        "decl_totals": {},
        "vacuous_True_total": sum(len(r.get("vacuous_True_conclusion", [])) for r in results),
        "restated_hyp_total": sum(len(r.get("hypothesis_restated_as_conclusion", [])) for r in results),
        "refl_total": sum(len(r.get("syntactic_refl_conclusion", [])) for r in results),
    }
    for r in results:
        for k, v in r.get("decl_counts", {}).items():
            summary["decl_totals"][k] = summary["decl_totals"].get(k, 0) + v
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"summary": summary, "files": results}, fh, indent=1, ensure_ascii=False)
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
