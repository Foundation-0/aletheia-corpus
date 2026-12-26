#!/usr/bin/env python3
"""Read-only mechanical & hygiene audit of staged Foundation-0/f0#90 snapshot."""
import ast
import collections
import json
import os
import re
from pathlib import Path

SNAP = Path(os.environ["HOME"]) / ".cache/aletheia-snaps/f0_pr90_audit"
STUDY = SNAP / "studies/popper-machine"
CORPUS = STUDY / "corpus"
RESULTS = STUDY / "results"


def load_json_no_dups(path: Path):
    dups = []

    def hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                dups.append(k)
            d[k] = v
        return d

    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=hook)
    return data, dups


def load_jsonl_no_dups(path: Path):
    rows = []
    dups = []

    def hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                dups.append(k)
            d[k] = v
        return d

    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.strip():
            rows.append(json.loads(line, object_pairs_hook=hook))
    return rows, dups


def main():
    out = {}

    # 1. File inventory & basic hygiene (symlinks, CRLF, trailing checks)
    all_files = sorted(p for p in SNAP.rglob("*") if p.is_file() or p.is_symlink())
    symlinks = [str(p.relative_to(SNAP)) for p in all_files if p.is_symlink()]
    crlf_files = []
    for p in all_files:
        raw = p.read_bytes()
        if b"\r\n" in raw:
            crlf_files.append(str(p.relative_to(SNAP)))
    out["file_count"] = len(all_files)
    out["symlinks"] = symlinks
    out["crlf_files"] = crlf_files

    # 2. JSON / JSONL load & duplicate key check
    report, rep_dups = load_json_no_dups(RESULTS / "popper_report.json")
    ext_llm, ext_dups = load_json_no_dups(CORPUS / "external_llm_conjectures.json")
    survivors_data, surv_dups = load_json_no_dups(RESULTS / "survivors_queue.json")
    corpus, corp_dups = load_jsonl_no_dups(CORPUS / "conjectures_corpus.jsonl")
    witnesses, wit_dups = load_jsonl_no_dups(RESULTS / "falsification_witnesses.jsonl")

    out["json_dup_keys"] = {
        "popper_report.json": rep_dups,
        "external_llm_conjectures.json": ext_dups,
        "survivors_queue.json": surv_dups,
        "conjectures_corpus.jsonl": corp_dups,
        "falsification_witnesses.jsonl": wit_dups,
    }

    # 3. Corpus counts & uniqueness
    id_key = "id" if (corpus and "id" in corpus[0]) else "cid"
    cids = [r[id_key] for r in corpus]
    unique_cids = set(cids)
    spec_keys = [(r["domain"], r["lhs_expr"], r["op"], r["rhs_expr"]) for r in corpus]
    spec_counter = collections.Counter(spec_keys)
    dup_specs = {str(k): v for k, v in spec_counter.items() if v > 1}
    dup_spec_details = []
    if dup_specs:
        by_spec = collections.defaultdict(list)
        for r in corpus:
            by_spec[(r["domain"], r["lhs_expr"], r["op"], r["rhs_expr"])].append(
                (r[id_key], r.get("source"), r.get("is_known_trap"), r.get("trap"))
            )
        for k, vals in by_spec.items():
            if len(vals) > 1:
                dup_spec_details.append({"spec": k, "entries": vals})

    by_source = collections.Counter(r.get("source") for r in corpus)
    by_family = collections.Counter(r.get("family") for r in corpus)
    by_domain = collections.Counter(r.get("domain") for r in corpus)
    traps = [r for r in corpus if r.get("is_known_trap") or r.get("source") == "trap" or r.get("source") == "adversarial_trap"]

    out["corpus"] = {
        "id_key": id_key,
        "sample_keys": sorted(corpus[0].keys()) if corpus else [],
        "total_rows": len(corpus),
        "unique_cids": len(unique_cids),
        "unique_specs": len(spec_counter),
        "dup_spec_count": len(dup_specs),
        "dup_spec_details": dup_spec_details[:20],
        "by_source": dict(by_source),
        "by_family": dict(by_family),
        "by_domain": dict(by_domain),
        "trap_count": len(traps),
        "domain_count": len(by_domain),
    }

    # 4. Witnesses cross-check
    w_id_key = "id" if (witnesses and "id" in witnesses[0]) else "cid"
    wit_by_cid = {w[w_id_key]: w for w in witnesses}
    wit_cids = [w[w_id_key] for w in witnesses]
    wit_in_corpus = sum(1 for cid in wit_cids if cid in unique_cids)
    traps_killed = sum(1 for t in traps if t[id_key] in wit_by_cid)
    c11_verdict_dist = collections.Counter(w.get("c11_parity", w.get("reason")) for w in witnesses)
    overflow_wits = [w[w_id_key] for w in witnesses if w.get("c11_overflow") or w.get("overflow")]

    # External LLM cross-check
    ext_in_corpus = [r for r in corpus if "external" in str(r.get("source", ""))]
    ext_killed = [r for r in ext_in_corpus if r[id_key] in wit_by_cid]
    ext_hc = [r for r in ext_in_corpus if float(r.get("confidence", 0.0) or 0.0) >= 0.80]
    ext_hc_killed = [r for r in ext_hc if r[id_key] in wit_by_cid]
    ext_json_list = ext_llm["conjectures"] if isinstance(ext_llm, dict) and "conjectures" in ext_llm else ext_llm
    ext_json_len = len(ext_json_list) if isinstance(ext_json_list, list) else -1
    ext_models = sorted({
        str(r.get("model", r.get("provider", r.get("source_model", r.get("generator", "")))))
        for r in (ext_json_list if isinstance(ext_json_list, list) else [])
        if isinstance(r, dict)
    })
    ext_keys = sorted({
        k
        for r in (ext_json_list if isinstance(ext_json_list, list) else [])
        if isinstance(r, dict)
        for k in r.keys()
    })

    out["witnesses"] = {
        "id_key": w_id_key,
        "sample_keys": sorted(witnesses[0].keys()) if witnesses else [],
        "total_rows": len(witnesses),
        "unique_cids": len(wit_by_cid),
        "all_in_corpus": wit_in_corpus == len(witnesses),
        "traps_killed": traps_killed,
        "traps_total": len(traps),
        "c11_parity_or_reason_dist": dict(c11_verdict_dist),
        "overflow_wits": overflow_wits[:10],
        "ext_json_len": ext_json_len,
        "ext_json_keys": ext_keys,
        "ext_json_models": ext_models,
        "ext_in_corpus": len(ext_in_corpus),
        "ext_killed": len(ext_killed),
        "ext_hc_total": len(ext_hc),
        "ext_hc_killed": len(ext_hc_killed),
    }

    # 5. Survivors cross-check
    surv_list = survivors_data["survivors"] if isinstance(survivors_data, dict) and "survivors" in survivors_data else survivors_data
    s_id_key = "id" if (surv_list and "id" in surv_list[0]) else "cid"
    surv_cids = {s[s_id_key] for s in surv_list}
    overlap_wit_surv = set(wit_by_cid.keys()) & surv_cids
    missing_from_partition = unique_cids - (set(wit_by_cid.keys()) | surv_cids)
    extra_outside_corpus = (set(wit_by_cid.keys()) | surv_cids) - unique_cids
    epistemic_tags = collections.Counter(s.get("epistemic_status", s.get("status")) for s in surv_list)
    novelty_tags = collections.Counter(s.get("novelty_tier", s.get("novelty")) for s in surv_list)
    pareto_rows = [s for s in surv_list if s.get("pareto_sharp") or s.get("is_pareto_sharp")]
    pareto_by_family = collections.Counter(s.get("family") for s in pareto_rows)
    pareto_in_report = report.get("pareto_sharp_by_family") or report.get("pareto_by_family") or report.get("pareto_sharp")

    out["survivors"] = {
        "id_key": s_id_key,
        "sample_keys": sorted(surv_list[0].keys()) if surv_list else [],
        "total_rows": len(surv_list),
        "unique_cids": len(surv_cids),
        "partition_sum": len(wit_by_cid) + len(surv_cids),
        "overlap_wit_surv": len(overlap_wit_surv),
        "missing_from_partition": len(missing_from_partition),
        "extra_outside_corpus": len(extra_outside_corpus),
        "epistemic_tags": dict(epistemic_tags),
        "novelty_tags": dict(novelty_tags),
        "pareto_count": len(pareto_rows),
        "pareto_by_family": dict(pareto_by_family),
        "report_pareto_field": pareto_in_report,
    }

    # Check specific README worked examples & external_llm_a_054
    README_CIDS = [
        "external_llm_a_050",
        "external_llm_b_053",
        "external_llm_a_054",
        "external_llm_a_060",
        "external_llm_a_042",
        "external_llm_a_068",
    ]
    corpus_by_cid = {r[id_key]: r for r in corpus}
    readme_check = {}
    for cid in README_CIDS:
        c = corpus_by_cid.get(cid, {})
        w = wit_by_cid.get(cid, {})
        readme_check[cid] = {
            "domain": c.get("domain"),
            "expr": f"{c.get('lhs_expr')} {c.get('op')} {c.get('rhs_expr')}",
            "confidence": c.get("confidence"),
            "wit_lhs": w.get("lhs_val"),
            "wit_rhs": w.get("rhs_val"),
            "wit_params": w.get("witness_raw", w.get("witness")),
        }
    out["readme_worked_examples"] = readme_check

    # 6. AST safety check across all Python files
    py_files = sorted(SNAP.rglob("*.py"))
    ast_report = {}
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(pf))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        bad_calls = []
        float_nodes = []
        for n in ast.walk(tree):
            if isinstance(n, ast.Call):
                fn = n.func
                name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
                if name in {"eval", "exec", "compile", "__import__", "float"}:
                    bad_calls.append((name, n.lineno))
            elif isinstance(n, ast.Constant) and isinstance(n.value, float):
                float_nodes.append((n.value, n.lineno))
        ast_report[str(pf.relative_to(SNAP))] = {
            "bare_asserts": asserts,
            "sensitive_calls": bad_calls,
            "float_literals": float_nodes[:30],
            "float_literal_count": len(float_nodes),
        }
    out["ast_audit"] = ast_report

    # 7. Public-repo hygiene scan across all 16 files
    patterns = {
        "home_or_users_path": re.compile(r"(/home/[A-Za-z0-9_.-]+|/Users/[A-Za-z0-9_.-]+|C:\\\\Users\\\\[A-Za-z0-9_.-]+)"),
        "internal_ids": re.compile(r"\b(EXP-Q\d+|LPI-\d+|SOP-\d+|VIBE-[A-Z0-9]+|Track\s+S\d+|CS-\d+|KG-\d+|AUDIT-\d+|S\d{3}[-_]|#45\d\d)\b"),
        "secret_tokens": re.compile(r"(sk-[A-Za-z0-9]{16,}|ghp_[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|AIza[0-9A-Za-z_-]{30,}|BEGIN [A-Z ]*PRIVATE KEY)"),
        "vendor_or_model_names": re.compile(
            r"\b(openai|anthropic|claude|gpt-[3456]|gemini|mistral|qwen|deepseek|llama|devin|codex|cursor|copilot|grok|sonnet|opus|haiku|vibe|hermes|opencode|commandcode|aletheia|siliquant|holosphere|kaizen|moonshot|kimi|glm-\d|minimax|nemotron)\b",
            re.IGNORECASE,
        ),
    }
    hygiene = {k: [] for k in patterns}
    for p in all_files:
        rel = str(p.relative_to(SNAP))
        text = p.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            for pname, pat in patterns.items():
                for m in pat.finditer(line):
                    hygiene[pname].append({
                        "file": rel,
                        "line": lineno,
                        "match": m.group(0),
                        "snippet": line.strip()[:140],
                    })
    out["hygiene_counts"] = {k: len(v) for k, v in hygiene.items()}
    out["hygiene_hits"] = {k: v[:40] for k, v in hygiene.items()}

    # 8. Check popper_report.json top-level summary fields vs computed
    out["report_summary_snapshot"] = {
        k: v
        for k, v in report.items()
        if not isinstance(v, (list, dict)) or len(str(v)) < 400
    }

    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
