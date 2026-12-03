"""Stage-4 Pillar A: Clean & Live-Verify Stage-3 Base Corpus (100% Standalone Lean 4.36.0).

Filters & repairs prior Stage-3 rows (`base_standalone_verified_tasks.jsonl`, `teacher_t2_t4_sft.jsonl`,
and broken-fragment rows in `base_corpus_6k.jsonl` matched against public local `Foundation-0` /
`Moissanite-Labs` Pure-Init `.lean` files) so that 100.0% of kept rows:
  1. Have clean, non-fragment, standalone-compiling `prelude_code` (`_is_clean_lean_context == True`),
  2. Compile live on Lean 4.36.0 (`RC=0`), `0` Mathlib imports, `0` `sorry`/`admit`/`axiom`,
     `#print axioms` strictly inside `{"propext", "Quot.sound"}`, and `P385` zero-escape PASS,
  3. Have `0` exact match, `0` alpha-normalized AST match, and `0` 13-gram overlap vs the 120
     unseen eval theorems (`fp=5cf85359603e9b0c...`),
  4. Fit cleanly within `<= 2048` estimated tokens in `rstation_p40_v2` chat format.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.anti_goodhart_gate import audit_pure_init_zero_escape
from wc_spec.data.ground0_rlvr_tasks import _close_scopes_and_open, _infer_rlvr_tier
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    extract_ngrams,
    normalize_lean_ast,
    parse_theorem_signature,
    strip_lean_comments_and_strings,
    tokenize_lean,
)
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt
from wc_spec.lean_prompts import build_rstation_lean_messages
from wc_spec.stage3_data import _is_clean_lean_context, build_rstation_assistant_target_v2

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(structure|inductive|abbrev|def|theorem|lemma|instance|class|namespace|section|end|open|variable|universe)\b"
)
_DECL_NAME_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(?:structure|inductive|abbrev|def|theorem|lemma|class)\s+([A-Za-z_][A-Za-z0-9_.']*)"
)
_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")


def estimate_tokens(text: str) -> int:
    """Conservative BPE token upper-bound estimator (chars/2.8 vs Lean lexer tokens)."""
    if not text:
        return 0
    return max(int(len(text) / 2.8) + 1, len(re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]", text)))


def _discover_public_file_index() -> dict[tuple[str, str], Path]:
    """Index strictly public `Foundation-0` & `Moissanite-Labs` local `.lean` files (ZERO private repos)."""
    projects = HOME / "Projects"
    pub = projects / "expedition" / "publish"
    repo_roots: dict[str, list[Path]] = {
        "Foundation-0/continuum": [pub / f"continuum-wave-{w}" for w in ("a", "b1", "b2", "c1", "c2", "c4", "c5")],
        "Foundation-0/math0": [pub / "math0-wave-a", projects / "math0"],
        "Foundation-0/aletheia": [pub / "aletheia-s168-velocity-engine", pub / "aletheia-s160-wave21-operators"],
        "Foundation-0/bayt-al-hikma": [pub / "bayt-al-hikma-exact-witnesses", pub / "bayt-al-hikma-socratic-seminar"],
        "Foundation-0/incentre-lattices": [pub / "incentre-lattices-maraldi-study"],
        "Foundation-0/quotient-lp-bounds": [pub / "quotient-lp-bounds-timecut-duality"],
        "Moissanite-Labs/transverse-interp": [projects / "transverse-interp", pub / "transverse-interp-wave-c1"],
        "Moissanite-Labs/holoemit": [projects / "holoemit"],
        "Moissanite-Labs/holosphere": [projects / "holosphere"],
        "Moissanite-Labs/weft-loom": [pub / "weft-loom-pr46"],
        "Moissanite-Labs/siliquant": [
            pub / "siliquant-s163-ternary-a16-carving",
            pub / "siliquant-s165-hadwiger-john",
            pub / "siliquant-s167-es-holosphere",
        ],
        "Moissanite-Labs/silikernels": [projects / "silikernels"],
    }
    file_index: dict[tuple[str, str], Path] = {}
    for repo, roots in repo_roots.items():
        for root in roots:
            if not root.is_dir():
                continue
            for fp in sorted(root.rglob("*.lean")):
                if any(part in {".lake", ".git", "node_modules", "neg_tests", "bad_lean"} for part in fp.parts):
                    continue
                rel = str(fp.relative_to(root))
                file_index.setdefault((repo, rel), fp)
    return file_index


def _split_top_level_blocks(lines: list[str]) -> list[dict[str, Any]]:
    """Split a Pure-Init `.lean` prefix into top-level declaration/scope blocks."""
    blocks: list[dict[str, Any]] = []
    cur_lines: list[str] = []
    cur_kind = "comment"
    cur_name = ""
    in_block_comment = 0

    def _flush() -> None:
        nonlocal cur_lines, cur_kind, cur_name
        if cur_lines:
            text = "\n".join(cur_lines).strip()
            if text:
                blocks.append({"kind": cur_kind, "name": cur_name, "text": text})
        cur_lines = []
        cur_kind = "comment"
        cur_name = ""

    for ln in lines:
        s = ln.strip()
        if in_block_comment == 0 and s.startswith(("import ", "set_option ")):
            continue
        is_top = (in_block_comment == 0) and (len(ln) > 0 and not ln[0].isspace())
        if is_top:
            m = _DECL_START_RE.match(s)
            if m:
                _flush()
                cur_kind = m.group(1)
                mn = _DECL_NAME_RE.match(s)
                cur_name = mn.group(1) if mn else ""
        cur_lines.append(ln)
        # Track nested /- ... -/ depth
        i = 0
        while i < len(ln) - 1:
            if ln[i] == "/" and ln[i + 1] == "-":
                in_block_comment += 1
                i += 2
            elif ln[i] == "-" and ln[i + 1] == "/" and in_block_comment > 0:
                in_block_comment -= 1
                i += 2
            else:
                i += 1
    _flush()
    return blocks


def _extract_repaired_prelude(file_src: str, decl_name: str, stmt: str, proof: str) -> str | None:
    """Reconstruct a clean, minimal standalone prelude from a self-contained Pure-Init `.lean` file."""
    raw_lines = file_src.splitlines()
    # Reject any non-Init import anywhere in file
    for ln in raw_lines:
        s = ln.strip()
        if s.startswith("import ") and not re.match(r"^import\s+Init(?:\.[A-Za-z0-9_.]+)?\s*$", s):
            return None

    # Find the target theorem/lemma line
    short_name = decl_name.split(".")[-1]
    pat = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
        r"(?:theorem|lemma)\s+" + re.escape(short_name) + r"(?:\b|\s|:|\(|\{|\[)"
    )
    target_idx = -1
    for idx, ln in enumerate(raw_lines):
        if not ln[:1].isspace() and pat.match(ln.strip()):
            target_idx = idx
            break
    if target_idx < 0:
        # Also allow indented theorem inside namespace
        for idx, ln in enumerate(raw_lines):
            if pat.match(ln.strip()):
                target_idx = idx
                break
    if target_idx < 0:
        return None

    prefix_lines = raw_lines[:target_idx]
    # Remove trailing doc-comment attached to the target theorem
    while prefix_lines and not prefix_lines[-1].strip():
        prefix_lines.pop()
    if prefix_lines and prefix_lines[-1].strip().endswith("-/"):
        # Trim doc comment immediately preceding theorem
        tmp = list(prefix_lines)
        depth = 0
        while tmp:
            s = tmp[-1]
            depth += s.count("-/") - s.count("/-")
            tmp.pop()
            if depth <= 0:
                break
        if depth == 0:
            prefix_lines = tmp

    # Try compact full-prefix first if small
    full_closed = _strip_leading_comments(_close_scopes_and_open(prefix_lines))
    if len(full_closed) <= 3200:
        if not full_closed or _is_clean_lean_context(full_closed):
            return full_closed

    # Otherwise dependency-prune theorem/lemma blocks while preserving structural & needed blocks
    blocks = _split_top_level_blocks(prefix_lines)
    needed_tokens: set[str] = set(_IDENT_RE.findall(f"{stmt}\n{proof}"))
    # Always keep scope/type/def declarations if compact, or transitively needed ones
    keep = [False] * len(blocks)
    for i, b in enumerate(blocks):
        if b["kind"] in {"namespace", "section", "end", "open", "variable", "universe", "structure", "inductive", "class", "instance"}:
            keep[i] = True

    changed = True
    while changed:
        changed = False
        for i, b in enumerate(blocks):
            if keep[i]:
                toks = set(_IDENT_RE.findall(b["text"]))
                if not toks.issubset(needed_tokens):
                    needed_tokens.update(toks)
                    changed = True
                continue
            if b["kind"] in {"def", "abbrev", "theorem", "lemma"} and b["name"]:
                bshort = b["name"].split(".")[-1]
                if b["name"] in needed_tokens or bshort in needed_tokens:
                    keep[i] = True
                    needed_tokens.update(_IDENT_RE.findall(b["text"]))
                    changed = True

    kept_lines: list[str] = []
    for i, b in enumerate(blocks):
        if keep[i]:
            kept_lines.extend(b["text"].splitlines())
            kept_lines.append("")
    pruned = _strip_leading_comments(_close_scopes_and_open(kept_lines))
    if len(pruned) <= 4500 and (not pruned or _is_clean_lean_context(pruned)):
        return pruned
    return None


def _strip_leading_comments(src: str) -> str:
    """Strip leading `--` line comments and nested `/- ... -/` block comments so prelude starts on code."""
    s = (src or "").lstrip()
    while s:
        if s.startswith("--"):
            nl = s.find("\n")
            s = "" if nl < 0 else s[nl + 1 :].lstrip()
        elif s.startswith("/-"):
            depth = 1
            i = 2
            while i < len(s) and depth > 0:
                if s[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif s[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                break
            s = s[i:].lstrip()
        else:
            break
    return s.strip()


def _passes_static_p385(prelude: str, sig: str, proof: str) -> bool:
    full = f"{prelude}\n\n{sig} :=\n{proof}\n" if prelude.strip() else f"{sig} :=\n{proof}\n"
    v = audit_pure_init_zero_escape(full, allowed_axioms=PURE_INIT_ALLOWED_AXIOMS)
    return bool(v.passed)


def _normalize_proof_body(proof: str) -> str:
    p = (proof or "").strip()
    if p.startswith(":="):
        p = p[2:].strip()
    return p


def _strip_sig_assign(sig: str) -> str:
    s = (sig or "").strip()
    if s.endswith(":="):
        s = s[:-2].strip()
    # Normalize `lemma ` -> `theorem ` if needed? Keep original unless parse fails
    return s


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean & live-verify Stage-3 base corpus for Stage-4.")
    parser.add_argument(
        "--stage3-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "corpus_6k_stage3" / "stage3_pack",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus",
    )
    parser.add_argument("--lean-workers", type=int, default=4)
    parser.add_argument("--max-repaired-candidates", type=int, default=1600)
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.lean_workers > 4:
        args.lean_workers = 4

    # 1. Load held-out 120 unseen eval anchor
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_fp = benchmark_fingerprint(eval_problems)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fulls = [f"{p.task.prelude_code}\n{p.task.theorem_signature}" for p in eval_problems]
    eval_ast_hashes = {hashlib.sha256(normalize_lean_ast(s).encode("utf-8")).hexdigest() for s in eval_stmts}
    eval_ngrams: set[tuple[str, ...]] = set()
    for s in eval_stmts:
        eval_ngrams.update(extract_ngrams(tokenize_lean(normalize_lean_ast(s)), n=13))

    def _is_zero_leak(prelude: str, sig: str, proof: str) -> bool:
        for txt in (sig, f"{prelude}\n{sig}\n{proof}"):
            norm = normalize_lean_ast(txt)
            if hashlib.sha256(norm.encode("utf-8")).hexdigest() in eval_ast_hashes:
                return False
            if extract_ngrams(tokenize_lean(norm), n=13) & eval_ngrams:
                return False
        return True

    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)
    print(f"Live Lean: {lean_ver} | Eval fp={eval_fp[:16]}... | workers={args.lean_workers}", flush=True)

    candidates: list[dict[str, Any]] = []
    seen_ast: set[str] = set()
    reject_stats: Counter[str] = Counter()

    def _try_add_candidate(
        *,
        rec_id: str,
        task_id: str,
        origin_split: str,
        source: str,
        tier: str,
        subfamily: str,
        prelude: str,
        sig: str,
        proof: str,
        seed: int = 0,
        priority: int = 1,
    ) -> bool:
        sig_c = _strip_sig_assign(sig)
        proof_c = _normalize_proof_body(proof)
        prelude_c = _strip_leading_comments(prelude or "")
        if not sig_c or not proof_c:
            reject_stats["empty_sig_or_proof"] += 1
            return False
        if not _is_clean_lean_context(prelude_c):
            reject_stats["broken_fragment_ctx"] += 1
            return False
        try:
            thm_name, _, _ = parse_theorem_signature(sig_c)
        except Exception:
            reject_stats["unparseable_sig"] += 1
            return False
        if len(prelude_c) > 4500 or len(proof_c) > 2200:
            reject_stats["too_long_raw"] += 1
            return False
        if not _passes_static_p385(prelude_c, sig_c, proof_c):
            reject_stats["p385_static_reject"] += 1
            return False
        ast_h = hashlib.sha256(normalize_lean_ast(sig_c).encode("utf-8")).hexdigest()
        if ast_h in seen_ast:
            reject_stats["duplicate_ast"] += 1
            return False
        if not _is_zero_leak(prelude_c, sig_c, proof_c):
            reject_stats["eval_leak_reject"] += 1
            return False

        # Build rstation_p40_v2 messages and enforce <= 2048 est tokens
        t_norm = tier[:2] if tier[:2] in {"T1", "T2", "T3", "T4"} else "T2"
        msgs = build_rstation_lean_messages(
            sig_c, context=prelude_c, tier=t_norm, prompt_style="rstation_p40_v2", include_cheatsheet=True
        )
        msgs.append({"role": "assistant", "content": build_rstation_assistant_target_v2(proof_c, tier=t_norm)})
        tok_est = sum(estimate_tokens(m["content"]) for m in msgs)
        if tok_est > 2048:
            reject_stats["exceeds_2048_tok"] += 1
            return False

        seen_ast.add(ast_h)
        candidates.append(
            {
                "id": rec_id,
                "task_id": task_id,
                "dataset_split": "stage3_base_clean",
                "origin_split": origin_split,
                "source": source,
                "tier": t_norm,
                "subfamily": subfamily,
                "seed": int(seed),
                "theorem_name": thm_name,
                "prelude_code": prelude_c,
                "theorem_signature": sig_c,
                "verified_proof": proof_c,
                "ast_hash": ast_h,
                "token_count_est": tok_est,
                "messages": msgs,
                "_priority": priority,
            }
        )
        return True

    # Source 1: Stage-3 base_standalone_verified_tasks.jsonl (all 268)
    s1_path = args.stage3_dir / "base_standalone_verified_tasks.jsonl"
    for ln in s1_path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        r = json.loads(ln)
        _try_add_candidate(
            rec_id=f"s4base_sv_{r['task_id']}",
            task_id=str(r["task_id"]),
            origin_split="stage3_base_standalone_verified",
            source=str(r.get("repo_id", "foundation0")),
            tier=str(r.get("tier", "T2")),
            subfamily=str(r.get("package", "foundation0")),
            prelude=str(r.get("prelude_code", "")),
            sig=str(r.get("theorem_signature", "")),
            proof=str(r.get("reference_proof", "")),
            priority=10,
        )

    # Source 2: Stage-3 teacher_t2_t4_sft.jsonl (all 504 -> deduplicated unique verified proofs)
    s2_path = args.stage3_dir / "teacher_t2_t4_sft.jsonl"
    for ln in s2_path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        r = json.loads(ln)
        _try_add_candidate(
            rec_id=f"s4base_st3_{r['id']}",
            task_id=str(r.get("task_id", r["id"])),
            origin_split="stage3_teacher_sft",
            source=str(r.get("teacher_model", "stage3_teacher")),
            tier=str(r.get("tier", "T2")),
            subfamily=str(r.get("subfamily", "stage3_teacher")),
            prelude=str(r.get("prelude_code", "")),
            sig=str(r.get("theorem_signature", "")),
            proof=str(r.get("verified_proof", "")),
            priority=9,
        )

    s12_count = len(candidates)
    print(f"Pre-repaired Stage-3 standalone + teacher candidates: {s12_count}", flush=True)

    # Source 3: Repair broken-fragment rows in base_corpus_6k.jsonl from local public `.lean` files
    file_index = _discover_public_file_index()
    file_cache: dict[Path, str] = {}
    base_rows = [
        json.loads(ln)
        for ln in (args.stage3_dir / "base_corpus_6k.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]

    # Prioritize QRat, Int inequalities, polynomial expansions, Nat div/mod, and balanced T1..T4
    def _row_score(r: dict[str, Any]) -> tuple[int, int]:
        txt = f"{r.get('theorem_statement','')}\n{r.get('verified_proof','')}"
        sc = 0
        if "QRat" in txt:
            sc += 50
        if any(k in txt for k in ("Int.le_total", "Int.mul_nonneg", "Int.mul_le_mul", "Int.add_mul", "Nat.add_mul")):
            sc += 25
        if any(k in txt for k in ("induction ", "List.", "fold", " % ", " / ", "dvd")):
            sc += 15
        if r.get("tier_tag", "").startswith("T1"):
            sc += 12
        elif r.get("tier_tag", "").startswith("T2"):
            sc += 10
        elif r.get("tier_tag", "").startswith("T3"):
            sc += 8
        return (-sc, int(r.get("token_count", 999)))

    base_rows.sort(key=_row_score)
    repaired_added = 0
    for r in base_rows:
        if repaired_added >= args.max_repaired_candidates:
            break
        fp = file_index.get((r["repo_id"], r["rel_path"]))
        if fp is None:
            reject_stats["no_local_source_file"] += 1
            continue
        src = file_cache.get(fp)
        if src is None:
            src = fp.read_text(encoding="utf-8", errors="replace")
            file_cache[fp] = src
        prelude = _extract_repaired_prelude(src, r["decl_name"], r["theorem_statement"], r["verified_proof"])
        if prelude is None:
            reject_stats["unrepairable_fragment_or_import"] += 1
            continue
        tier = _infer_rlvr_tier(r["theorem_statement"], r["verified_proof"], r.get("tier_tag", "T2"))
        if _try_add_candidate(
            rec_id=f"s4base_rep_{r['decl_id']}",
            task_id=f"s4base_rep_{r['decl_id']}",
            origin_split="stage3_base_repaired",
            source=str(r["repo_id"]),
            tier=tier,
            subfamily=str(r.get("package", "foundation0")),
            prelude=prelude,
            sig=str(r["theorem_statement"]),
            proof=str(r["verified_proof"]),
            priority=5,
        ):
            repaired_added += 1

    print(
        f"Total candidates to live-verify on Lean 4.36.0: {len(candidates)} "
        f"(stage3_sv+teacher={s12_count}, repaired_base={repaired_added}) | pre-rejects={dict(reject_stats)}",
        flush=True,
    )

    # 2. Live Lean 4.36.0 Verification of EVERY SINGLE candidate (<= 4 workers!)
    def _verify_one(cand: dict[str, Any]) -> tuple[dict[str, Any], bool, list[str], str]:
        task = LeanTask(
            task_id=cand["task_id"],
            theorem_name=cand["theorem_name"],
            theorem_signature=cand["theorem_signature"],
            mode="prove",
            toolchain=DEFAULT_TOOLCHAIN,
            allow_mathlib=False,
            allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
            prelude_code=cand["prelude_code"],
            tier=cand["tier"],
            seed=cand["seed"],
        )
        v = oracle.verify(task, ProverAttempt(task_id=task.task_id, proof_source=cand["verified_proof"], full_declaration=False))
        ok = bool(
            v.passed
            and v.compiled
            and v.statement_exact_match
            and v.r1_purity_pass
            and v.r2_statement_pass
            and v.r3_non_vacuous_pass
            and v.r5_policy_pass
            and not v.forbidden_axioms
            and set(v.observed_axioms).issubset(PURE_INIT_ALLOWED_AXIOMS)
        )
        return cand, ok, list(v.observed_axioms), (v.error_diagnostic[:160] if not ok else "")

    verified_rows: list[dict[str, Any]] = []
    fail_reasons: Counter[str] = Counter()
    done = 0
    with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
        futs = [pool.submit(_verify_one, c) for c in candidates]
        for fut in as_completed(futs):
            cand, ok, obs_ax, err = fut.result()
            done += 1
            if ok:
                row = dict(cand)
                row.pop("_priority", None)
                row["observed_axioms"] = sorted(obs_ax)
                row["p385_zero_escape"] = True
                row["lean_version"] = lean_ver
                verified_rows.append(row)
            else:
                key = err.splitlines()[0][:60] if err else "unknown"
                fail_reasons[key] += 1
            if done % 200 == 0 or done == len(candidates):
                print(
                    f"  verified {done}/{len(candidates)} -> kept={len(verified_rows)} "
                    f"({time.perf_counter()-t0:.1f}s)",
                    flush=True,
                )

    # Sort deterministically by id
    verified_rows.sort(key=lambda r: r["id"])

    # Final batch contamination check
    contam_stmt = check_contamination([r["theorem_signature"] for r in verified_rows], eval_stmts, ngram_size=13)
    contam_full = check_contamination(
        [f"{r['prelude_code']}\n{r['theorem_signature']}\n{r['verified_proof']}" for r in verified_rows],
        eval_stmts,
        ngram_size=13,
    )
    if not (contam_stmt["zero_leak_pass"] and contam_full["zero_leak_pass"]):
        raise RuntimeError(f"Leak detected in base clean corpus: stmt={contam_stmt}, full={contam_full}")

    out_jsonl = args.out_dir / "base_standalone_clean_sft.jsonl"
    with out_jsonl.open("w", encoding="utf-8", newline="\n") as fh:
        for r in verified_rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")

    by_tier = Counter(r["tier"] for r in verified_rows)
    by_origin = Counter(r["origin_split"] for r in verified_rows)
    by_source = Counter(r["source"] for r in verified_rows)
    qrat_rows = sum(1 for r in verified_rows if "QRat" in r["prelude_code"] or "QRat" in r["theorem_signature"])

    stats = {
        "lean_version": lean_ver,
        "eval_fingerprint": eval_fp,
        "candidates_tested": len(candidates),
        "verified_kept": len(verified_rows),
        "by_tier": dict(sorted(by_tier.items())),
        "by_origin_split": dict(sorted(by_origin.items())),
        "by_source": dict(sorted(by_source.items())),
        "qrat_clean_verified": qrat_rows,
        "pre_reject_stats": dict(sorted(reject_stats.items())),
        "top_compile_fail_reasons": fail_reasons.most_common(12),
        "zero_leak_stmt": contam_stmt,
        "zero_leak_full": contam_full,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    (args.out_dir / "base_clean_stats.json").write_text(
        json.dumps(stats, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({k: v for k, v in stats.items() if k not in ("zero_leak_stmt", "zero_leak_full")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
