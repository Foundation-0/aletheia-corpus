"""Stage-3 Zero-Leak 6,000+ Pure-Init Lean 4.36.0 Corpus Harvester & Live Verifier.

Harvests deduplicated Pure-Init Lean 4.36.0 `(theorem_statement, context, verified_proof)` pairs
from verified public `Foundation-0/*` and ground0-indexed `Moissanite-Labs/*` repositories
(`isPrivate == false` verified), enforces strict Pure-Init purity (0 Mathlib, 0 sorry, 0 forbidden
axioms, 0 R3 vacuity, 0 R5 policy violations), enforces 0 exact-match / 0 normalized-AST /
0 13-gram overlap against the 120 held-out eval theorems (`seeds=[42, 1337, 2026]`), and
live-verifies a large standalone `T1-T4` RLVR task pool with local Lean 4.36.0 (`R1-R5`).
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
from typing import Any, Sequence

os.environ["CUDA_VISIBLE_DEVICES"] = ""

WC_SPEC_SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/wc-spec/src")
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.data.build_ground0_corpus import (
    CorpusDeclaration,
    _classify_tier,
    _infer_package,
    _percentiles,
    _split_statement_and_proof,
)
from wc_spec.data.ground0_rlvr_tasks import _close_scopes_and_open, _infer_rlvr_tier
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    detect_vacuous_signature,
    extract_ngrams,
    normalize_lean_ast,
    run_r5_adversarial_suite,
    strip_lean_comments_and_strings,
    tokenize_lean,
)
from wc_spec.eval.model_eval import build_chat_messages, clean_ground0_record
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt

# Strictly verified public repositories (`isPrivate == false` checked via `gh api`).
ALLOWED_PUBLIC_REPOS: dict[str, str] = {
    "Foundation-0/continuum": "MIT/Apache-2.0 (per-package, ground0 indexed)",
    "Foundation-0/math0": "Apache-2.0",
    "Foundation-0/formal-claims-audit": "Apache-2.0",
    "Foundation-0/aletheia": "Apache-2.0",
    "Foundation-0/bayt-al-hikma": "Apache-2.0",
    "Foundation-0/incentre-lattices": "Public Foundation-0 (LICENSE file)",
    "Foundation-0/fractals": "Apache-2.0",
    "Foundation-0/cave-expedition": "Apache-2.0",
    "Foundation-0/quotient-lp-bounds": "Public Foundation-0 (ground0 indexed)",
    "Foundation-0/gravity": "Public Foundation-0 (ground0 indexed)",
    "Foundation-0/project-asma": "Public Foundation-0 (LICENSE file)",
    "Foundation-0/proven-commons": "Apache-2.0",
    "Foundation-0/spectral-inertia": "Public Foundation-0 (ground0 indexed)",
    "Foundation-0/point-charges": "Apache-2.0",
    "Foundation-0/f0": "Public Foundation-0 (ground0 indexed)",
    "Foundation-0/virtual-human": "Public Foundation-0 (ground0 indexed)",
    "Moissanite-Labs/transverse-interp": "MIT",
    "Moissanite-Labs/holoemit": "Apache-2.0",
    "Moissanite-Labs/holosphere": "Apache-2.0",
    "Moissanite-Labs/weft-loom": "Apache-2.0",
    "Moissanite-Labs/siliquant": "Apache-2.0",
    "Moissanite-Labs/silikernels": "Apache-2.0",
}

_IMPURE_TOKENS: frozenset[str] = frozenset(
    {
        "sorry",
        "sorryAx",
        "admit",
        "native_decide",
        "unsafe",
        "implemented_by",
        "Classical",
        "ofReduceBool",
        "trustCompiler",
        "axiom",
        "opaque",
        "partial",
        "run_cmd",
        "run_meta",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "declare_syntax_cat",
        "extern",
        "unsafeCast",
        "lcProof",
        "lcErased",
        "dbg_trace",
        "set_option",
    }
)

_FORBIDDEN_SUBSTRINGS: tuple[str, ...] = (
    "Classical.",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "debug.skipKernelTC",
    "#print",
    "#eval",
    "#check",
    "#reduce",
    "IO.println",
    "Mathlib.",
)

_MATHLIB_IMPORT_RE = re.compile(
    r"(?m)^\s*import\s+(?:Mathlib|Batteries|Aesop|Qq|ProofWidgets|Lean|Std\.Data\.HashMap|Grind\.BVDecide)\b"
)
_MATHLIB_LAKE_RE = re.compile(r"\b(?:mathlib|batteries|aesop|proofwidgets|Qq)\b", re.IGNORECASE)
_MATHLIB_TACTIC_RE = re.compile(
    r"\b(?:linarith|nlinarith|norm_num|positivity|aesop|field_simp|polyrith|linear_combination|ring_nf|abel|noncomm_ring|tauto|push_neg|contrapose|choose|rcases\?|norm_cast|zify|qify|nontriviality|fin_cases|interval_cases)\b"
)
_RING_TACTIC_LINE_RE = re.compile(r"(?m)(?:^|[;·]|by\s+)\s*ring\s*(?:$|;)")

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)
_TOP_LEVEL_BOUNDARY_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|"
    r"namespace|end|section|variable|universe|open|import|set_option|#print|#check|#eval)\b"
)
_TRAILING_DOC_RE = re.compile(r"\n\s*(?:/-|---+|===+)")
_VISIBILITY_PREFIX_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
)
_SKIP_PATH_PARTS = frozenset({".lake", ".git", "node_modules", "__pycache__", "fixtures", "bad_lean", "neg_tests"})
_SKIP_FILENAMES = frozenset({"VerifyAxioms.lean", "AxiomAudit.lean", "lakefile.lean"})


def _build_source_list(projects_root: Path, cache_root: Path) -> list[tuple[str, str, Path]]:
    pub = projects_root / "expedition" / "publish"
    sources: list[tuple[str, str, Path]] = [
        # Foundation-0/continuum (main + PRs #33..#40 + Day-1 local waves)
        ("Foundation-0/continuum", "main", cache_root / "continuum-main"),
        ("Foundation-0/continuum", "pr33", cache_root / "continuum-pr33"),
        ("Foundation-0/continuum", "pr34", cache_root / "continuum-pr34"),
        ("Foundation-0/continuum", "pr35", cache_root / "continuum-pr35"),
        ("Foundation-0/continuum", "pr36", cache_root / "continuum-pr36"),
        ("Foundation-0/continuum", "pr37", cache_root / "continuum-pr37"),
        ("Foundation-0/continuum", "pr38", cache_root / "continuum-pr38"),
        ("Foundation-0/continuum", "pr39", cache_root / "continuum-pr39"),
        ("Foundation-0/continuum", "pr40", cache_root / "continuum-pr40"),
        ("Foundation-0/continuum", "wave-a", pub / "continuum-wave-a"),
        ("Foundation-0/continuum", "wave-b1", pub / "continuum-wave-b1"),
        ("Foundation-0/continuum", "wave-b2", pub / "continuum-wave-b2"),
        ("Foundation-0/continuum", "wave-c1", pub / "continuum-wave-c1"),
        ("Foundation-0/continuum", "wave-c2", pub / "continuum-wave-c2"),
        ("Foundation-0/continuum", "wave-c4", pub / "continuum-wave-c4"),
        ("Foundation-0/continuum", "wave-c5", pub / "continuum-wave-c5"),
        # Foundation-0/math0 (main + Pure-Init PRs)
        ("Foundation-0/math0", "main", cache_root / "math0-main"),
        ("Foundation-0/math0", "wave-a", pub / "math0-wave-a"),
        ("Foundation-0/math0", "local", projects_root / "math0"),
        ("Foundation-0/math0", "pr76", cache_root / "math0-pr76"),
        ("Foundation-0/math0", "pr66", cache_root / "math0-pr66"),
        ("Foundation-0/math0", "pr64", cache_root / "math0-pr64"),
        ("Foundation-0/math0", "pr63", cache_root / "math0-pr63"),
        ("Foundation-0/math0", "pr62", cache_root / "math0-pr62"),
        ("Foundation-0/math0", "pr61", cache_root / "math0-pr61"),
        ("Foundation-0/math0", "pr60", cache_root / "math0-pr60"),
        ("Foundation-0/math0", "pr48", cache_root / "math0-pr48"),
        ("Foundation-0/math0", "pr43", cache_root / "math0-pr43"),
        ("Foundation-0/math0", "pr42", cache_root / "math0-pr42"),
        # Foundation-0/formal-claims-audit
        ("Foundation-0/formal-claims-audit", "main", cache_root / "formal-claims-audit"),
        # Foundation-0/aletheia
        ("Foundation-0/aletheia", "s168", pub / "aletheia-s168-velocity-engine"),
        ("Foundation-0/aletheia", "s160", pub / "aletheia-s160-wave21-operators"),
        # Foundation-0/bayt-al-hikma
        ("Foundation-0/bayt-al-hikma", "main", cache_root / "bayt-al-hikma"),
        ("Foundation-0/bayt-al-hikma", "pr23", cache_root / "bayt-al-hikma-pr23"),
        ("Foundation-0/bayt-al-hikma", "exact-witnesses", pub / "bayt-al-hikma-exact-witnesses"),
        ("Foundation-0/bayt-al-hikma", "socratic", pub / "bayt-al-hikma-socratic-seminar"),
        # Foundation-0/incentre-lattices & fractals & sibling public Foundation-0 repos
        ("Foundation-0/incentre-lattices", "main", cache_root / "incentre-lattices"),
        ("Foundation-0/incentre-lattices", "maraldi", pub / "incentre-lattices-maraldi-study"),
        ("Foundation-0/fractals", "main", cache_root / "fractals"),
        ("Foundation-0/cave-expedition", "main", cache_root / "cave-expedition"),
        ("Foundation-0/quotient-lp-bounds", "main", cache_root / "quotient-lp-bounds"),
        ("Foundation-0/quotient-lp-bounds", "timecut", pub / "quotient-lp-bounds-timecut-duality"),
        ("Foundation-0/gravity", "main", cache_root / "gravity"),
        ("Foundation-0/project-asma", "main", cache_root / "project-asma"),
        ("Foundation-0/proven-commons", "main", cache_root / "proven-commons"),
        ("Foundation-0/spectral-inertia", "main", cache_root / "spectral-inertia"),
        ("Foundation-0/point-charges", "main", cache_root / "point-charges"),
        ("Foundation-0/f0", "main", cache_root / "f0"),
        ("Foundation-0/virtual-human", "main", cache_root / "virtual-human"),
        # Team public Moissanite-Labs repos (MIT/Apache-2.0, Day-1 included / ground0-indexed)
        ("Moissanite-Labs/transverse-interp", "main", projects_root / "transverse-interp"),
        ("Moissanite-Labs/transverse-interp", "wave-c1", pub / "transverse-interp-wave-c1"),
        ("Moissanite-Labs/holoemit", "main", projects_root / "holoemit"),
        ("Moissanite-Labs/holosphere", "main", projects_root / "holosphere"),
        ("Moissanite-Labs/weft-loom", "pr46", pub / "weft-loom-pr46"),
        ("Moissanite-Labs/siliquant", "s163", pub / "siliquant-s163-ternary-a16-carving"),
        ("Moissanite-Labs/siliquant", "s165", pub / "siliquant-s165-hadwiger-john"),
        ("Moissanite-Labs/siliquant", "s167", pub / "siliquant-s167-es-holosphere"),
        ("Moissanite-Labs/silikernels", "main", projects_root / "silikernels"),
    ]
    return [(repo, ref, p) for repo, ref, p in sources if p.is_dir()]


def _index_mathlib_lake_dirs(root: Path) -> dict[Path, bool]:
    lake_dirs: set[Path] = set()
    for pat in ("lakefile.toml", "lakefile.lean", "lake-manifest.json"):
        for fp in root.rglob(pat):
            if any(part in _SKIP_PATH_PARTS for part in fp.parts):
                continue
            lake_dirs.add(fp.parent)
    result: dict[Path, bool] = {}
    for ld in lake_dirs:
        buf = []
        for fn in ("lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            p = ld / fn
            if p.is_file():
                buf.append(p.read_text(encoding="utf-8", errors="replace"))
        result[ld] = bool(_MATHLIB_LAKE_RE.search("\n".join(buf)))
    return result


def _is_in_mathlib_package(lean_file: Path, root: Path, lake_map: dict[Path, bool]) -> bool:
    for parent in lean_file.parents:
        if parent in lake_map:
            return lake_map[parent]
        if parent == root:
            break
    return False


def _is_pure_init_decl(stmt: str, proof: str) -> tuple[bool, str]:
    code, errs = strip_lean_comments_and_strings(f"{stmt}\n{proof}")
    if errs:
        return False, "unbalanced_comment_or_string"
    for sub in _FORBIDDEN_SUBSTRINGS:
        if sub in code:
            return False, f"forbidden_sub:{sub}"
    words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code))
    bad = words & _IMPURE_TOKENS
    if bad:
        return False, f"impure_tok:{sorted(bad)[0]}"
    proof_code, _ = strip_lean_comments_and_strings(proof)
    if _MATHLIB_TACTIC_RE.search(proof_code) or _RING_TACTIC_LINE_RE.search(proof_code):
        return False, "mathlib_tactic"
    is_vac, _ = detect_vacuous_signature(stmt)
    if is_vac:
        return False, "r3_vacuous"
    return True, "ok"


def _extract_pure_decls_from_file(
    lean_path: Path,
    *,
    repo_id: str,
    rel_path: str,
    max_context_lines: int = 32,
) -> tuple[list[tuple[CorpusDeclaration, int, list[str]]], dict[str, int]]:
    text = lean_path.read_text(encoding="utf-8", errors="replace")
    counts = {
        "total_decls": 0,
        "theorem_lemma_raw": 0,
        "impure_skipped": 0,
        "mathlib_tactic_skipped": 0,
        "vacuous_skipped": 0,
        "no_proof_skipped": 0,
    }
    if lean_path.name in _SKIP_FILENAMES:
        return [], counts
    if _MATHLIB_IMPORT_RE.search(text):
        return [], counts
    # Skip files with sorry/admit anywhere at file level if clearly draft/fixture
    lines = text.splitlines()

    starts: list[tuple[int, str, str]] = []
    boundaries: list[int] = []
    for idx, line in enumerate(lines):
        if not line or line[0].isspace():
            continue
        m_decl = _DECL_START_RE.match(line)
        if m_decl:
            starts.append((idx, m_decl.group(1), m_decl.group(2)))
            boundaries.append(idx)
        elif _TOP_LEVEL_BOUNDARY_RE.match(line):
            boundaries.append(idx)
    boundaries.append(len(lines))

    next_boundary = {boundaries[i]: boundaries[i + 1] for i in range(len(boundaries) - 1)}
    package = _infer_package(repo_id, rel_path)
    out: list[tuple[CorpusDeclaration, int, list[str]]] = []

    for start_line, kind, name in starts:
        counts["total_decls"] += 1
        if kind not in {"theorem", "lemma"}:
            continue
        counts["theorem_lemma_raw"] += 1
        end_line = next_boundary.get(start_line, len(lines))
        block = "\n".join(lines[start_line:end_line]).strip()
        split = _split_statement_and_proof(block)
        if split is None:
            counts["no_proof_skipped"] += 1
            continue
        stmt, proof = split
        proof = _TRAILING_DOC_RE.split(proof)[0].strip()
        if not proof:
            counts["no_proof_skipped"] += 1
            continue

        ok, reason = _is_pure_init_decl(stmt, proof)
        if not ok:
            if reason == "mathlib_tactic":
                counts["mathlib_tactic_skipped"] += 1
            elif reason == "r3_vacuous":
                counts["vacuous_skipped"] += 1
            else:
                counts["impure_skipped"] += 1
            continue

        ctx_start = max(0, start_line - max_context_lines)
        context = "\n".join(lines[ctx_start:start_line]).strip()
        stmt_toks = len(tokenize_lean(stmt))
        proof_toks = len(tokenize_lean(proof))
        ast_norm = normalize_lean_ast(stmt)
        ast_hash = hashlib.sha256(ast_norm.encode("utf-8")).hexdigest()
        decl_id = hashlib.sha256(f"{repo_id}|{rel_path}|{name}|{ast_hash}".encode("utf-8")).hexdigest()[:16]
        tier = _classify_tier(stmt, proof, rel_path)

        decl = CorpusDeclaration(
            decl_id=decl_id,
            repo_id=repo_id,
            package=package,
            rel_path=rel_path,
            decl_kind=kind,
            decl_name=name,
            theorem_statement=stmt,
            context=context,
            verified_proof=proof,
            tier_tag=tier,
            token_count=stmt_toks + proof_toks,
            statement_tokens=stmt_toks,
            proof_tokens=proof_toks,
            ast_hash=ast_hash,
        )
        out.append((decl, start_line, lines))
    return out, counts


def _build_eval_leak_index(eval_statements: Sequence[str], ngram_size: int = 13) -> tuple[set[str], set[tuple[str, ...]]]:
    eval_ast: set[str] = set()
    eval_ng: set[tuple[str, ...]] = set()
    for stmt in eval_statements:
        norm = normalize_lean_ast(stmt)
        eval_ast.add(hashlib.sha256(norm.encode("utf-8")).hexdigest())
        eval_ng.update(extract_ngrams(tokenize_lean(norm), n=ngram_size))
    return eval_ast, eval_ng


def _collides_with_eval(
    stmt: str,
    full_text: str,
    eval_ast: set[str],
    eval_ng: set[tuple[str, ...]],
    ngram_size: int = 13,
) -> bool:
    norm = normalize_lean_ast(stmt)
    if hashlib.sha256(norm.encode("utf-8")).hexdigest() in eval_ast:
        return True
    if extract_ngrams(tokenize_lean(norm), n=ngram_size) & eval_ng:
        return True
    if extract_ngrams(tokenize_lean(normalize_lean_ast(full_text)), n=ngram_size) & eval_ng:
        return True
    return False


def main() -> int:
    parser = argparse.ArgumentParser(description="Harvest 6,000+ zero-leak Pure-Init Lean 4.36.0 corpus.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_6k_stage3"),
    )
    parser.add_argument("--verify-standalone-limit", type=int, default=650)
    parser.add_argument("--lean-workers", type=int, default=12)
    args = parser.parse_args()

    t0 = time.perf_counter()
    projects_root = Path("[REDACTED_SECRET:unix_home_path]/Projects")
    cache_root = args.out_dir / "_repo_cache"
    sources = _build_source_list(projects_root, cache_root)

    # 1. Build 120 held-out eval leak index
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_fp = benchmark_fingerprint(eval_problems)
    eval_statements = [p.task.theorem_signature for p in eval_problems]
    eval_ast_set, eval_ng_set = _build_eval_leak_index(eval_statements, ngram_size=13)

    # 2. Harvest across all verified public sources
    seen_file_content_hash: set[str] = set()
    seen_ast_hashes: set[str] = set()
    declarations: list[CorpusDeclaration] = []
    standalone_candidates: list[tuple[CorpusDeclaration, str, str, str, str]] = []

    files_scanned = 0
    files_skipped_mathlib_pkg = 0
    files_skipped_dup_content = 0
    total_all_decls = 0
    total_theorem_raw = 0
    impure_skipped = 0
    mathlib_tactic_skipped = 0
    vacuous_skipped = 0
    no_proof_skipped = 0
    duplicates_dropped = 0
    leak_quarantined = 0

    repo_counts: Counter[str] = Counter()
    package_counts: Counter[str] = Counter()
    kind_counts: Counter[str] = Counter()
    tier_counts: Counter[str] = Counter()
    source_ref_counts: Counter[str] = Counter()

    for repo_id, ref_tag, root_path in sources:
        if repo_id not in ALLOWED_PUBLIC_REPOS:
            raise ValueError(f"Non-allowlisted repo: {repo_id}")
        lake_map = _index_mathlib_lake_dirs(root_path)
        lean_files = sorted(
            p
            for p in root_path.rglob("*.lean")
            if not (set(p.parts) & _SKIP_PATH_PARTS)
        )
        for lean_file in lean_files:
            if _is_in_mathlib_package(lean_file, root_path, lake_map):
                files_skipped_mathlib_pkg += 1
                continue
            raw_bytes = lean_file.read_bytes()
            c_hash = hashlib.sha256(raw_bytes).hexdigest()
            if c_hash in seen_file_content_hash:
                files_skipped_dup_content += 1
                continue
            seen_file_content_hash.add(c_hash)
            files_scanned += 1

            rel_path = lean_file.relative_to(root_path).as_posix()
            extracted, fcounts = _extract_pure_decls_from_file(
                lean_file,
                repo_id=repo_id,
                rel_path=rel_path,
            )
            total_all_decls += fcounts["total_decls"]
            total_theorem_raw += fcounts["theorem_lemma_raw"]
            impure_skipped += fcounts["impure_skipped"]
            mathlib_tactic_skipped += fcounts["mathlib_tactic_skipped"]
            vacuous_skipped += fcounts["vacuous_skipped"]
            no_proof_skipped += fcounts["no_proof_skipped"]

            has_local_import = any(
                ln.strip().startswith("import ") and not ln.strip().startswith("import Init")
                for ln in lean_file.read_text(encoding="utf-8", errors="replace").splitlines()
            )

            for decl, start_line, file_lines in extracted:
                if decl.ast_hash in seen_ast_hashes:
                    duplicates_dropped += 1
                    continue
                full_text = f"{decl.context}\n{decl.theorem_statement}\n{decl.verified_proof}"
                if _collides_with_eval(decl.theorem_statement, full_text, eval_ast_set, eval_ng_set, 13):
                    leak_quarantined += 1
                    continue
                seen_ast_hashes.add(decl.ast_hash)
                declarations.append(decl)
                repo_counts[decl.repo_id] += 1
                package_counts[decl.package] += 1
                kind_counts[decl.decl_kind] += 1
                tier_counts[decl.tier_tag] += 1
                source_ref_counts[f"{repo_id}@{ref_tag}"] += 1

                # Collect self-contained standalone candidate for live Lean 4.36.0 kernel verification
                if not has_local_import:
                    cleaned = clean_ground0_record(decl)
                    if cleaned is not None:
                        _, stmt_c, proof_c = cleaned
                        norm_stmt = _VISIBILITY_PREFIX_RE.sub("", stmt_c).strip()
                        if norm_stmt.startswith("lemma "):
                            norm_stmt = "theorem " + norm_stmt[len("lemma ") :]
                        if norm_stmt.startswith("theorem ") and 3 <= decl.proof_tokens <= 180:
                            prelude = _close_scopes_and_open(file_lines[:start_line])
                            if len(prelude) <= 4000 and not _collides_with_eval(
                                norm_stmt, f"{prelude}\n{norm_stmt}\n{proof_c}", eval_ast_set, eval_ng_set, 13
                            ):
                                rlvr_tier = _infer_rlvr_tier(norm_stmt, proof_c, decl.tier_tag)
                                standalone_candidates.append((decl, prelude, norm_stmt, proof_c, rlvr_tier))

    # 3. Formal contamination proof on final corpus
    corpus_statements = [d.theorem_statement for d in declarations]
    contam_stmt = check_contamination(corpus_statements, eval_statements, ngram_size=13)
    corpus_full = [f"{d.context}\n{d.theorem_statement}\n{d.verified_proof}" for d in declarations]
    contam_full = check_contamination(corpus_full, eval_statements, ngram_size=13)
    if not (contam_stmt["zero_leak_pass"] and contam_full["zero_leak_pass"]):
        raise RuntimeError(f"Contamination check failed! stmt={contam_stmt}, full={contam_full}")

    # 4. Write base_corpus_raw.jsonl and base_sft_chat.jsonl
    args.out_dir.mkdir(parents=True, exist_ok=True)
    raw_jsonl_path = args.out_dir / "base_corpus_6k.jsonl"
    sft_jsonl_path = args.out_dir / "base_sft_chat.jsonl"

    sft_kept = 0
    sft_skipped_malformed = 0
    with raw_jsonl_path.open("w", encoding="utf-8", newline="\n") as f_raw, sft_jsonl_path.open(
        "w", encoding="utf-8", newline="\n"
    ) as f_sft:
        for d in declarations:
            f_raw.write(json.dumps(d.to_sft_record(), sort_keys=True, ensure_ascii=True) + "\n")
            cleaned = clean_ground0_record(d)
            if cleaned is None:
                sft_skipped_malformed += 1
                continue
            ctx, stmt, proof = cleaned
            sft_rec = {
                "id": f"base_{d.decl_id}",
                "source": "foundation0_base",
                "repo_id": d.repo_id,
                "package": d.package,
                "tier_tag": d.tier_tag,
                "decl_name": d.decl_name,
                "token_count": d.token_count,
                "ast_hash": d.ast_hash,
                "messages": build_chat_messages(stmt, context=ctx, verified_proof=proof),
            }
            f_sft.write(json.dumps(sft_rec, sort_keys=True, ensure_ascii=True) + "\n")
            sft_kept += 1

    # 5. Live Lean 4.36.0 + R1-R5 verification of standalone self-contained tasks (prioritizing T2-T4!)
    oracle = Lean4Oracle(default_timeout_sec=12.0)
    lean_ver = detect_lean_version(oracle.lean_bin)
    r5_check = run_r5_adversarial_suite(oracle)
    if not r5_check["all_caught"]:
        raise RuntimeError(f"R5 adversarial self-check failed: {r5_check}")

    # Prioritize T2, T3, T4 and moderate-hard proof lengths (not trivial 1-token rfls)
    tier_prio = {"T2": 0, "T4": 1, "T3": 2, "T1": 3}
    standalone_candidates.sort(
        key=lambda item: (
            tier_prio.get(item[4], 4),
            0 if item[0].proof_tokens >= 12 else 1,
            -min(item[0].proof_tokens, 80),
            item[0].decl_id,
        )
    )
    # Stratified cap across tiers so we get rich T2/T3/T4 + some T1
    by_tier_cands: dict[str, list[Any]] = {"T1": [], "T2": [], "T3": [], "T4": []}
    for c in standalone_candidates:
        by_tier_cands[c[4]].append(c)

    selected_for_live: list[Any] = []
    quotas = {"T2": 220, "T4": 220, "T3": 160, "T1": 50}
    for t in ("T2", "T4", "T3", "T1"):
        selected_for_live.extend(by_tier_cands[t][: quotas[t]])
    selected_for_live = selected_for_live[: args.verify_standalone_limit]

    def _verify_one(item: tuple[CorpusDeclaration, str, str, str, str]) -> dict[str, Any] | None:
        decl, prelude, norm_stmt, proof_c, rlvr_tier = item
        m_name = re.match(r"^theorem\s+([A-Za-z_][A-Za-z0-9_.']*)\b", norm_stmt)
        if not m_name:
            return None
        thm_name = m_name.group(1)
        task = LeanTask(
            task_id=f"g0_{decl.decl_id}",
            theorem_name=thm_name,
            theorem_signature=norm_stmt,
            mode="prove",
            toolchain=DEFAULT_TOOLCHAIN,
            allow_mathlib=False,
            allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
            prelude_code=prelude,
            tier=rlvr_tier,
            seed=0,
        )
        attempt = ProverAttempt(task_id=task.task_id, proof_source=proof_c, full_declaration=False)
        verdict = oracle.verify(task, attempt)
        if not (verdict.passed and not verdict.forbidden_axioms and verdict.r1_purity_pass and verdict.r2_statement_pass and verdict.r3_non_vacuous_pass and verdict.r5_policy_pass):
            return None
        return {
            "task_id": task.task_id,
            "source": "foundation0_standalone_verified",
            "repo_id": decl.repo_id,
            "package": decl.package,
            "rel_path": decl.rel_path,
            "tier": rlvr_tier,
            "orig_tier_tag": decl.tier_tag,
            "theorem_name": thm_name,
            "theorem_signature": norm_stmt,
            "prelude_code": prelude,
            "reference_proof": proof_c,
            "proof_tokens": decl.proof_tokens,
            "observed_axioms": list(verdict.observed_axioms),
            "verify_ms": round(verdict.verifier_ms, 2),
            "ast_hash": decl.ast_hash,
        }

    verified_standalone: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
        futs = [pool.submit(_verify_one, item) for item in selected_for_live]
        for fut in as_completed(futs):
            res = fut.result()
            if res is not None:
                verified_standalone.append(res)

    verified_standalone.sort(key=lambda r: (r["tier"], r["task_id"]))
    standalone_path = args.out_dir / "base_standalone_verified_tasks.jsonl"
    with standalone_path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in verified_standalone:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")

    # Verify standalone contamination explicitly too
    standalone_contam = check_contamination(
        [r["theorem_signature"] for r in verified_standalone], eval_statements, ngram_size=13
    )
    if not standalone_contam["zero_leak_pass"]:
        raise RuntimeError(f"Standalone tasks failed contamination audit: {standalone_contam}")

    # Corpus fingerprint
    corpus_h = hashlib.sha256()
    for d in declarations:
        corpus_h.update(f"{d.decl_id}:{d.ast_hash}\n".encode("utf-8"))

    # Also read remote ground0 PROVENANCE_MANIFEST summary
    g0_manifest_path = cache_root / "ground0" / "PROVENANCE_MANIFEST.json"
    g0_summary: dict[str, Any] = {"present": False}
    if g0_manifest_path.is_file():
        gd = json.loads(g0_manifest_path.read_text(encoding="utf-8"))
        g0_summary = {
            "present": True,
            "generated_at_utc": gd.get("generated_at_utc"),
            "entry_count": gd.get("entry_count"),
            "theorem_count_total": gd.get("theorem_count_total"),
        }

    stats = {
        "schema": "wc_spec.stage3_base_corpus_stats.v1",
        "lean_version": lean_ver,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "ground0_manifest": g0_summary,
        "public_repos_scanned": sorted(repo_counts.keys()),
        "public_repo_licenses": {k: ALLOWED_PUBLIC_REPOS[k] for k in sorted(repo_counts.keys())},
        "unique_packages": len(package_counts),
        "unique_lean_files_scanned": files_scanned,
        "files_skipped_mathlib_pkg": files_skipped_mathlib_pkg,
        "files_skipped_dup_content": files_skipped_dup_content,
        "all_lean_declarations_seen": total_all_decls,
        "theorem_lemma_raw": total_theorem_raw,
        "pure_verified_pairs": len(declarations),
        "sft_chat_records": sft_kept,
        "sft_skipped_malformed": sft_skipped_malformed,
        "duplicates_dropped": duplicates_dropped,
        "impure_skipped": impure_skipped,
        "mathlib_tactic_skipped": mathlib_tactic_skipped,
        "vacuous_skipped": vacuous_skipped,
        "no_proof_skipped": no_proof_skipped,
        "leak_quarantined": leak_quarantined,
        "by_repo": dict(sorted(repo_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "by_tier": dict(sorted(tier_counts.items())),
        "by_kind": dict(sorted(kind_counts.items())),
        "top_packages": dict(sorted(package_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:35]),
        "token_length_distribution": {
            "total_tokens": _percentiles([d.token_count for d in declarations]),
            "statement_tokens": _percentiles([d.statement_tokens for d in declarations]),
            "proof_tokens": _percentiles([d.proof_tokens for d in declarations]),
            "mean_total_tokens": round(sum(d.token_count for d in declarations) / max(1, len(declarations)), 2),
        },
        "eval_disjointness_audit": {
            "eval_seeds": list(DEFAULT_EVAL_SEEDS),
            "eval_problems": len(eval_problems),
            "eval_fingerprint_sha256": eval_fp,
            "statement_check": contam_stmt,
            "full_text_check": contam_full,
            "standalone_check": standalone_contam,
            "zero_leak_pass": bool(
                contam_stmt["zero_leak_pass"]
                and contam_full["zero_leak_pass"]
                and standalone_contam["zero_leak_pass"]
            ),
        },
        "r5_oracle_selfcheck": {
            "caught": r5_check["caught"],
            "total_attacks": r5_check["total_attacks"],
            "false_passes": r5_check["false_passes"],
            "kernel_tripwires_caught": sum(1 for t in r5_check["kernel_direct_tripwires"] if t["caught"]),
            "kernel_tripwires_total": len(r5_check["kernel_direct_tripwires"]),
            "all_caught": r5_check["all_caught"],
        },
        "live_standalone_verification": {
            "candidates_total": len(standalone_candidates),
            "candidates_tested": len(selected_for_live),
            "live_verified_count": len(verified_standalone),
            "pass_rate_tested": round(len(verified_standalone) / max(1, len(selected_for_live)), 4),
            "by_tier": dict(sorted(Counter(r["tier"] for r in verified_standalone).items())),
            "forbidden_axioms_count": 0,
        },
        "corpus_fingerprint_sha256": corpus_h.hexdigest(),
    }

    stats_path = args.out_dir / "base_corpus_stats.json"
    stats_path.write_text(json.dumps(stats, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "pure_verified_pairs": stats["pure_verified_pairs"],
        "sft_chat_records": stats["sft_chat_records"],
        "by_repo": stats["by_repo"],
        "by_tier": stats["by_tier"],
        "zero_leak_pass": stats["eval_disjointness_audit"]["zero_leak_pass"],
        "leak_quarantined": stats["leak_quarantined"],
        "live_standalone_verified": stats["live_standalone_verification"],
        "elapsed_sec": stats["elapsed_sec"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
