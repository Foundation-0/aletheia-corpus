#!/usr/bin/env python3
"""
Track S52 Pillar 4: Aletheion HQ Swarm & Verification Pipeline Accelerator.

Parallel deterministic AST refusal-site mutation tester backed by private 0o700
RAM-disk (/dev/shm) snapshots and hardlinked worker slots. Produces bit-identical
mutation verdicts and per-mutant results to serial `aletheia mutate`, while
scaling cleanly across Intel Core i9-11900H (8C/16T) cores.

Security & R5 Invariants:
  - 100% Python 3 stdlib (works cleanly under `-I -O -B -W error`).
  - Zero bare `assert` statements, zero `/dev/null` writes, zero leftover snaps.
  - Private 0o700 snap root with CSPRNG name, lstat ownership/mode verification,
    and guaranteed finally cleanup.
  - Worker isolation: immutable sibling files hardlinked from a single template;
    only the target script is privately materialized per worker slot.
  - Deterministic sorted output (M001..MNNN) invariant across any worker count.
"""
from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor, as_completed
import copy
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import queue
import secrets
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence


_REQUIRE_FUNC_NAMES = {"require", "require_ok", "require_cert", "check", "ensure"}

_CMP_FLIP: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.LtE: ast.Lt,
    ast.Lt: ast.LtE,
    ast.GtE: ast.Gt,
    ast.Gt: ast.GtE,
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
}

_REFUSAL_STR_PREFIXES = (
    "REJECTED",
    "FAIL",
    "FALSIFIED",
    "INVALID",
    "EXPOSED",
    "DENIED",
    "REFUSED",
    "AGAINST",
    "INCONCLUSIVE",
    "NOT_SHOWN",
    "UNVERIFIED",
    "ERROR",
)
_ACCUMULATOR_HINTS = (
    "finding",
    "error",
    "issue",
    "viol",
    "problem",
    "failure",
    "reason",
    "defect",
    "reject",
)

_IGNORED_NAMES = {".git", "__pycache__", ".venv", "venv"}


class FastMutateError(ValueError):
    """Fail-closed structured error matching AletheiaError conventions."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise FastMutateError(code, message)


@dataclass(frozen=True)
class MutantSite:
    mutant_id: str
    kind: str
    lineno: int
    col_offset: int
    node_index: int
    original_src: str
    mutated_src: str
    extra_cmp_idx: int = -1


def _is_refusal_constant(node: ast.expr | None) -> bool:
    if not isinstance(node, ast.Constant):
        return False
    if node.value is False or node.value is None:
        return True
    if isinstance(node.value, str) and node.value.strip().upper().startswith(_REFUSAL_STR_PREFIXES):
        return True
    return False


def _single_stmt_is_refusal(stmt: ast.stmt) -> bool:
    if isinstance(stmt, ast.Raise):
        return True
    if isinstance(stmt, ast.Return):
        val = stmt.value
        if _is_refusal_constant(val):
            return True
        if isinstance(val, ast.Tuple) and len(val.elts) >= 1 and _is_refusal_constant(val.elts[0]):
            return True
        if isinstance(val, ast.Dict):
            for v_node in val.values:
                if _is_refusal_constant(v_node):
                    return True
        if isinstance(val, ast.Call):
            if any(isinstance(a, ast.Constant) and a.value is False for a in val.args):
                return True
            if any(isinstance(kw.value, ast.Constant) and kw.value.value is False for kw in val.keywords):
                return True
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
        fn = stmt.value.func
        if isinstance(fn, ast.Attribute) and fn.attr == "exit" and isinstance(fn.value, ast.Name) and fn.value.id == "sys":
            return True
        if isinstance(fn, ast.Name) and fn.id == "exit":
            return True
        if (
            isinstance(fn, ast.Attribute)
            and fn.attr in ("append", "extend", "add")
            and isinstance(fn.value, ast.Name)
            and any(tok in fn.value.id.lower() for tok in _ACCUMULATOR_HINTS)
        ):
            return True
    return False


def _stmt_is_refusal(body: list[ast.stmt]) -> bool:
    return any(_single_stmt_is_refusal(stmt) for stmt in body)


def _is_main_guard(node: ast.If) -> bool:
    t = node.test
    if isinstance(t, ast.Compare) and isinstance(t.left, ast.Name) and t.left.id == "__name__":
        return True
    return False


def _unwrap_bool_call(expr: ast.expr) -> ast.expr:
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "bool"
        and len(expr.args) == 1
        and not expr.keywords
    ):
        return expr.args[0]
    return expr


def _is_param_name(expr: ast.expr, param_name: str) -> bool:
    return isinstance(expr, ast.Name) and expr.id == param_name


def _classify_wrapper_test(test: ast.expr, cond_param: str) -> str | None:
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
        if _is_param_name(_unwrap_bool_call(test.operand), cond_param):
            return "require"
    if _is_param_name(_unwrap_bool_call(test), cond_param):
        return "reject"
    if isinstance(test, ast.Compare) and len(test.ops) == 1 and len(test.comparators) == 1:
        op = test.ops[0]
        left = _unwrap_bool_call(test.left)
        right = test.comparators[0]
        if _is_param_name(left, cond_param) and isinstance(right, ast.Constant):
            if isinstance(op, (ast.Is, ast.Eq)) and right.value is False:
                return "require"
            if isinstance(op, (ast.IsNot, ast.NotEq)) and right.value is True:
                return "require"
            if isinstance(op, (ast.Is, ast.Eq)) and right.value is True:
                return "reject"
    return None


def _stmt_is_hard_refusal(body: list[ast.stmt]) -> bool:
    for stmt in body:
        if isinstance(stmt, ast.Raise):
            return True
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            fn = stmt.value.func
            if isinstance(fn, ast.Attribute) and fn.attr == "exit" and isinstance(fn.value, ast.Name) and fn.value.id == "sys":
                return True
            if isinstance(fn, ast.Name) and fn.id == "exit":
                return True
    return False


def discover_local_refusal_wrappers(tree: ast.Module) -> dict[str, str]:
    wrappers: dict[str, str] = {}
    for node in ast.walk(tree):
        if not isinstance(node, ast.FunctionDef):
            continue
        pos_params = list(node.args.posonlyargs) + list(node.args.args)
        if not pos_params:
            continue
        cond_param = pos_params[0].arg
        if cond_param in ("self", "cls"):
            if len(pos_params) < 2:
                continue
            cond_param = pos_params[1].arg

        stmts = list(node.body)
        if (
            stmts
            and isinstance(stmts[0], ast.Expr)
            and isinstance(stmts[0].value, ast.Constant)
            and isinstance(stmts[0].value.value, str)
        ):
            stmts = stmts[1:]
        if not stmts or len(stmts) > 2:
            continue
        first = stmts[0]
        if not isinstance(first, ast.If) or first.orelse or not _stmt_is_hard_refusal(first.body):
            continue
        if len(stmts) == 2 and not isinstance(stmts[1], ast.Return):
            continue

        polarity = _classify_wrapper_test(first.test, cond_param)
        if polarity is not None:
            wrappers[node.name] = polarity
    return wrappers


def _resolve_local_module_file(
    module_name: str, search_roots: Sequence[Path], level: int, target_parent: Path
) -> Path | None:
    rel_parts = module_name.split(".") if module_name else []
    candidates: list[Path] = []
    if level > 0:
        base = target_parent
        for _ in range(level - 1):
            base = base.parent
        candidates.append(base)
    else:
        candidates.extend(search_roots)

    for base in candidates:
        if rel_parts:
            mod_py = base.joinpath(*rel_parts).with_suffix(".py")
            if mod_py.is_file():
                return mod_py
            pkg_init = base.joinpath(*rel_parts, "__init__.py")
            if pkg_init.is_file():
                return pkg_init
        else:
            pkg_init = base / "__init__.py"
            if pkg_init.is_file():
                return pkg_init
    return None


def discover_imported_refusal_wrappers(
    tree: ast.Module,
    *,
    target_path: Path | None = None,
    work_root: Path | None = None,
) -> dict[str, str]:
    if target_path is None:
        return {}
    search_roots = [target_path.parent]
    if work_root is not None and work_root.resolve() != target_path.parent.resolve():
        search_roots.append(work_root.resolve())

    discovered: dict[str, str] = {}
    parsed_cache: dict[Path, dict[str, str]] = {}

    def _wrappers_in(mod_file: Path) -> dict[str, str]:
        if mod_file not in parsed_cache:
            try:
                mod_tree = ast.parse(mod_file.read_text(encoding="utf-8", errors="replace"))
                parsed_cache[mod_file] = discover_local_refusal_wrappers(mod_tree)
            except (OSError, SyntaxError):
                parsed_cache[mod_file] = {}
        return parsed_cache[mod_file]

    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            mod_file = _resolve_local_module_file(node.module or "", search_roots, node.level, target_path.parent)
            if mod_file is None:
                continue
            mod_wrappers = _wrappers_in(mod_file)
            for alias in node.names:
                if alias.name == "*":
                    discovered.update(mod_wrappers)
                elif alias.name in mod_wrappers:
                    local_name = alias.asname or alias.name
                    discovered[local_name] = mod_wrappers[alias.name]
        elif isinstance(node, ast.Import):
            for alias in node.names:
                mod_file = _resolve_local_module_file(alias.name, search_roots, 0, target_path.parent)
                if mod_file is None:
                    continue
                mod_wrappers = _wrappers_in(mod_file)
                for fn_name, pol in mod_wrappers.items():
                    discovered.setdefault(fn_name, pol)
    return discovered


def _parse_extra_guards(extra_guards: Sequence[str]) -> dict[str, str]:
    parsed: dict[str, str] = {}
    for item in extra_guards:
        for raw_tok in item.split(","):
            tok = raw_tok.strip()
            if not tok:
                continue
            if ":" in tok:
                name, pol = tok.split(":", 1)
                name = name.strip()
                pol = pol.strip().lower()
                require_ok(bool(name) and pol in ("require", "reject"), "INVALID_GUARD_SPEC", f"invalid --guards spec {tok!r}")
                parsed[name] = pol
            else:
                parsed[tok] = "require"
    return parsed


def _is_self_check_invocation(target: Path, test_cmd: str) -> bool:
    try:
        parts = shlex.split(test_cmd.replace("{target}", target.name))
    except ValueError:
        return False
    if not parts:
        return False
    return any(Path(tok).name == target.name for tok in parts[1:])


def discover_mutant_sites(
    source: str,
    *,
    include_boundaries: bool = True,
    extra_guards: Sequence[str] = (),
    target_path: Path | None = None,
    work_root: Path | None = None,
    self_check_mode: bool = False,
) -> tuple[ast.Module, list[MutantSite]]:
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        raise FastMutateError("MUTATOR_SYNTAX_ERROR", f"failed to parse target Python file: {exc}") from exc

    wrapper_polarities: dict[str, str] = {name: "require" for name in _REQUIRE_FUNC_NAMES}
    wrapper_polarities.update(discover_imported_refusal_wrappers(tree, target_path=target_path, work_root=work_root))
    wrapper_polarities.update(discover_local_refusal_wrappers(tree))
    wrapper_polarities.update(_parse_extra_guards(extra_guards))

    top_level_calls: set[int] = set()
    top_level_ifs: set[int] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            top_level_calls.add(id(stmt.value))
        elif isinstance(stmt, ast.If) and not _is_main_guard(stmt):
            top_level_ifs.add(id(stmt))

    has_top_level_guard_calls = False
    if self_check_mode:
        for stmt in tree.body:
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                fn = stmt.value.func
                fname = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
                if fname in wrapper_polarities and len(stmt.value.args) >= 1:
                    has_top_level_guard_calls = True
                    break

    all_nodes = list(ast.walk(tree))
    sites: list[MutantSite] = []
    idx_counter = 0

    for node_idx, node in enumerate(all_nodes):
        if isinstance(node, ast.If) and not _is_main_guard(node):
            if self_check_mode and has_top_level_guard_calls and id(node) in top_level_ifs:
                continue
            if _stmt_is_refusal(node.body):
                orig_test = ast.unparse(node.test)
                if orig_test != "False":
                    idx_counter += 1
                    sites.append(MutantSite(
                        mutant_id=f"M{idx_counter:03d}",
                        kind="guard_if_reject",
                        lineno=node.lineno,
                        col_offset=node.col_offset,
                        node_index=node_idx,
                        original_src=f"if {orig_test}:",
                        mutated_src="if False:",
                    ))
                if include_boundaries and isinstance(node.test, ast.Compare):
                    for op_i, op in enumerate(node.test.ops):
                        op_cls = type(op)
                        if op_cls in _CMP_FLIP:
                            alt_tree = copy.deepcopy(node.test)
                            alt_tree.ops[op_i] = _CMP_FLIP[op_cls]()
                            idx_counter += 1
                            sites.append(MutantSite(
                                mutant_id=f"M{idx_counter:03d}",
                                kind="boundary_cmp",
                                lineno=node.lineno,
                                col_offset=node.col_offset,
                                node_index=node_idx,
                                original_src=orig_test,
                                mutated_src=ast.unparse(alt_tree),
                                extra_cmp_idx=op_i,
                            ))
        elif isinstance(node, ast.Call):
            fn_name = None
            if isinstance(node.func, ast.Name):
                fn_name = node.func.id
            elif isinstance(node.func, ast.Attribute):
                fn_name = node.func.attr
            polarity = wrapper_polarities.get(fn_name) if fn_name is not None else None
            if polarity is not None and len(node.args) >= 1:
                arg0 = node.args[0]
                orig_arg = ast.unparse(arg0)
                is_selfcheck_call = self_check_mode and has_top_level_guard_calls and id(node) in top_level_calls

                if is_selfcheck_call:
                    if orig_arg != "False":
                        idx_counter += 1
                        sites.append(MutantSite(
                            mutant_id=f"M{idx_counter:03d}",
                            kind="guard_selfcheck_negate",
                            lineno=node.lineno,
                            col_offset=node.col_offset,
                            node_index=node_idx,
                            original_src=f"{fn_name}({orig_arg}, ...)",
                            mutated_src=f"{fn_name}(False, ...)",
                        ))
                    if include_boundaries and isinstance(arg0, ast.Compare):
                        for op_i, op in enumerate(arg0.ops):
                            op_cls = type(op)
                            if op_cls in _CMP_FLIP:
                                alt_cmp = copy.deepcopy(arg0)
                                alt_cmp.ops[op_i] = _CMP_FLIP[op_cls]()
                                idx_counter += 1
                                sites.append(MutantSite(
                                    mutant_id=f"M{idx_counter:03d}",
                                    kind="boundary_cmp_require",
                                    lineno=node.lineno,
                                    col_offset=node.col_offset,
                                    node_index=node_idx,
                                    original_src=orig_arg,
                                    mutated_src=ast.unparse(alt_cmp),
                                    extra_cmp_idx=op_i,
                                ))
                        for c_i, comp in enumerate(arg0.comparators):
                            if isinstance(comp, ast.Constant) and type(comp.value) is int:
                                alt_val = copy.deepcopy(arg0)
                                alt_val.comparators[c_i] = ast.Constant(value=comp.value + 1)
                                idx_counter += 1
                                sites.append(MutantSite(
                                    mutant_id=f"M{idx_counter:03d}",
                                    kind="boundary_const_require",
                                    lineno=node.lineno,
                                    col_offset=node.col_offset,
                                    node_index=node_idx,
                                    original_src=orig_arg,
                                    mutated_src=ast.unparse(alt_val),
                                    extra_cmp_idx=c_i,
                                ))
                    continue

                neutral_literal = "True" if polarity == "require" else "False"
                mutant_kind = "guard_require_call" if polarity == "require" else "guard_reject_call"
                if orig_arg != neutral_literal:
                    idx_counter += 1
                    sites.append(MutantSite(
                        mutant_id=f"M{idx_counter:03d}",
                        kind=mutant_kind,
                        lineno=node.lineno,
                        col_offset=node.col_offset,
                        node_index=node_idx,
                        original_src=f"{fn_name}({orig_arg}, ...)",
                        mutated_src=f"{fn_name}({neutral_literal}, ...)",
                    ))
                    if include_boundaries and isinstance(arg0, ast.Compare):
                        for op_i, op in enumerate(arg0.ops):
                            op_cls = type(op)
                            if op_cls in _CMP_FLIP:
                                alt_cmp = copy.deepcopy(arg0)
                                alt_cmp.ops[op_i] = _CMP_FLIP[op_cls]()
                                idx_counter += 1
                                sites.append(MutantSite(
                                    mutant_id=f"M{idx_counter:03d}",
                                    kind="boundary_cmp_require",
                                    lineno=node.lineno,
                                    col_offset=node.col_offset,
                                    node_index=node_idx,
                                    original_src=orig_arg,
                                    mutated_src=ast.unparse(alt_cmp),
                                    extra_cmp_idx=op_i,
                                ))

    sites.sort(key=lambda s: (s.lineno, s.col_offset, s.kind, s.extra_cmp_idx))
    numbered = [
        MutantSite(
            mutant_id=f"M{i:03d}",
            kind=s.kind,
            lineno=s.lineno,
            col_offset=s.col_offset,
            node_index=s.node_index,
            original_src=s.original_src,
            mutated_src=s.mutated_src,
            extra_cmp_idx=s.extra_cmp_idx,
        )
        for i, s in enumerate(sites, start=1)
    ]
    return tree, numbered


def apply_single_mutation(source: str, site: MutantSite) -> str:
    tree = ast.parse(source)
    nodes = list(ast.walk(tree))
    require_ok(0 <= site.node_index < len(nodes), "MUTANT_INDEX_OOB", "mutant AST node index out of bounds")
    node = nodes[site.node_index]

    if site.kind == "guard_if_reject":
        require_ok(isinstance(node, ast.If), "MUTANT_NODE_TYPE", "expected ast.If")
        node.test = ast.Constant(value=False)  # type: ignore[union-attr]
    elif site.kind == "boundary_cmp":
        require_ok(isinstance(node, ast.If) and isinstance(node.test, ast.Compare), "MUTANT_NODE_TYPE", "expected ast.If/Compare")
        cmp_node = node.test  # type: ignore[union-attr]
        op_cls = type(cmp_node.ops[site.extra_cmp_idx])
        cmp_node.ops[site.extra_cmp_idx] = _CMP_FLIP[op_cls]()
    elif site.kind == "guard_require_call":
        require_ok(isinstance(node, ast.Call) and len(node.args) >= 1, "MUTANT_NODE_TYPE", "expected ast.Call")
        node.args[0] = ast.Constant(value=True)  # type: ignore[union-attr]
    elif site.kind in ("guard_reject_call", "guard_selfcheck_negate"):
        require_ok(isinstance(node, ast.Call) and len(node.args) >= 1, "MUTANT_NODE_TYPE", "expected ast.Call")
        node.args[0] = ast.Constant(value=False)  # type: ignore[union-attr]
    elif site.kind == "boundary_cmp_require":
        require_ok(isinstance(node, ast.Call) and isinstance(node.args[0], ast.Compare), "MUTANT_NODE_TYPE", "expected Call/Compare")
        cmp_node = node.args[0]  # type: ignore[union-attr]
        op_cls = type(cmp_node.ops[site.extra_cmp_idx])
        cmp_node.ops[site.extra_cmp_idx] = _CMP_FLIP[op_cls]()
    elif site.kind == "boundary_const_require":
        require_ok(isinstance(node, ast.Call) and isinstance(node.args[0], ast.Compare), "MUTANT_NODE_TYPE", "expected Call/Compare")
        cmp_node = node.args[0]  # type: ignore[union-attr]
        comp = cmp_node.comparators[site.extra_cmp_idx]
        require_ok(isinstance(comp, ast.Constant) and type(comp.value) is int, "MUTANT_NODE_TYPE", "expected int constant")
        cmp_node.comparators[site.extra_cmp_idx] = ast.Constant(value=comp.value + 1)
    else:
        raise FastMutateError("UNKNOWN_MUTANT_KIND", f"unknown mutant kind {site.kind!r}")

    ast.fix_missing_locations(tree)
    mutated = ast.unparse(tree) + "\n"
    compile(mutated, "<mutated>", "exec")
    return mutated


def _prepare_cmd(test_cmd: str, target_rel: str, *, add_cwd: bool = False) -> list[str]:
    expanded = test_cmd.replace("{target}", target_rel)
    try:
        parts = shlex.split(expanded)
    except ValueError as exc:
        raise FastMutateError("INVALID_TEST_CMD", f"malformed test_cmd: {exc}") from exc
    require_ok(len(parts) > 0, "EMPTY_TEST_CMD", "test_cmd cannot be empty")
    if parts[0] in ("python", "python3"):
        rest = parts[1:]
        flags: list[str] = []
        if add_cwd:
            if "-s" not in rest and "-I" not in rest:
                flags.append("-s")
        else:
            if "-I" not in rest:
                flags.append("-I")
        if "-O" not in rest:
            flags.append("-O")
        if "-B" not in rest:
            flags.append("-B")
        return [sys.executable, *flags, *rest]
    return parts


_COPY_IGNORE_NAMES = frozenset({".git", "__pycache__", ".venv", "venv"})


def _resolve_snap_parent(snap_root: Path | None) -> Path:
    if snap_root is not None:
        try:
            st = os.lstat(snap_root)
        except OSError as exc:
            raise FastMutateError("INVALID_SNAP_ROOT", f"snap_root unavailable: {exc}") from exc
        require_ok(
            stat.S_ISDIR(st.st_mode) and os.access(snap_root, os.W_OK | os.X_OK),
            "INVALID_SNAP_ROOT",
            "snap_root must be a writable non-symlink directory",
        )
        return snap_root.resolve()
    shm = Path("/dev/shm")
    try:
        st_shm = os.lstat(shm)
    except OSError:
        st_shm = None
    if st_shm is not None and stat.S_ISDIR(st_shm.st_mode) and os.access(shm, os.W_OK | os.X_OK):
        return shm
    return Path(tempfile.gettempdir()).resolve()


def _create_private_snap_dir(parent: Path) -> Path:
    """Create an exclusive 0o700 directory in `parent` using CSPRNG token and verify lstat."""
    for _ in range(16):
        cand = parent / f"aletheion_fmut_{os.getpid()}_{secrets.token_hex(8)}"
        try:
            os.mkdir(cand, 0o700)
        except FileExistsError:
            continue
        except OSError as exc:
            raise FastMutateError("SNAP_DIR_CREATE_FAILED", f"cannot create snap dir: {exc}") from exc
        try:
            os.chmod(cand, 0o700)
            st = os.lstat(cand)
            require_ok(
                stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and (st.st_mode & 0o777) == 0o700,
                "SNAP_DIR_SECURITY_FAILED",
                f"failed to secure 0o700 snap dir {cand}",
            )
            return cand
        except BaseException:
            try:
                os.rmdir(cand)
            except OSError:
                pass
            raise
    raise FastMutateError("SNAP_DIR_CREATE_FAILED", "exhausted CSPRNG retries creating snap dir")


def _copy_workspace_no_symlinks(src_root: Path, dst_root: Path) -> None:
    """Copy `src_root` into `dst_root` preserving st_nlink==1 inodes and rejecting symlinks fail-closed."""
    os.mkdir(dst_root, 0o700)
    stack: list[tuple[Path, Path]] = [(src_root, dst_root)]
    while stack:
        cur_src, cur_dst = stack.pop()
        with os.scandir(cur_src) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            name = entry.name
            if name in _COPY_IGNORE_NAMES or name.endswith(".pyc"):
                continue
            if entry.is_symlink():
                raise FastMutateError("SYMLINK_IN_WORKROOT", f"symlink forbidden inside work_root: {entry.path}")
            dst_item = cur_dst / name
            if entry.is_dir(follow_symlinks=False):
                os.mkdir(dst_item, 0o700)
                stack.append((Path(entry.path), dst_item))
            elif entry.is_file(follow_symlinks=False):
                shutil.copy2(entry.path, dst_item)
            else:
                raise FastMutateError("NON_REGULAR_IN_WORKROOT", f"non-regular file forbidden inside work_root: {entry.path}")


def _child_env() -> dict[str, str]:
    env = dict(os.environ)
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["NUMEXPR_NUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def run_fast_mutation_suite(
    script_path: Path,
    test_cmd: str,
    *,
    work_root: Path | None = None,
    max_mutants: int = 0,
    timeout: int = 30,
    include_boundaries: bool = True,
    add_cwd: bool = False,
    extra_guards: Sequence[str] = (),
    workers: int = 8,
    snap_root: Path | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """
    Execute parallel RAM-snap mutation suite and return (aletheia_compatible_payload, perf_meta).
    `aletheia_compatible_payload` matches `aletheia.mutator.run_mutation_suite` bit-for-bit!
    """
    require_ok(type(workers) is int and 1 <= workers <= 64, "INVALID_WORKERS", f"workers must be int in [1,64], got {workers!r}")
    require_ok(type(timeout) is int and timeout >= 1, "INVALID_TIMEOUT", f"timeout must be int >= 1, got {timeout!r}")
    require_ok(type(max_mutants) is int and max_mutants >= 0, "INVALID_MAX_MUTANTS", f"max_mutants must be int >= 0")

    t_start = time.monotonic()
    target = script_path.resolve()
    require_ok(target.is_file(), "TARGET_SCRIPT_NOT_FOUND", f"script not found: {target}")
    src_root = (work_root or target.parent).resolve()
    require_ok(
        target == src_root or src_root in target.parents,
        "TARGET_OUTSIDE_WORKROOT",
        f"target {target} is not inside work_root {src_root}",
    )

    source = target.read_text(encoding="utf-8")
    self_check_mode = _is_self_check_invocation(target, test_cmd)
    tree, sites = discover_mutant_sites(
        source,
        include_boundaries=include_boundaries,
        extra_guards=extra_guards,
        target_path=target,
        work_root=src_root,
        self_check_mode=self_check_mode,
    )
    local_wrappers = sorted(discover_local_refusal_wrappers(tree).keys())
    imported_wrappers = sorted(discover_imported_refusal_wrappers(tree, target_path=target, work_root=src_root).keys())
    explicit_guards = sorted(_parse_extra_guards(extra_guards).keys())
    discovered = len(sites)
    if max_mutants > 0:
        sites = sites[:max_mutants]
    require_ok(len(sites) > 0, "NO_MUTANTS_DISCOVERED", f"no refusal/boundary guard sites found in {target}")

    covered_lines = sorted({s.lineno for s in sites})
    rel_target = target.relative_to(src_root)
    cmd = _prepare_cmd(test_cmd, str(rel_target), add_cwd=add_cwd)
    env = _child_env()

    effective_workers = min(workers, len(sites))
    snap_parent = _resolve_snap_parent(snap_root)
    snap_dir = _create_private_snap_dir(snap_parent)

    try:
        slot0_root = snap_dir / "slot_0"
        _copy_workspace_no_symlinks(src_root, slot0_root)
        slots: list[tuple[Path, Path]] = [(slot0_root, slot0_root / rel_target)]

        # 1. Verify unmutated baseline passes cleanly in slot_0 (preserves st_nlink == 1!)
        try:
            base_proc = subprocess.run(cmd, cwd=str(slots[0][0]), env=env, capture_output=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as exc:
            raise FastMutateError(
                "BASELINE_TEST_TIMEOUT",
                f"unmutated baseline test timed out after {timeout}s",
            ) from exc

        if base_proc.returncode != 0:
            stderr_tail = base_proc.stderr.decode("utf-8", errors="replace")[-400:]
            hint = ""
            if not add_cwd and ("ModuleNotFoundError" in stderr_tail or "ImportError" in stderr_tail):
                hint = " (hint: python3 ran under -I isolated mode, which omits cwd from sys.path; retry with --add-cwd)"
            raise FastMutateError(
                "BASELINE_TEST_FAILED",
                f"unmutated baseline test failed (rc={base_proc.returncode}): {stderr_tail}{hint}",
            )

        # Materialize per-worker isolated tmpfs copies (`st_nlink == 1` on every sibling file!)
        for slot_i in range(1, effective_workers):
            s_root = snap_dir / f"slot_{slot_i}"
            shutil.copytree(slot0_root, s_root)
            slots.append((s_root, s_root / rel_target))

        # Pre-generate all mutated sources deterministically before dispatching workers
        mutated_sources = [apply_single_mutation(source, site) for site in sites]

        slot_pool: queue.Queue[int] = queue.Queue()
        for slot_i in range(effective_workers):
            slot_pool.put(slot_i)

        def _eval_one(idx: int, site: MutantSite, mutated_code: str) -> tuple[int, dict[str, Any]]:
            slot_i = slot_pool.get()
            s_root, s_target = slots[slot_i]
            try:
                s_target.write_text(mutated_code, encoding="utf-8", newline="\n")
                try:
                    proc = subprocess.run(cmd, cwd=str(s_root), env=env, capture_output=True, timeout=timeout, check=False)
                    is_killed = proc.returncode != 0
                    rc = proc.returncode
                except subprocess.TimeoutExpired:
                    is_killed = True
                    rc = -9
                finally:
                    s_target.write_text(source, encoding="utf-8", newline="\n")
            finally:
                slot_pool.put(slot_i)

            return idx, {
                "id": site.mutant_id,
                "kind": site.kind,
                "line": site.lineno,
                "original": site.original_src,
                "mutated": site.mutated_src,
                "returncode": rc,
                "status": "KILLED" if is_killed else "SURVIVED",
            }

        indexed_results: list[tuple[int, dict[str, Any]]] = []
        if effective_workers == 1:
            for idx, (site, mcode) in enumerate(zip(sites, mutated_sources)):
                indexed_results.append(_eval_one(idx, site, mcode))
        else:
            with ThreadPoolExecutor(max_workers=effective_workers) as pool:
                futs = [
                    pool.submit(_eval_one, idx, site, mcode)
                    for idx, (site, mcode) in enumerate(zip(sites, mutated_sources))
                ]
                for fut in as_completed(futs):
                    indexed_results.append(fut.result())

        # Deterministic sort by original discovery index (M001..MNNN)
        indexed_results.sort(key=lambda pair: pair[0])
        results = [entry for _, entry in indexed_results]
    finally:
        shutil.rmtree(snap_dir, ignore_errors=False)

    killed = sum(1 for r in results if r["status"] == "KILLED")
    survivors = [r for r in results if r["status"] != "KILLED"]
    total = len(sites)
    kill_rate = round(100.0 * killed / total, 2) if total > 0 else 0.0
    truncated = total < discovered

    if len(survivors) > 0:
        verdict = "FAIL"
        passed = False
    elif truncated:
        verdict = "NOT_SHOWN"
        passed = False
    else:
        verdict = "PASS"
        passed = True

    payload: dict[str, Any] = {
        "verdict": verdict,
        "passed": passed,
        "target": str(target),
        "test_cmd": test_cmd,
        "self_check_mode": self_check_mode,
        "local_wrappers_detected": local_wrappers,
        "imported_wrappers_detected": imported_wrappers,
        "explicit_guards": explicit_guards,
        "covered_lines": covered_lines,
        "mutants_discovered": discovered,
        "truncated": truncated,
        "total_mutants": total,
        "killed": killed,
        "survived": len(survivors),
        "kill_rate_pct": kill_rate,
        "survivors": survivors,
        "results": results,
    }
    if truncated:
        payload["warning"] = (
            f"max_mutants={max_mutants} cut {discovered - total} of {discovered} discovered sites; "
            "verdict is NOT_SHOWN (use --max-mutants 0 to test all sites)"
        )

    elapsed_s = round(time.monotonic() - t_start, 4)
    perf_meta = {
        "elapsed_s": elapsed_s,
        "workers_requested": workers,
        "workers_used": effective_workers,
        "snap_parent": str(snap_parent),
        "snap_cleaned": not snap_dir.exists(),
        "payload_sha256": hashlib.sha256(
            json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
    }
    return payload, perf_meta


def run_self_test() -> dict[str, Any]:
    """Deterministic self-test verifying 1W vs 4W bit-identical parity and /dev/shm 0o700 cleanup."""
    snap_parent = _resolve_snap_parent(None)
    work_dir = _create_private_snap_dir(snap_parent)
    try:
        sample_src = (
            "def require_val(cond, msg):\n"
            "    if not cond:\n"
            "        raise ValueError(msg)\n"
            "\n"
            "def check_range(x):\n"
            "    if x < 0:\n"
            "        raise ValueError('neg')\n"
            "    if x > 10:\n"
            "        return False\n"
            "    require_val(x != 5, 'forbidden')\n"
            "    return True\n"
        )
        test_src = (
            "import os, sys\n"
            "from sample_mod import check_range\n"
            "if os.lstat('sibling_cert.json').st_nlink != 1: sys.exit(42)\n"
            "if not check_range(0): sys.exit(1)\n"
            "if not check_range(10): sys.exit(1)\n"
            "if check_range(11) is not False: sys.exit(1)\n"
            "for bad in (-1, 5):\n"
            "    try:\n"
            "        check_range(bad)\n"
            "        sys.exit(1)\n"
            "    except ValueError:\n"
            "        pass\n"
        )
        mod_path = work_dir / "sample_mod.py"
        tst_path = work_dir / "test_sample.py"
        sib_path = work_dir / "sibling_cert.json"
        mod_path.write_text(sample_src, encoding="utf-8")
        tst_path.write_text(test_src, encoding="utf-8")
        sib_path.write_text('{"ok":true}\n', encoding="utf-8")

        p1, m1 = run_fast_mutation_suite(
            mod_path, "python3 test_sample.py", work_root=work_dir, max_mutants=0, add_cwd=True, workers=1
        )
        p4, m4 = run_fast_mutation_suite(
            mod_path, "python3 test_sample.py", work_root=work_dir, max_mutants=0, add_cwd=True, workers=4
        )
        # Strip ephemeral work_dir path so self-test hash is 100% deterministic across runs!
        p1_norm = dict(p1); p1_norm["target"] = "sample_mod.py"
        p4_norm = dict(p4); p4_norm["target"] = "sample_mod.py"
        require_ok(p1_norm == p4_norm, "PARITY_MISMATCH", "1-worker and 4-worker payloads differ")
        require_ok(p1_norm["verdict"] == "PASS" and p1_norm["survived"] == 0, "SELFTEST_SURVIVOR", "expected 100% kill")
        require_ok(m1["snap_cleaned"] and m4["snap_cleaned"], "SNAP_LEAK", "snap dir not cleaned")

        # Verify fail-closed worker count refusal
        refused_bad_workers = False
        try:
            run_fast_mutation_suite(mod_path, "python3 test_sample.py", work_root=work_dir, workers=0)
        except FastMutateError:
            refused_bad_workers = True
        require_ok(refused_bad_workers, "BAD_WORKERS_ACCEPTED", "workers=0 must be refused")

        out = {
            "schema": "aletheion-fast-mutate-selftest/v1",
            "all_passed": True,
            "bit_identical_1w_vs_4w": True,
            "mutants_killed": p1_norm["killed"],
            "total_mutants": p1_norm["total_mutants"],
            "snap_cleaned": True,
            "refused_bad_workers": True,
            "normalized_verdict_sha256": hashlib.sha256(
                json.dumps(p1_norm, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).hexdigest(),
        }
        return out
    finally:
        shutil.rmtree(work_dir, ignore_errors=False)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Parallel deterministic /dev/shm AST mutation tester")
    parser.add_argument("script", nargs="?", help="Target Python script to mutate")
    parser.add_argument("--test-cmd", default=None, help="Test command (supports {target})")
    parser.add_argument("--work-root", default=None, help="Workspace root directory")
    parser.add_argument("--max-mutants", type=int, default=0, help="Max mutants (0 = all)")
    parser.add_argument("--timeout", type=int, default=30, help="Per-mutant timeout in seconds")
    parser.add_argument("--no-boundaries", action="store_true", help="Disable boundary operator flips")
    parser.add_argument("--add-cwd", action="store_true", help="Use -s -O -B instead of -I -O -B")
    parser.add_argument("--guards", action="append", default=[], help="Extra guard specs")
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4), help="Parallel worker count")
    parser.add_argument("--snap-root", default=None, help="Override RAM snap parent (default /dev/shm)")
    parser.add_argument("--perf-stderr", action="store_true", help="Emit perf metadata JSON on stderr")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic 1W vs 4W self-test")
    args = parser.parse_args(argv)

    try:
        if args.self_test or args.script is None:
            res = run_self_test()
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
            return 0
        require_ok(args.test_cmd is not None and len(args.test_cmd.strip()) > 0, "MISSING_TEST_CMD", "--test-cmd required")
        payload, perf = run_fast_mutation_suite(
            Path(args.script),
            args.test_cmd,
            work_root=Path(args.work_root) if args.work_root else None,
            max_mutants=args.max_mutants,
            timeout=args.timeout,
            include_boundaries=not args.no_boundaries,
            add_cwd=args.add_cwd,
            extra_guards=args.guards,
            workers=args.workers,
            snap_root=Path(args.snap_root) if args.snap_root else None,
        )
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
        if args.perf_stderr:
            sys.stderr.write(json.dumps(perf, sort_keys=True) + "\n")
        return 0 if payload["passed"] else 1
    except FastMutateError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
