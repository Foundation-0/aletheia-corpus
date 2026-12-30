"""Audit every Python module and every function, including GPU workers."""
import argparse
import ast
from collections import Counter
import inspect
import json
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CACHED_RUFF = Path("[REDACTED_SECRET:unix_home_path]/.cache/turbo.xi9lnQ5N/lint/bin/ruff")
FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)
UNKNOWN = object()


def signature(node):
    p = inspect.Parameter
    args = node.args
    params = []
    required = len(args.posonlyargs) + len(args.args) - len(args.defaults)
    for position, value in enumerate([*args.posonlyargs, *args.args]):
        kind = p.POSITIONAL_ONLY if position < len(args.posonlyargs) else p.POSITIONAL_OR_KEYWORD
        params.append(p(value.arg, kind, default=p.empty if position < required else None))
    if args.vararg:
        params.append(p(args.vararg.arg, p.VAR_POSITIONAL))
    for value, default in zip(args.kwonlyargs, args.kw_defaults, strict=True):
        params.append(p(value.arg, p.KEYWORD_ONLY, default=p.empty if default is None else None))
    if args.kwarg:
        params.append(p(args.kwarg.arg, p.VAR_KEYWORD))
    return inspect.Signature(params)


def arguments(node):
    positional, keywords = [], {}
    for arg in node.args:
        if isinstance(arg, ast.Starred):
            if not isinstance(arg.value, (ast.Tuple, ast.List)):
                return None
            positional.extend([UNKNOWN] * len(arg.value.elts))
        else:
            positional.append(UNKNOWN)
    for arg in node.keywords:
        if arg.arg is None:
            if not isinstance(arg.value, ast.Dict):
                return None
            for key in arg.value.keys:
                if not isinstance(key, ast.Constant) or type(key.value) is not str:
                    return None
                if key.value in keywords:
                    raise TypeError(f"duplicate argument {key.value}")
                keywords[key.value] = UNKNOWN
        else:
            if arg.arg in keywords:
                raise TypeError(f"duplicate argument {arg.arg}")
            keywords[arg.arg] = UNKNOWN
    return positional, keywords


def scope_definitions(statements, module=None):
    found = {}
    for node in statements:
        if isinstance(node, FUNCTIONS):
            found[node.name] = ("function", node)
        elif isinstance(node, ast.ClassDef):
            found[node.name] = ("class", node)
        elif isinstance(node, ast.ImportFrom) and node.module in (module or {}):
            for alias in node.names:
                found[alias.asname or alias.name] = module[node.module].get(alias.name, ("unknown", None))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in (module or {}):
                    found[alias.asname or alias.name] = ("module", module[alias.name])
    return found


class Calls(ast.NodeVisitor):
    def __init__(self, modules, file):
        self.modules = modules
        self.file = file
        self.scopes = []
        self.classes = []
        self.count = Counter()
        self.errors = []

    def resolve(self, expr):
        if isinstance(expr, ast.Name):
            return next((scope[expr.id] for scope in reversed(self.scopes) if expr.id in scope), ("unknown", None))
        if isinstance(expr, ast.Attribute):
            receiver, target = self.resolve(expr.value)
            if receiver == "module":
                return target.get(expr.attr, ("unknown", None))
            if receiver in ("object", "class"):
                name, method = scope_definitions(target.body).get(expr.attr, ("unknown", None))
                if name == "function" and receiver == "object":
                    return "method", method
                return name, method
        return "unknown", None

    def scoped(self, body, extra=None):
        local = scope_definitions(body, self.modules)
        local.update(extra or {})
        self.scopes.append(local)
        for statement in body:
            self.visit(statement)
        self.scopes.pop()

    def visit_Module(self, node):
        self.scoped(node.body)

    def visit_ClassDef(self, node):
        self.classes.append(node)
        self.scoped(node.body)
        self.classes.pop()

    def visit_FunctionDef(self, node):
        self.count["functions"] += 1
        locals_ = {name: ("unknown", None) for name in signature(node).parameters}
        if self.classes and "self" in locals_:
            locals_["self"] = ("object", self.classes[-1])
        self.visit(node.args)
        for decorator in node.decorator_list:
            self.visit(decorator)
        if node.returns is not None:
            self.visit(node.returns)
        self.scoped(node.body, locals_)

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_Lambda(self, node):
        self.count["functions"] += 1
        self.visit(node.args)
        self.scopes.append({name: ("unknown", None) for name in signature(node).parameters})
        self.visit(node.body)
        self.scopes.pop()

    def visit_Import(self, node):
        self.scopes[-1].update(scope_definitions([node], self.modules))

    visit_ImportFrom = visit_Import

    def visit_Assign(self, node):
        self.generic_visit(node)
        if isinstance(node.value, ast.Call):
            kind, target = self.resolve(node.value.func)
            if kind == "class":
                for name in node.targets:
                    if isinstance(name, ast.Name):
                        self.scopes[-1][name.id] = ("object", target)

    def visit_Assert(self, node):
        self.errors.append(f"{self.file}:{node.lineno}: removable assert")

    def visit_Call(self, node):
        kind, target = self.resolve(node.func)
        if kind in ("function", "method", "class"):
            offset = int(kind in ("class", "method"))
            if kind == "class":
                target = scope_definitions(target.body).get("__init__", ("unknown", None))[1]
            if target is not None:
                try:
                    values = arguments(node)
                    if values is None:
                        self.count["dynamic_internal_expansions"] += 1
                    else:
                        lst, kw = values
                        signature(target).bind(*([UNKNOWN] * offset + lst), **kw)
                        self.count["checked_internal_calls"] += 1
                except TypeError as error:
                    self.errors.append(f"{self.file}:{node.lineno}: {ast.unparse(node.func)}: {error}")
        self.generic_visit(node)


def audit(ruff):
    files = sorted(ROOT.rglob("*.py"))
    trees = {path: ast.parse(path.read_bytes(), filename=str(path)) for path in files}
    modules = {path.stem: scope_definitions(tree.body) for path, tree in trees.items()}
    counts, errors = Counter(), []
    for path, tree in trees.items():
        visitor = Calls(modules, path.relative_to(ROOT))
        visitor.visit(tree)
        counts.update(visitor.count)
        errors.extend(visitor.errors)
    ruff_output = subprocess.run([ruff, "check", "--isolated", "--no-cache", "--select", "F821,F822,F823",
                                  "--output-format", "concise", *(str(path) for path in files)],
                                 text=True, capture_output=True, check=False, timeout=30)
    if ruff_output.returncode != 0:
        errors.append(ruff_output.stdout.strip() + ruff_output.stderr.strip())
    all_functions = sum(isinstance(n, (*FUNCTIONS, ast.Lambda)) for tree in trees.values() for n in ast.walk(tree))
    if counts["functions"] != all_functions:
        errors.append(f"function traversal mismatch: {counts['functions']} != {all_functions}")
    return dict(files=len(files), errors=errors, total_issues=len(errors), **counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ruff", default=shutil.which("ruff") or str(CACHED_RUFF))
    args = parser.parse_args()
    result = audit(args.ruff)
    print(json.dumps(result, sort_keys=True))
    return int(bool(result["errors"]))


if __name__ == "__main__":
    sys.exit(main())
