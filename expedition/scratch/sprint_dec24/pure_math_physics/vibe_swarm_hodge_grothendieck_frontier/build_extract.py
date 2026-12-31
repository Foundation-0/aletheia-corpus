#!/usr/bin/env python3
"""Dev-tool (NOT a deliverable): extract toolkit functions from ORACLE DEV scripts
into verify_hg_frontier.py via AST, dropping test_*/main/print calls.
Usage: python3 build_extract.py <out.py> <src.py> <keep...> [--drop-prefix test_]"""
import ast
import sys


def extract(src_fn, keep_names, drop_prefixes=("test_",)):
    src = open(src_fn).read()
    tree = ast.parse(src)
    lines = src.splitlines(keepends=True)
    out = []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            nm = node.name
            if not keep_names and any(nm.startswith(p) for p in drop_prefixes):
                continue
            if keep_names and nm not in keep_names:
                continue
            seg = "".join(lines[node.lineno - 1:node.end_lineno])
            out.append(seg)
        elif isinstance(node, ast.Assign):
            # keep simple module-level constant assignments (HALF = ..., ONE = ...)
            seg = "".join(lines[node.lineno - 1:node.end_lineno])
            out.append(seg)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            continue  # header provides imports
        elif isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            continue  # docstrings
        # skip everything else (main guards, if __name__, expresssions)
    return "\n".join(out)


class StripPrints(ast.NodeTransformer):
    def visit_Expr(self, node):
        if isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name) and node.value.func.id == "print":
            return ast.copy_location(ast.Pass(), node)
        return node


def strip_prints(src_text):
    tree = ast.parse(src_text)
    tree = StripPrints().visit(tree)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


if __name__ == "__main__":
    out_fn = sys.argv[1]
    src_fn = sys.argv[2]
    keep = set(sys.argv[3].split(",")) if len(sys.argv) > 3 and sys.argv[3] else set()
    text = extract(src_fn, keep)
    text = strip_prints(text)
    with open(out_fn, "w") as f:
        f.write(text)
    print("wrote %s (%d lines)" % (out_fn, text.count("\n")))
