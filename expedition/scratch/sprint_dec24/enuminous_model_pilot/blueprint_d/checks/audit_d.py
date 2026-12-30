"""Audit every Python scope and direct internal call, and probe pre-CUDA branches."""
import argparse
import ast
import builtins
import contextlib
import inspect
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import pilot_d_stage1 as p

FILES = ("pilot_d_stage1.py", "zoo_replay_d.py")
PLACEHOLDER = object()


def signature_for(definition):
    arguments = definition.args
    positional = arguments.posonlyargs + arguments.args
    no_default = len(positional) - len(arguments.defaults)
    params = [
        inspect.Parameter(argument.arg, (inspect.Parameter.POSITIONAL_ONLY
                                          if i < len(arguments.posonlyargs)
                                          else inspect.Parameter.POSITIONAL_OR_KEYWORD),
                          default=inspect.Parameter.empty if i < no_default else PLACEHOLDER)
        for i, argument in enumerate(positional)
    ]
    if arguments.vararg is not None:
        params.append(inspect.Parameter(arguments.vararg.arg, inspect.Parameter.VAR_POSITIONAL))
    params.extend(inspect.Parameter(argument.arg, inspect.Parameter.KEYWORD_ONLY,
                                    default=inspect.Parameter.empty if default is None else PLACEHOLDER)
                  for argument, default in zip(arguments.kwonlyargs, arguments.kw_defaults, strict=True))
    if arguments.kwarg is not None:
        params.append(inspect.Parameter(arguments.kwarg.arg, inspect.Parameter.VAR_KEYWORD))
    return inspect.Signature(params)


def call_operands(arguments, keywords):
    args, kwargs = [], {}
    for item in arguments:
        if isinstance(item, ast.Starred):
            p.require(isinstance(item.value, (ast.Tuple, ast.List)), "dynamic splat in static internal call")
            args.extend([PLACEHOLDER] * len(item.value.elts))
        else:
            args.append(PLACEHOLDER)
    for key in keywords:
        p.require(key.arg is not None and key.arg not in kwargs, "dynamic or duplicate internal keyword")
        kwargs[key.arg] = PLACEHOLDER
    return args, kwargs


def function_name(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        return f"{node.value.id}.{node.attr}"
    return None


def audit_static(ruff):
    completed = subprocess.run([ruff, "check", "--isolated", "--no-cache", "--output-format=json",
                                "--select", "F821,F822,F823", *FILES],
                               cwd=HERE, check=False, capture_output=True, text=True)
    p.require(completed.returncode in (0, 1), completed.stderr)
    unresolved = json.loads(completed.stdout)
    trees = {name: ast.parse((HERE / name).read_bytes(), filename=name) for name in FILES}
    functions = {name: {node.name: node for node in ast.walk(tree)
                        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))}
                 for name, tree in trees.items()}
    records, bare_asserts, hazards, mismatches = {}, [], [], []
    for name, tree in trees.items():
        defs = {local: signature_for(node) for local, node in functions[name].items()}
        if name == "zoo_replay_d.py":
            defs.update({f"p.{key}": signature_for(node) for key, node in functions[FILES[0]].items()})
        function_rows = {node.name: dict(line=node.lineno, last_line=node.end_lineno, name_loads=0,
                                         internal_calls_checked=0) for node in functions[name].values()}
        module_calls = 0
        total_loads = 0
        for node in ast.walk(tree):
            containing = [row for row in function_rows.values()
                          if row["line"] <= getattr(node, "lineno", 0) <= row["last_line"]]
            owner = max(containing, key=lambda row: row["line"], default=None)
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                total_loads += 1
                if owner is not None:
                    owner["name_loads"] += 1
            if isinstance(node, ast.Assert):
                bare_asserts.append((name, node.lineno))
            if not isinstance(node, ast.Call):
                continue
            called = function_name(node.func)
            if called == "json.loads" and any(function_name(part.func) in (
                    "subprocess.check_output", "subprocess.run") for part in ast.walk(node) if isinstance(part, ast.Call)):
                hazards.append((name, node.lineno))
            is_partial = called == "partial" and bool(node.args)
            target = function_name(node.args[0]) if is_partial else called
            if target not in defs:
                continue
            try:
                args, kwargs = call_operands(node.args[1:] if is_partial else node.args, node.keywords)
                bind = defs[target].bind_partial if is_partial else defs[target].bind
                bind(*args, **kwargs)
            except (TypeError, ValueError) as error:
                mismatches.append((name, node.lineno, target, str(error)))
            if owner is None:
                module_calls += 1
            else:
                owner["internal_calls_checked"] += 1
        records[name] = dict(sha256=p.file_hash(HERE / name), name_loads=total_loads, functions=function_rows,
                             function_count=len(function_rows), module_internal_calls_checked=module_calls)
    p.require(not any((unresolved, mismatches, bare_asserts, hazards)),
              f"static audit failed: {unresolved}, {mismatches}, {bare_asserts}, {hazards}")
    ruff_version = subprocess.check_output([ruff, "--version"], text=True).strip()
    return dict(files=records, unresolved_name_loads=0, signature_mismatches=0, bare_asserts=0,
                subprocess_stdout_json_hazards=0, name_resolver=ruff_version,
                signature_scope="all direct module/local/cross-script calls and partial bindings; callback execution in fixtures")


def no_torch_import(name, *args, **kwargs):
    if name == "torch" or name.startswith("torch."):
        raise RuntimeError("preflight attempted to import Torch")
    return IMPORT(name, *args, **kwargs)


IMPORT = builtins.__import__


def audit_branches():
    p.require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CUDA must be hidden")
    stage_calls = []
    fake = dict(status="STAGE_ENTRY_TEST")

    def gpu_boundary(started, tokens, base, inputs):
        p.require("torch" not in sys.modules and base["sha256"] == p.CFG["base"]["weight_sha256"]
                  and inputs["overlap_64bytes"] == 0 and tokens["cal"].shape == (32, 128),
                  "stage entered before full preflight")
        stage_calls.append(base)
        return fake

    with patch.object(builtins, "__import__", side_effect=no_torch_import):
        with patch.object(p, "run_stage1", side_effect=gpu_boundary), patch.object(sys, "argv", ["pilot", "--stage1"]):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                p.main()
            p.require(json.loads(out.getvalue()) == fake and len(stage_calls) == 1, "stage boundary probe failed")
        negative = {}
        with tempfile.TemporaryDirectory(prefix="lpi420-d-negative-") as directory:
            root = Path(directory)
            revision = root / p.CFG["base"]["revision"]
            revision.mkdir()
            xet = root / p.CFG["base"]["xet_blob_id"]
            bfloat16_fixture = b"CPU-only payload fixture"
            xet.write_bytes(bfloat16_fixture[:-1] + b"X")
            (revision / p.CFG["base"]["weight_file"]).symlink_to(xet)
            base_pin = p.CFG["base"]
            invalid = dict(base_pin, weight_sha256=p.digest(bfloat16_fixture))
            for flag in ("--dry-run", "--stage1"):
                with patch.object(p, "BASE", revision), patch.dict(p.CFG, base=invalid), \
                        patch.object(sys, "argv", ["pilot", flag]), patch.object(p, "run_stage1") as gpu:
                    try:
                        p.main()
                    except ValueError as error:
                        p.require(str(error) == "raw base weight SHA-256 drift" and gpu.call_count == 0,
                                  f"{flag}: negative control failed at wrong boundary")
                    else:
                        raise ValueError(f"{flag}: corrupt raw bytes accepted")
                negative[flag] = "REJECTED_RAW_SHA256_BEFORE_TORCH"
    p.require("torch" not in sys.modules, "Torch present during audit")
    return dict(shared_full_base_preflight="PASS", stage1_before_cuda_stub="PASS",
                corrupt_raw_checkpoint=negative, torch_imported=False,
                synthetic_folding_max_abs_diff=p.folding_check())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ruff", required=True)
    args = parser.parse_args()
    receipt = dict(status="PASS", static=audit_static(args.ruff), branches=audit_branches())
    print(p.canonical(receipt), end="")


if __name__ == "__main__":
    main()
