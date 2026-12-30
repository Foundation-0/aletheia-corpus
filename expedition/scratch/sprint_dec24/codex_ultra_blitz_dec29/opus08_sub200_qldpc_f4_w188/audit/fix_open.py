#!/usr/bin/env python3
"""Fix all bare open() calls -> with open() across verifier copies."""
import re, sys

FILES = [
    "opus08_verify.py",
    "audit/prA/verify_2bga_css_codes.py",
    "audit/prA/pkg/verify_2bga_css_codes.py",
    "audit/prA/test/verify_2bga_css_codes.py",
    "audit/prB/verify_f4_hsplit_sweep.py",
    "audit/prB/pkg/verify_f4_hsplit_sweep.py",
    "audit/prB/test/verify_f4_hsplit_sweep.py",
]

def fix_line(line):
    # Pattern: INDENT VAR = EXPR(open(ARGS)EXPR2)
    # We handle specific shapes seen in these files.
    stripped = line.rstrip("\n")
    indent = stripped[:len(stripped) - len(stripped.lstrip())]
    s = stripped.strip()

    # Shape A: t = open(path).read().split()
    m = re.match(r"^(\w+) = open\((.+)\)\.read\(\)\.split\(\)$", s)
    if m:
        var, args = m.groups()
        return (f"{indent}with open({args}) as f:\n"
                f"{indent}    {var} = f.read().split()\n")

    # Shape B: VAR = json.load(open(ARGS))
    m = re.match(r"^(\w+) = json\.load\(open\((.+)\)\)$", s)
    if m:
        var, args = m.groups()
        return (f"{indent}with open({args}) as f:\n"
                f"{indent}    {var} = json.load(f)\n")

    # Shape C: VAR = [json.loads(l) for l in open(ARGS)]
    m = re.match(r"^(\w+) = \[json\.loads\(l\) for l in open\((.+)\)\]$", s)
    if m:
        var, args = m.groups()
        return (f"{indent}with open({args}) as f:\n"
                f"{indent}    {var} = [json.loads(l) for l in f]\n")

    return line

for path in FILES:
    try:
        with open(path) as f:
            lines = f.readlines()
    except FileNotFoundError:
        print(f"SKIP (missing): {path}")
        continue
    out = []
    changed = 0
    for line in lines:
        # skip lines already inside a with-open we generated
        new = fix_line(line)
        if new != line:
            changed += 1
        out.append(new)
    with open(path, "w") as f:
        f.writelines(out)
    print(f"{path}: {changed} line(s) fixed")
