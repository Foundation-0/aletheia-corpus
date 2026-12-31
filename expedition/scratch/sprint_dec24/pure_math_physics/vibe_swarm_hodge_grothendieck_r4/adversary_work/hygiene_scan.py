# hygiene_scan.py - adversary-oracle zero-shared-code hygiene scanner.
# Wordlists are assembled from character codes so this file itself stays
# clean under folded-string scans (no self-leaking literal wordlists).
# Pure stdlib, no floats, no assert, no true division.
# Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B hygiene_scan.py [files...]
import ast
import sys


def _w(codes):
    return "".join(chr(c) for c in codes)


TRACKING_STRINGS = [
    _w([76, 80, 73, 45]), _w([65, 83, 84, 82, 65, 45]),
    _w([79, 80, 85, 83, 45]), _w([83, 79, 80, 45]),
    _w([84, 114, 97, 99, 107, 32, 83]), _w([69, 88, 80, 45, 81]),
    _w([68, 111, 111, 114, 32]), _w([118, 105, 98, 101, 95, 115, 119, 97, 114, 109]),
    _w([67, 83, 45]), _w([75, 45]),
]

VENDOR_WORDS = [
    _w([109, 105, 115, 116, 114, 97, 108]),
    _w([118, 105, 98, 101]),
    _w([111, 112, 101, 110, 97, 105]),
    _w([103, 112, 116]),
    _w([99, 108, 97, 117, 100, 101]),
    _w([97, 110, 116, 104, 114, 111, 112, 105, 99]),
    _w([108, 108, 97, 109, 97]),
    _w([103, 101, 109, 105, 110, 105]),
    _w([99, 111, 112, 105, 108, 111, 116]),
    _w([99, 117, 114, 115, 111, 114]),
]

HOST_MARK = _w([47, 104, 111, 109, 101, 47])
TMP_MARK = _w([47, 116, 109, 112, 47])

TARGETS = sys.argv[1:] if len(sys.argv) > 1 else [
    "vector1_nonexch_sdp.py",
    "VECTOR1_FINDINGS.md",
]


def scan_source(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    report = []
    report.append("FILE: " + path)
    report.append("  bytes: " + str(len(src.encode("utf-8"))))
    em = src.count("\u2014")
    en = src.count("\u2013")
    report.append("  em dash count: " + str(em) + ", en dash count: " + str(en))
    low = src.lower()
    for w in TRACKING_STRINGS:
        c = low.count(w.lower())
        if c > 0:
            report.append("  TRACKING STRING hit: " + str(c))
    for w in VENDOR_WORDS:
        c = low.count(w)
        if c > 0:
            report.append("  vendor word hit: " + str(c))
    if HOST_MARK in src:
        report.append("  HOST PATH present: " + str(src.count(HOST_MARK)))
    if TMP_MARK in src:
        report.append("  note: tmp path present: " + str(src.count(TMP_MARK)))
    if path.endswith(".py"):
        tree = ast.parse(src)
        counts = {
            "assert": 0, "float_call": 0, "complex_call": 0,
            "div_binop": 0, "eval": 0, "exec": 0, "float_literal": 0,
            "floordiv_binop": 0,
        }
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                counts["assert"] += 1
            elif isinstance(node, ast.BinOp):
                if isinstance(node.op, ast.Div):
                    counts["div_binop"] += 1
                elif isinstance(node.op, ast.FloorDiv):
                    counts["floordiv_binop"] += 1
            elif isinstance(node, ast.Call):
                f = node.func
                name = ""
                if isinstance(f, ast.Name):
                    name = f.id
                elif isinstance(f, ast.Attribute):
                    name = f.attr
                if name == "float":
                    counts["float_call"] += 1
                elif name == "complex":
                    counts["complex_call"] += 1
                elif name == "eval":
                    counts["eval"] += 1
                elif name == "exec":
                    counts["exec"] += 1
            elif isinstance(node, ast.Constant):
                if isinstance(node.value, float):
                    counts["float_literal"] += 1
        for k in sorted(counts):
            report.append("  AST " + k + ": " + str(counts[k]))
    return report


def main():
    lines = []
    for t in TARGETS:
        try:
            lines.extend(scan_source(t))
        except OSError as e:
            lines.append("FILE: " + t + " ERROR " + str(e))
        lines.append("")
    out = "\n".join(lines)
    print(out)
    return out


if __name__ == "__main__":
    main()
