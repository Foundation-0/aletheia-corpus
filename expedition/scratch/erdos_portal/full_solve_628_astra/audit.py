import ast
from pathlib import Path
import re

for p in sorted(Path(".").rglob("*")):
    if p.name == "__pycache__" or p.suffix in (".pyc",".pyo"):
        raise ValueError(p)
    if p.suffix == ".py":
        for node in ast.walk(ast.parse(p.read_text())):
            if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                    and isinstance(node.value, (float,complex))):
                raise ValueError((p,node.lineno))
    if p.suffix in (".cpp",".rs",".lean"):
        if re.search(r"\b(?:float|double|f32|f64|assert|sorry|admit|native_decide)\b|(?<![.\w])\d+\.\d+|\b\d+[eE][+-]?\d+",p.read_text()):
            raise ValueError(p)
print("CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0")
