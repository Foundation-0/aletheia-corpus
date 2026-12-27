import ast
from pathlib import Path
from glob import glob
import subprocess
source = Path('triton_wd_csd_attn.py')
old = ast.dump(ast.parse(source.read_text()))
subprocess.run([glob('[REDACTED_SECRET:unix_home_path]/.cache/uv/archive-v0/*/bin/ruff')[0],'format','--isolated','--no-cache','--line-length','104',str(source)],check=True)
if old!=ast.dump(ast.parse(source.read_text())):
    raise ValueError("AST changed")
