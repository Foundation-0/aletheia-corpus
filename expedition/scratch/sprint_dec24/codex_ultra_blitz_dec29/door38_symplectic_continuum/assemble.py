"""Regenerate the report from sealed study inputs in this directory."""
import subprocess
import sys
from pathlib import Path


def section(stem):
    return Path(stem+'.md').read_text(encoding='utf8').strip()


def run(script):
    return subprocess.check_output([sys.executable,'-I','-B','-W','error',script],text=True)


run('figure.py')
tables=run('tables.py').strip()
doc='\n\n'.join([section('overview'),section('theory'),section('experiments'),tables,
                  '## Spin and NLS models',section('fields'),section('extensions'),
                  section('entropy'),section('context'),section('reproduction')])
# Math delimiters for GitHub Markdown.
for token,rep in [(r'\(', '$'),(r'\)', '$'),(r'\[', '$$'),(r'\]', '$$')]:
    doc=doc.replace(token,rep)
Path('DOOR38_SYMPLECTIC_CONTINUUM_REPORT.md').write_text(doc+'\n',encoding='utf8')
