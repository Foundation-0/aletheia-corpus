from pathlib import Path
from contextlib import redirect_stdout
import io
out=['; Exact linear arithmetic, independent checks of implications used in the text.','(set-logic QF_LRA)']
code=Path("audit_inequalities.py").read_text()+Path('exit_audit.py').read_text()
code=code.replace('    S.pop()', '''    out.extend(['; '+name,'(push 1)',S.sexpr(),'(check-sat)','(pop 1)'])
    S.pop()''')
exec(code)
Path('margins.smt2').write_text('\n'.join(out)+'\n')
