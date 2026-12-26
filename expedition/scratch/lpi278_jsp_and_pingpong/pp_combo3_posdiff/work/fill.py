import hashlib
out=open('work/log/py1.txt').read().rstrip(); lean=open('work/log/lean436.txt').read().rstrip()
h=lambda f:hashlib.sha256(open(f,'rb').read()).hexdigest()
r="""| Command | Exit | Result |
|---|---|---|
| `python3 -I -B verify_posdiff.py` | 0 | ALL CHECKS PASSED |
| `python3 -I -O -B verify_posdiff.py` | 0 | identical output |
| `python3 -I -B -W error verify_posdiff.py` | 0 | identical output |
| Lean 4.36.0 (commit 611c117bfaf7) on `PosDiffBounds.lean` | 0 | 0 errors, 0 warnings |
| Lean 4.37.1 (commit 6be762c4573d) on `PosDiffBounds.lean` | 0 | 0 errors, 0 warnings, identical output |

The verifier needs the `certs/` directory beside it and takes about 7 seconds. It uses `int` and `Fraction` only, has no `assert`, and raises `RuntimeError` on failure.

Verifier output:

```
"""+out+"\n```\n\nLean axiom audit (standard axioms only):\n\n```\n"+lean+"\n```\n\nSHA-256:\n\n```\n"+"\n".join(h(f)+"  "+f for f in ["PosDiffBounds.lean","verify_posdiff.py"]+["certs/tree%d.txt"%n for n in range(2,7)])+"\n```"
s=open('REPORT_POSDIFF.md').read().replace("@@RECEIPTS@@",r)
open('REPORT_POSDIFF.md','w').write(s)
