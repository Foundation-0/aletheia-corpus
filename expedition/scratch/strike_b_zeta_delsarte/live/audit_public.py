from pathlib import Path
import subprocess as sp, sys, re
wt=Path('/tmp/wt_math0_zeta_record')
base='projects/zeta-simple-or-double/'
def git(*args):return sp.check_output(['git','-C',str(wt),*args])
rx=re.compile(rb'''(?ix)
 /home/|/Users/|shahid|[.]riemannzeta/|[.]codex/|/tmp/wt_|[.]agents/|/Projects/expedition|
 jobToken|jobId|submissionId|session[.]json|submission_receipt|[a-z_]*token\b|authorization:|bearer\s|api[_-]?key|password|private\skey|client_secret|[a-z]+://[^/\s]*@|gh[pousr]_[a-z0-9]{15}|github_pat_|sk-[a-z0-9]{20}|AKIA[A-Z0-9]{16}|eyJ[A-Za-z0-9_-]{6,}\.[a-z0-9_-]+\.|
 SOP[-_0-9]|LPI[-_0-9]|EXP-Q|AUDIT-|CS-\d|W\d\d-|aletheia|track[ _-]?[0-9]+|strike_b|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-|\xe2\x80\x94|&mdash;''')
files=git('diff','--cached','--name-only','-z').decode().strip('\0').split('\0')
if not all(f.startswith(base) for f in files):sys.exit('unexpected path in index')
def check(n,buf):
 if rx.search(n.encode()+b'\n'+buf):sys.exit('check sensitive content in '+n)
for f in files:
 data=git('show',':'+f)
 if (wt/f).read_bytes()!=data:sys.exit('index differs from disk '+f)
 if not data or len(data)>100000:sys.exit('unexpected size '+f)
 check(f,data)
for extra in sys.argv[1:]:check(extra,Path(extra).read_bytes())
print(len(files),'index files and',len(sys.argv)-1,'extra files checked for paths, credentials, private IDs and dash punctuation.')
git('diff','--cached','--check')
