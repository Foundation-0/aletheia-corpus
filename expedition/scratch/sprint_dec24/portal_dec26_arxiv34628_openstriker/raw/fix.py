import difflib,subprocess as s,sys,shutil,tempfile
from pathlib import Path as P
base=P('os'); f='examples/worked_lp_dual_certificate/verify_dual.py';t='tests/test_scientist_toolkit.py'
ins='''    def test_lp_rejects_rounded_json_numbers(self):
        worked = ROOT / "examples" / "worked_lp_dual_certificate"
        source = (worked / "certificate.json").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "certificate.json"
            for before, after in [
                ('"31/2"', "15.5000000000000001"),
                ('"7"', "7.0000000000000001"),
                ('"1/2"', "0.50000000000000001"),
                ('"31/2"', "NaN"),
            ]:
                with self.subTest(token=after):
                    self.assertIn(before, source)
                    path.write_text(source.replace(before, after, 1), encoding="utf-8")
                    proc = subprocess.run(
                        [sys.executable, "-I", "-B", str(worked / "verify_dual.py"), str(path)],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(proc.returncode, 1)
                    self.assertIn("use a rational string", proc.stderr)

'''
add='''def reject_inexact_token(token: str):
    raise ValueError(f"Unexpected numeric token {token!r}, use a rational string")


'''
prior={k:(base/k).read_text() for k in (t,f)}
after={t:prior[t].replace('    def test_worked_lp',ins+'    def test_worked_lp'),f:prior[f].replace('def verify_certificate',add+'def verify_certificate').replace('json.loads(cert_path.read_text(encoding="utf-8"))','''json.loads(
        cert_path.read_text(encoding="utf-8"),
        parse_float=reject_inexact_token,
        parse_constant=reject_inexact_token,
    )''')}
P('decimal.patch').write_text(''.join(''.join(difflib.unified_diff(prior[k].splitlines(True),after[k].splitlines(True),'a/'+k,'b/'+k)) for k in [f,t]))
with tempfile.TemporaryDirectory(dir='.') as w:
 w=P(w);shutil.copytree(base,w,dirs_exist_ok=True)
 def run(log,cmd,ok=True):
  with open(log,'w') as o:r=s.run([sys.executable,'-B',*cmd],cwd=w,stdout=o,stderr=s.STDOUT)
  if (r.returncode==0)!=ok:raise ValueError(log)
 (w/t).write_text(after[t])
 run('red.log',['-m','unittest','discover','-s','tests','-k','lp_rejects'],False)
 (w/t).write_text(prior[t])
 s.run(['git','apply',str(P('decimal.patch').resolve())],cwd=w,check=True)
 run('green.log',['-m','unittest','discover','-s','tests','-v'])
 run('fixed-preflight.log',['tools/preflight_release.py','examples/worked_lp_dual_certificate'])
 for opt in [[],['-O'],['-Werror']]:
  for case in ['positive','decimal','string']:
   run('fixed-'+case+''.join(opt)+'.log',['-I',*opt,f,str(P('case-'+case+'.json').resolve())],case=='positive')
