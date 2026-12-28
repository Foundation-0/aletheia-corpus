from pathlib import Path
import tempfile, subprocess,shutil,base64
with tempfile.TemporaryDirectory() as temp:
 root=Path(temp)
 rules=subprocess.check_output(['gh','api','repos/Moissanite-Labs/kernels/contents/.gitignore','--jq','.content'])
 (root/'.gitignore').write_bytes(base64.b64decode(rules))
 shutil.copytree('github_engine_pkg',root/'cuda/dory_v4_turbo')
 def git(*args):return subprocess.check_output(['git',*args],cwd=temp,text=True)
 git('init','-q','-b','main')
 git('add','--','cuda/dory_v4_turbo')
 files=git('diff','--cached','--name-only').splitlines()
 print(len(files),'staged in temporary local test')
 assert len(files)==19
 subprocess.run(['git','diff','--cached','--check'],cwd=temp,check=True)
