set -eu
export PATH="[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/work/pandoc-3.8.3/bin:$PATH" GHCRTS='-M130m -A1m -F1.5' PYTHONDONTWRITEBYTECODE=1 MALLOC_ARENA_MAX=2 WEIGHTS=0
cd "$F/wt"
pandoc --version | head -1
git rev-parse HEAD HEAD^{tree}
for s in check_readme_verification test_check_lean_docs check_lean_docs test_check_github_math 'check_github_math.py --changed-since 8b9b4119d' test_build_site 'build_site.py --base-url https://itsdavis.com/solved-conjectures/ --workers 2' 'check_site.py _site'; do
  echo "$s"; date -u
  if [[ "$s" != *.py* ]]; then s=$s.py;fi
  $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -c 'import runpy,sys,pathlib,resource,atexit
sys.argv=sys.argv[1:]
sys.path.insert(0,str(pathlib.Path("scripts").resolve()))
atexit.register(lambda:print("KiB self and max child",*(resource.getrusage(i).ru_maxrss for i in (0,-1))))
runpy.run_path(sys.argv[0],run_name="__main__")' scripts/$s
done
