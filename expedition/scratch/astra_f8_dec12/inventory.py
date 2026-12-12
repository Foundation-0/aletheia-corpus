"""Link pinned commits to paths, branches, PRs and explicitly named issues."""
from pathlib import Path
from collections import defaultdict
import subprocess as sp
import re
base=Path(__file__).resolve().parent
def git(*args):
    return sp.check_output(["git",*args],text=True)
def read(d,f):
    return [r.split("\t") for r in (d/f).read_text().splitlines()]
for name in ("entry","exit","close"):
    d=base/name
    refs={r.split()[1]:r.split()[0] for r in (d/"refs").read_text().splitlines() if r.split()[1]!='origin'}
    prs={r[2]:r[0] for r in read(d,"open-pr.tsv")}
    since=defaultdict(list)
    for ref,sha in read(d,"branch-fresh.tsv"):
        since[ref].append(sha)
    with (d/"branch-summary.tsv").open("w") as out:
        print("ref","head","fresh_count","open_PR_same_head",sep="\t",file=out)
        for ref,sha in sorted(refs.items()):
            print(ref,sha,len(since[ref]),prs.get(sha,""),sep="\t",file=out)
    fresh={row[0]:row[1:] for row in read(d,"fresh.tsv")}
    if not set(since['origin/research'])<=set(fresh):
        raise ValueError('missing commit data')
    with (d/"research-map.tsv").open("w") as out:
        print("commit","date","subject","explicit_issue_or_PR","paths",sep="\t",file=out)
        for sha in sorted(since["origin/research"],key=lambda k:fresh[k][0],reverse=True):
            date,title=fresh[sha][:2]
            paths=git("diff-tree","--no-commit-id","--name-only","-r",sha).splitlines()
            print(sha,date,title,",".join(re.findall(r"#(\d+)",title)),",".join(paths),sep="\t",file=out)
    dirs=defaultdict(list)
    for ref,sha in sorted(refs.items()):
        if not ref.startswith("origin/review/") or not since[ref]:
            continue
        for path in git('diff','--name-only',git('merge-base',sha,refs['origin/main']).strip(),sha,"--","results","research").splitlines():
            if "/" not in path:continue
            key="/".join(path.split("/")[:2])
            if ref not in dirs[key]:
                dirs[key].append(ref)
    main=set(git("ls-tree","--name-only",refs["origin/main"]+":results").splitlines())
    with (d/"review-topics.tsv").open("w") as out:
        print("directory","in_main_under_same_slug","fresh_branches",sep="\t",file=out)
        for k,v in sorted(dirs.items()):
            print(k,k.split("/",1)[1] in main,",".join(v),sep="\t",file=out)
    print(name,len(since['origin/research']),len(dirs))

