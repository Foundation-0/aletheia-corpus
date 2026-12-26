import json
from pathlib import Path

receipt_dir = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_receipts")
names = [
    "RoaminS__qec-grassl-bounds-lean4.json",
    "lixiviant-ai__palomar-sharp-concentration-tails.json",
    "ianchan16384-ship-it__PalomarLeanKrzyz.json",
    "Wangzhonghan311__reinhardt16.json",
    "alexodas__TruncatedSieveFlux.json",
]

for name in names:
    p = receipt_dir / name
    data = json.loads(p.read_text())
    meta = data.get("metadata", {})
    sop9 = data.get("sop9", {})
    sop10 = data.get("sop10", {})
    print(f"=== {data.get('repo')} (sha256:{data.get('receipt_sha256')[:12]}) ===")
    print(f"  license={meta.get('license')} stars={meta.get('stargazers_count')} br={sop9.get('non_default_branch_count')} {[b.get('name') for b in sop9.get('non_default_branches', [])]} prs={sop9.get('open_pr_count')} {[(pr.get('number'), pr.get('title'), pr.get('state')) for pr in sop9.get('open_prs', [])]}")
    print(f"  author_repos_enumerated={sop10.get('author_repos_enumerated')} org_repos_enumerated={sop10.get('org_repos_enumerated')}")
    for a in sop10.get("authors", []):
        login = a.get("login")
        prof = a.get("profile", {})
        tot = prof.get("public_repos_total")
        repos = [r.get("name") for r in a.get("public_repos", [])]
        print(f"  author={login} total_pub={tot} enumerated={len(repos)} top={repos[:12]}")
        sibs = a.get("sibling_sop9_inspected", [])
        for s in sibs:
            if s.get("non_default_branches") or s.get("open_pr_count"):
                print(f"    sibling_active: {s.get('full_name')} br={len(s.get('non_default_branches', []))} prs={s.get('open_pr_count')}")
