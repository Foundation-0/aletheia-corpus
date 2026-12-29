#!/usr/bin/env python3
import json, subprocess, pathlib
ROOT = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math')
def api(path):
    p = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
    return json.loads(p.stdout) if p.returncode == 0 else {'error': p.stderr.strip()}
org = api('orgs/ProjectDXAI')
(ROOT / 'api_org_profile.json').write_text(json.dumps(org, indent=1))
repos = json.loads((ROOT / 'api_org_repos.json').read_text())
rows = []
for r in repos:
    name = r['name']
    branches = api(f'repos/ProjectDXAI/{name}/branches?per_page=100')
    pulls = api(f'repos/ProjectDXAI/{name}/pulls?state=open&per_page=100')
    issues = api(f'repos/ProjectDXAI/{name}/issues?state=open&per_page=100')
    commits = api(f'repos/ProjectDXAI/{name}/commits?per_page=1')
    rows.append({
        'name': name, 'private': r['private'], 'description': r['description'],
        'language': r['language'], 'license': (r.get('license') or {}).get('spdx_id'),
        'pushed_at': r['pushed_at'], 'created_at': r['created_at'], 'size_kb': r['size'],
        'stars': r['stargazers_count'], 'forks': r['forks_count'], 'homepage': r['homepage'],
        'topics': r['topics'], 'default_branch': r['default_branch'],
        'branches_total': len(branches) if isinstance(branches, list) else None,
        'non_default_branches': (len(branches) - 1) if isinstance(branches, list) else None,
        'branch_names': [b['name'] for b in branches] if isinstance(branches, list) else [],
        'open_prs': len(pulls) if isinstance(pulls, list) else None,
        'open_issues': len(issues) if isinstance(issues, list) else None,
        'head_commit': commits[0]['sha'] if isinstance(commits, list) and commits else None,
    })
(ROOT / 'ORG_REPOS_DETAIL.json').write_text(json.dumps({'org': org, 'repos': rows}, indent=1))
print('ORG:', {k: org.get(k) for k in ['login','name','description','blog','location','public_repos','followers','created_at']})
for r in rows:
    print(r['name'], '|', r['license'], '|', r['language'], '| pushed', r['pushed_at'], '| branches', r['branches_total'], 'nondefault', r['non_default_branches'], '| open PRs', r['open_prs'], '| issues', r['open_issues'], '|', r['description'])
