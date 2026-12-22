#!/usr/bin/env python3
"""LPI-140 live delta sweep: formal-conjectures + atlas-lean. Batches all gh api calls."""
import json, subprocess, re, os, sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

BASE = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch'
wm_path = os.path.join(BASE, 'fc_atlas_watermark.json')
wm = json.load(open(wm_path)) if os.path.exists(wm_path) else {}
since = wm.get('generated') or wm.get('baseline') or '2026-12-18T14:00:00Z'
prev_open = {k: v.get('total_open_prs') for k, v in wm.get('repos', {}).items()}
now = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

REPOS = {'fc': 'google-deepmind/formal-conjectures', 'atlas': 'facebookresearch/atlas-lean'}
TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = {
    'Bell/Touchard/54767': r'bell|54767|touchard',
    'Fuss-Catalan': r'fuss[- ]?catalan',
    'supercongruences': r'supercongruence',
    '600-cell/H4/spherical/kissing': r'600[- ]?cell|\bH4\b|spherical design|kissing',
    'Leech/E8/lattice/Banaszczyk': r'leech|\bE8\b|lattice|banaszczyk|discrete gaussian',
    'Schur/resistance': r'schur|effective resistance',
    'Strassen/tensor rank': r'strassen|matrix multiplication|tensor rank',
    'Kerr/Penrose/Hawking': r'kerr|penrose|hawking|relativity',
    'Krawtchouk/Delsarte/Cerny': r'krawtchouk|delsarte|trifference|c[えe]rn[ýy]|cerny',
    'Fejer-Riesz/harmonic': r'fej[ée]r|riesz|discrete harmonic',
    'Farey/Stern-Brocot/Dedekind': r'farey|stern[- ]?brocot|dedekind|continued fraction',
    'Ramsey/Kneser/hypergraph': r'ramsey|kneser|hypergraph|transversal',
}

def gh(args):
    r = subprocess.run(['gh', 'api', '-X', 'GET'] + args, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)}: {r.stderr.strip()[:300]}")
    return json.loads(r.stdout)

def scan(text):
    """Return (target_hits, pillar_hits) found in text."""
    t = text or ''
    thits = sorted({int(m) for m in re.findall(r'#(\d+)', t) if int(m) in TARGETS} |
                   {int(m) for m in re.findall(r'\b(\d+)\b', t) if int(m) in TARGETS})
    phits = [name for name, pat in PILLARS.items() if re.search(pat, t, re.I)]
    return thits, phits

def process_repo(key, repo):
    out = {'repo': repo, 'commits': [], 'merged_prs': [], 'open_prs': [], 'errors': []}
    # 1. commits on main since baseline (list)
    try:
        clist = gh(['repos/%s/commits' % repo, '-f', 'sha=main', '-f', 'since=' + since, '-f', 'per_page=40'])
    except Exception as e:
        out['errors'].append(str(e)); clist = []
    def commit_detail(c):
        try:
            d = gh(['repos/%s/commits/%s' % (repo, c['sha'])])
            files = [f['filename'] for f in d.get('files', [])]
            msg = d['commit']['message']
            th, ph = scan(msg + '\n' + '\n'.join(files))
            return {'sha': c['sha'], 'short': c['sha'][:8],
                    'author': (c['commit']['author'] or {}).get('name'),
                    'date': c['commit']['author']['date'], 'message': msg.split('\n')[0],
                    'files': files, 'targets': th, 'pillars': ph}
        except Exception as e:
            return {'sha': c['sha'], 'short': c['sha'][:8], 'error': str(e),
                    'message': c['commit']['message'].split('\n')[0], 'files': [], 'targets': [], 'pillars': []}
    with ThreadPoolExecutor(max_workers=12) as ex:
        out['commits'] = list(ex.map(commit_detail, clist))
    # 2. merged PRs since baseline
    try:
        mres = gh(['search/issues', '-f', f'q=repo:{repo} is:pr is:merged merged:>={since}',
                   '-f', 'sort=updated', '-f', 'order=desc', '-f', 'per_page=40'])
        merged = mres.get('items', [])
    except Exception as e:
        out['errors'].append(str(e)); merged = []
    def merged_detail(pr):
        n = pr['number']
        try:
            files = [f['filename'] for f in gh(['repos/%s/pulls/%d/files' % (repo, n)])]
        except Exception:
            files = []
        prdata = pr.get('pull_request', {})
        text = (pr.get('title') or '') + '\n' + (pr.get('body') or '') + '\n' + '\n'.join(files)
        th, ph = scan(text)
        labels = [l['name'] for l in pr.get('labels', [])]
        return {'number': n, 'title': pr.get('title'), 'author': (pr.get('user') or {}).get('login'),
                'merged_at': prdata.get('merged_at') or pr.get('closed_at'),
                'labels': labels, 'files': files, 'targets': th, 'pillars': ph,
                'url': pr.get('html_url')}
    with ThreadPoolExecutor(max_workers=12) as ex:
        out['merged_prs'] = list(ex.map(merged_detail, merged))
    # 3. open PRs updated since baseline (fc: up to 100, atlas: up to 200)
    max_pages = 1 if key == 'fc' else 2
    try:
        first = gh(['search/issues', '-f', f'q=repo:{repo} is:pr is:open',
                    '-f', 'sort=updated', '-f', 'order=desc', '-f', 'per_page=100', '-f', 'page=1'])
        total_open = first.get('total_count', 0)
        items = list(first.get('items', []))
        for p in range(2, max_pages + 1):
            more = gh(['search/issues', '-f', f'q=repo:{repo} is:pr is:open',
                       '-f', 'sort=updated', '-f', 'order=desc', '-f', 'per_page=100', '-f', f'page={p}'])
            items.extend(more.get('items', []))
        open_list = []
        for pr in items:
            upd = pr.get('updated_at') or ''
            if upd < since:
                continue
            text = (pr.get('title') or '') + '\n' + (pr.get('body') or '')
            th, ph = scan(text)
            open_list.append({'number': pr['number'], 'title': pr.get('title'),
                              'author': (pr.get('user') or {}).get('login'),
                              'created_at': pr.get('created_at'), 'updated_at': upd,
                              'labels': [l['name'] for l in pr.get('labels', [])],
                              'targets': th, 'pillars': ph, 'url': pr.get('html_url')})
        out['open_prs'] = open_list
        out['total_open_prs'] = total_open
    except Exception as e:
        out['errors'].append(str(e))
    return out

with ThreadPoolExecutor(max_workers=2) as ex:
    results = dict(zip(REPOS.keys(), ex.map(lambda kv: process_repo(*kv), REPOS.items())))

raw = {'since': since, 'generated': now, 'repos': results}
json.dump(raw, open(os.path.join(BASE, 'delta_raw.json'), 'w'), indent=1)

# ---- watermark update ----
new_wm = {'baseline': wm.get('baseline', since), 'generated': now, 'previous_generated': wm.get('generated'), 'repos': {}}
for key, r in results.items():
    repo = r['repo']
    main_sha = None
    try:
        main_sha = gh(['repos/%s/commits/main' % repo, '-q', '.sha']) if False else None
    except Exception:
        pass
    # latest main sha: first commit in list if any, else keep old
    if r['commits']:
        main_sha = r['commits'][0]['sha']
    else:
        main_sha = wm.get('repos', {}).get(key, {}).get('latest_main_sha')
    merged_nums = [p['number'] for p in r['merged_prs'] if p.get('merged_at')]
    open_nums = [p['number'] for p in r['open_prs']]
    new_wm['repos'][key] = {
        'repo': repo,
        'latest_main_sha': main_sha,
        'latest_merged_pr': max(merged_nums) if merged_nums else wm.get('repos', {}).get(key, {}).get('latest_merged_pr'),
        'latest_open_pr': max(open_nums) if open_nums else wm.get('repos', {}).get(key, {}).get('latest_open_pr'),
        'total_open_prs': r.get('total_open_prs', wm.get('repos', {}).get(key, {}).get('total_open_prs')),
        'timestamp': now,
    }
new_wm['note'] = 'total_open_prs = true open PR count via search API (type:pr state:open)'
json.dump(new_wm, open(wm_path, 'w'), indent=2)

# ---- collision & high-signal scan ----
collisions, high_signal = [], []
def add_high(kind, repo, num, title, url, why, date):
    high_signal.append({'kind': kind, 'repo': repo, 'number': num, 'title': title,
                        'url': url, 'why': why, 'date': date})

for key, r in results.items():
    for c in r['commits']:
        if c.get('targets'):
            collisions.append({'repo': r['repo'], 'kind': 'commit', 'ref': c['short'], 'targets': c['targets'], 'title': c['message']})
        if c.get('pillars'):
            add_high('commit', key, c['short'], c['message'], f"https://github.com/{r['repo']}/commit/{c['sha']}", ', '.join(c['pillars']), c['date'])
    for p in r['merged_prs']:
        if p.get('targets'):
            collisions.append({'repo': r['repo'], 'kind': 'merged_pr', 'ref': f"#{p['number']}", 'targets': p['targets'], 'title': p['title']})
        if p.get('pillars') or p.get('targets'):
            add_high('merged_pr', key, f"#{p['number']}", p['title'], p['url'], ', '.join(p.get('pillars', [])) or 'TARGET', p.get('merged_at'))
    for p in r['open_prs']:
        if p.get('targets'):
            collisions.append({'repo': r['repo'], 'kind': 'open_pr', 'ref': f"#{p['number']}", 'targets': p['targets'], 'title': p['title']})
        if p.get('pillars') or p.get('targets'):
            add_high('open_pr', key, f"#{p['number']}", p['title'], p['url'], ', '.join(p.get('pillars', [])) or 'TARGET', p.get('updated_at'))

# de-dup high signal, rank: targets first, then merged_pr, then pillar count
high_signal.sort(key=lambda h: (0 if 'TARGET' in h['why'] else 1, 0 if h['kind'] == 'merged_pr' else 1, h['why'].count(',')))
top10 = high_signal[:10]

counts = {}
for key, r in results.items():
    counts[key] = {
        'new_commits': len(r['commits']),
        'new_merged_prs': len(r['merged_prs']),
        'new_updated_open_prs': len(r['open_prs']),
        'total_open_prs': r.get('total_open_prs'),
        'open_delta_vs_last': (r.get('total_open_prs', 0) - prev_open[key]) if prev_open.get(key) is not None and r.get('total_open_prs') is not None else None,
        'errors': r['errors'],
    }

summary = {'since': since, 'generated': now, 'counts': counts, 'collisions': collisions, 'top10': top10}
json.dump(summary, open(os.path.join(BASE, 'delta_summary.json'), 'w'), indent=1)
print(json.dumps(summary, indent=1)[:6000])
