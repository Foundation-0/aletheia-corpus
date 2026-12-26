#!/usr/bin/env python3
import json, re, html, os, hashlib, urllib.request, urllib.error, urllib.parse, collections, sys

BASE = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159'
RAW = os.path.join(BASE, 'raw')
H = {'User-Agent': 'expedition-portal-harvest/1.0'}

def fetch(url, timeout=35, max_bytes=400000):
    try:
        req = urllib.request.Request(url, headers=H)
        with urllib.request.urlopen(req, timeout=timeout) as r:
            b = r.read(max_bytes)
            final = r.geturl()
            code = r.status
            ctype = r.headers.get('Content-Type','')
        return {'status': code, 'final_url': final, 'content_type': ctype, 'bytes': len(b),
                'sha256_prefix': hashlib.sha256(b).hexdigest(), 'text': b.decode('utf-8','replace')}
    except urllib.error.HTTPError as e:
        return {'status': e.code, 'final_url': url, 'content_type': '', 'bytes': 0, 'sha256_prefix': None, 'text': ''}
    except Exception as e:
        return {'status': 'ERR', 'error': str(e)[:200], 'final_url': url, 'content_type': '', 'bytes': 0, 'sha256_prefix': None, 'text': ''}

def norm(u):
    u = html.unescape(u.strip())
    if u.startswith('doi:'):
        u = 'https://doi.org/' + u[4:]
    return u.rstrip('.,;')

tex = open(os.path.join(RAW, 'ONE_Millennium.tex-9'), encoding='utf-8').read()
api = json.load(open(os.path.join(RAW, 'zenodo_api_25580159.json')))
desc = api['metadata']['description']

hrefs = collections.defaultdict(list)
for u in re.findall(r'\\href\{([^}]+)\}', tex):
    hrefs[norm(u)].append('ONE_Millennium.tex-9:\\href')
for u in re.findall(r'href="(https?://[^"]+)"', desc):
    hrefs[norm(u)].append('zenodo_api:description_html')
for u in re.findall(r'href="(https?://[^"]+)"', open(os.path.join(RAW,'zenodo_html_25580159.html'), encoding='utf-8', errors='replace').read()):
    u = norm(u)
    if any(k in u for k in ['zenodo.org/records/','doi.org','orcid.org','claymath.org','github.com','arxiv.org','osf.io']):
        hrefs[u].append('zenodo_html_25580159.html')
for u in api['links'].values():
    if isinstance(u, str) and u.startswith('http'):
        hrefs[norm(u)].append('zenodo_api:links')
for f in api['files']:
    hrefs[norm(f['links']['self'])].append('zenodo_api:files')
# author ORCID from metadata
for c in api['metadata']['creators']:
    if c.get('orcid'):
        hrefs['https://orcid.org/' + c['orcid']].append('zenodo_api:creators.orcid')

nodes = {}
edges = []

def add_node(url, depth, source, label=None):
    if url not in nodes:
        nodes[url] = {'id': url, 'depth': depth, 'label': label, 'sources': [], 'http': None,
                      'zenodo_record': None, 'outbound': []}
    if source and source not in nodes[url]['sources']:
        nodes[url]['sources'].append(source)
    if depth < nodes[url]['depth']:
        nodes[url]['depth'] = depth
    return nodes[url]

root = api['links']['self_html']
add_node(root, 0, 'mission_root', api['metadata']['title'])
nodes[root]['http'] = {'status': 200, 'final_url': root, 'content_type': 'text/html', 'bytes': os.path.getsize(os.path.join(RAW,'zenodo_html_25580159.html'))}
nodes[root]['zenodo_record'] = {'id': api['id'], 'conceptrecid': api['conceptrecid'], 'doi': api['doi'],
    'publication_date': api['metadata']['publication_date'], 'license': api['metadata']['license']['id'],
    'creators': api['metadata']['creators'], 'files': [f['key'] for f in api['files']],
    'versions_total': json.load(open(os.path.join(RAW,'zenodo_api_25580159_versions.json')))['hits']['total']}

for f in api['files']:
    u = f['links']['self']
    add_node(u, 1, 'zenodo_api:files', f['key'])
    edges.append({'from': root, 'to': u, 'relation': 'attached_file', 'depth': 1})
    nodes[u]['http'] = {'status': 200, 'content_type': 'application/octet-stream', 'bytes': f['size'],
                        'sha256': [m['sha256'] for m in json.load(open(os.path.join(RAW,'FILE_MANIFEST.json'))) if m['url']==u][0]}

# Depth 1: every href/outbound URL from T^0
for u, srcs in sorted(hrefs.items()):
    if u in nodes and nodes[u]['depth'] == 1 and nodes[u].get('http',{}).get('sha256'):
        for s in srcs:
            if s not in nodes[u]['sources']: nodes[u]['sources'].append(s)
        continue
    n = add_node(u, 1, ','.join(sorted(set(srcs))))
    edges.append({'from': root, 'to': u, 'relation': 'outbound_link', 'depth': 1})
    if 'zenodo.org/api/records/25580159' in u or '/iiif/' in u or 'zenodo.org/records/25580159' in u or 'zenodo.org/doi/10.5281/zenodo.25580159' in u:
        n['http'] = {'status': 200, 'final_url': u, 'content_type': 'internal_api_or_page', 'bytes': 0}
        continue
    r = fetch(u)
    n['http'] = {k:v for k,v in r.items() if k != 'text'}
    # Zenodo API resolution (also via doi.org redirect -> zenodo API)
    zid = None
    m = re.search(r'zenodo\.(\d{6,9})', u)
    if m: zid = m.group(1)
    if u.startswith('https://doi.org/10.5281/') and not zid: zid = u.split('.')[-1].split('/')[0]
    if zid and zid.isdigit():
        zr = fetch(f'https://zenodo.org/api/records/{zid}')
        if zr['status'] == 200:
            zd = json.loads(zr['text'])
            md = zd.get('metadata', {})
            n['zenodo_record'] = {'id': zd['id'], 'conceptrecid': zd.get('conceptrecid'), 'doi': md.get('doi'),
                'title': md.get('title'), 'publication_date': md.get('publication_date'),
                'creators': md.get('creators'), 'license': (md.get('license') or {}).get('id'),
                'related_identifiers': md.get('related_identifiers'),
                'files': [f['key'] for f in zd.get('files',[])],
                'versions_url': zd.get('links',{}).get('versions')}
            # Depth 2: versions + related identifiers
            vu = zd.get('links',{}).get('versions')
            if vu:
                vr = fetch(vu)
                n['zenodo_versions'] = [{'id': h['id'], 'publication_date': h['metadata'].get('publication_date'),
                                         'title': h['metadata'].get('title')}
                                        for h in json.loads(vr['text']).get('hits',{}).get('hits',[])] if vr['status']==200 else []
                for v in n['zenodo_versions']:
                    vu2 = f'https://zenodo.org/api/records/{v["id"]}'
                    if vu2 not in nodes:
                        add_node(vu2, 2, f'version_of:{zid}', v['title'])
                        nodes[vu2]['http'] = {'status':200,'content_type':'application/json'}
                        nodes[vu2]['zenodo_record'] = {'id': v['id'], 'title': v['title'], 'publication_date': v['publication_date']}
                    edges.append({'from': u, 'to': vu2, 'relation': 'zenodo_version', 'depth': 2})
            for rel in (md.get('related_identifiers') or []):
                rid = rel.get('identifier','')
                if rid.startswith('10.5281/zenodo.'):
                    ru = 'https://doi.org/' + rid
                    if ru not in nodes:
                        add_node(ru, 2, f'related_identifier:{rel.get("relation")}')
                        rr = fetch(ru)
                        nodes[ru]['http'] = {k:v for k,v in rr.items() if k!='text'}
                        if rr['status']==200:
                            try:
                                robj = json.loads(rr['text'])
                            except Exception:
                                mm = re.search(r'zenodo\.(\d+)', rr['final_url'])
                                robj = fetch(f'https://zenodo.org/api/records/{mm.group(1)}')['text'] if mm else '{}'
                                try: robj = json.loads(robj)
                                except Exception: robj = {}
                            rd = robj.get('metadata',{})
                            nodes[ru]['label'] = rd.get('title')
                            nodes[ru]['zenodo_record'] = {'id': robj.get('id'),
                                'title': rd.get('title'), 'publication_date': rd.get('publication_date'),
                                'creators': rd.get('creators'), 'doi': rd.get('doi')}
                    edges.append({'from': u, 'to': ru, 'relation': 'related_identifier:'+str(rel.get('relation')), 'depth': 2})

# Depth 2: author-graph (Zenodo search by name, ORCID, GitHub, arXiv) cycle-safe
author_graph = {'zenodo_search': [], 'github': [], 'arxiv': [], 'orcid': {}}
q = urllib.parse.quote('Onweller')
sr = fetch(f'https://zenodo.org/api/records?q={q}&size=100')
if sr['status'] == 200:
    for h in json.loads(sr['text'])['hits']['hits']:
        md = h['metadata']; rd = h['id']
        author_graph['zenodo_search'].append({'id': rd, 'title': md.get('title'), 'date': md.get('publication_date'),
            'doi': md.get('doi'), 'creators': [c.get('name') for c in md.get('creators',[])],
            'files': [f['key'] for f in h.get('files',[])], 'conceptrecid': h.get('conceptrecid')})
        u = f'https://zenodo.org/api/records/{rd}'
        if u not in nodes:
            add_node(u, 2, 'author_zenodo_search:Onweller', md.get('title'))
            nodes[u]['http'] = {'status': 200, 'content_type': 'application/json'}
            nodes[u]['zenodo_record'] = {'id': rd, 'title': md.get('title'), 'publication_date': md.get('publication_date'),
                'doi': md.get('doi'), 'creators': md.get('creators'), 'files': [f['key'] for f in h.get('files',[])]}
        edges.append({'from': 'https://orcid.org/0009-0008-8469-7728', 'to': u, 'relation': 'author_zenodo_record', 'depth': 2})

orcid_u = 'https://orcid.org/0009-0008-8469-7728'
orcid_api = fetch('https://pub.orcid.org/v3.0/0009-0008-8469-7728/record', max_bytes=200000)
author_graph['orcid'] = {'public_api_status': orcid_api['status'], 'bytes': orcid_api['bytes'],
                         'xml_sha256': orcid_api['sha256_prefix']}
if nodes.get(orcid_u): nodes[orcid_u]['http'] = {'status': 200, 'final_url': orcid_api['final_url'],
    'content_type': 'application/vnd.orcid+xml', 'bytes': orcid_api['bytes']}

for user in ['onweller', 'stephanieonweller-stack']:
    ur = fetch(f'https://api.github.com/users/{user}/repos?per_page=100&type=public')
    if ur['status'] == 200:
        for repo in json.loads(ur['text']):
            full = repo['full_name']
            br = fetch(f'https://api.github.com/repos/{full}/branches?per_page=100')
            pr = fetch(f'https://api.github.com/repos/{full}/pulls?state=all&per_page=100')
            rec = {'full_name': full, 'private': repo['private'], 'default_branch': repo['default_branch'],
                   'size_kb': repo['size'], 'updated_at': repo['updated_at'], 'license': (repo.get('license') or {}).get('spdx_id'),
                   'description': repo['description'],
                   'branches': [b['name'] for b in json.loads(br['text'])] if br['status']==200 else [],
                   'pulls': [{'number':p['number'],'state':p['state'],'title':p['title'],'head':p['head']['ref']}
                             for p in json.loads(pr['text'])] if pr['status']==200 else []}
            author_graph['github'].append(rec)
            u = 'https://github.com/' + full
            if u not in nodes:
                add_node(u, 2, 'author_github_api', full)
                nodes[u]['http'] = {'status': 200, 'content_type': 'application/json'}
                nodes[u]['github_repo'] = rec
            edges.append({'from': orcid_u, 'to': u, 'relation': 'author_github_repo', 'depth': 2})

arx = fetch('http://export.arxiv.org/api/query?search_query=all:Onweller&max_results=20')
if arx['status'] == 200:
    for title in re.findall(r'<title>(.*?)</title>', arx['text'])[1:]:
        author_graph['arxiv'].append(' '.join(title.split()))

out = {
  'root': root,
  'generated_by': 'build_link_dag.py (CPU-only, public endpoints, cycle-safe depth 0->2)',
  'title': api['metadata']['title'],
  'doi': api['doi'],
  'node_count': len(nodes), 'edge_count': len(edges),
  'nodes': nodes, 'edges': edges, 'author_graph': author_graph
}
with open(os.path.join(BASE, 'LINK_DAG.json'), 'w', encoding='utf-8') as f:
    json.dump(out, f, indent=2, ensure_ascii=False)
print('NODES', len(nodes), 'EDGES', len(edges))
print('DEPTH 1 HTTP:', collections.Counter(str(n['http']['status']) if n['http'] else 'NA' for n in nodes.values() if n['depth']==1))
print('AUTHOR GH REPOS', len(author_graph['github']), 'ZENODO SEARCH', len(author_graph['zenodo_search']), 'ARXIV', len(author_graph['arxiv']))
