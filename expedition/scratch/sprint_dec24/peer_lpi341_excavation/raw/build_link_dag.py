import hashlib
import json
import re
from collections import deque
from pathlib import Path
from urllib.parse import urlsplit

from bs4 import BeautifulSoup

raw = Path('raw')
destination = Path('../peer_silc_lpi341/LINK_DAG.json')
nodes = {}
relations = set()


def read(name):
    return json.loads((raw / name).read_text())


def add(url, kind, parent=None, relation=None, **meta):
    node = nodes.setdefault(url, {'id': url, 'kind': kind})
    node.update({key: value for key, value in meta.items() if value is not None})
    if parent and parent != url:
        relations.add((parent, url, relation))
    return url


def artifact_file(name):
    path = raw / name
    return {
        'local_path': f'../peer_lpi341_excavation/raw/{name}',
        'bytes': path.stat().st_size,
        'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
    }


zen_url = 'https://zenodo.org/records/18109461'
arxiv = 'https://arxiv.org/html/2610.39302v1'
peer = 'local:peer-thread'
sources = [zen_url, arxiv, peer]
zen = read('zenodo.json')
add(zen_url, 'working_paper', status=200, title=zen['metadata']['title'], **artifact_file('zenodo.html'))
for name, url, kind in [
    ('zenodo.json','https://zenodo.org/api/records/18109461','record_metadata'),
    ('zenodo_versions.json','https://zenodo.org/api/records/18109461/versions','versions'),
    ('zenodo_files','https://zenodo.org/api/records/18109461/files','file_inventory'),
    ('datacite.json','https://api.datacite.org/dois/10.5281/zenodo.18109461','doi_metadata'),
]:
    add(url,kind,zen_url,'metadata',status=200,**artifact_file(name))
add('https://doi.org/10.5281/zenodo.18109461','version_doi',zen_url,'has_doi')
add('https://doi.org/10.5281/zenodo.18109460','concept_doi',zen_url,'is_version_of')
relations.add(('https://doi.org/10.5281/zenodo.18109460',zen_url,'resolves_to_latest'))
for f in zen['files']:
    add(f['links']['self'],'attached_file',zen_url,'has_file',status=200,title=f['key'],checksum=f['checksum'],pages=104,**artifact_file('zenodo.pdf'))
kor = add('author:korobochka','author',zen_url,'authored_by',display_name='Korobochka',orcid_status='not supplied in Zenodo or DataCite',identity_scope='mononym and public handle from byline')
add('https://cirno.substack.com','author_site',kor,'self_link',status=200,**artifact_file('kor_sc'))
add('https://x.com/cirnosad','author_handle',kor,'byline_handle')
add('https://api.github.com/users/cirnosad','identity_probe',kor,'probe',status=404,identity_verified=False)
add('https://huggingface.co/api/users/cirnosad/overview','identity_probe',kor,'probe',status=404,identity_verified=False)
for idx in ('models','datasets','spaces'):
    add(f'https://huggingface.co/api/{idx}?author=cirnosad&limit=100','identity_probe',kor,'probe',status=200,returned=len(read(f'cirnosad_{idx}')),identity_verified=False)
query='https://zenodo.org/api/records?q=creators.name%3A%22Korobochka%22&size=25'
add(query,'identity_search',kor,'public_search',status=200,**artifact_file('kor_z_exact'))
for record in read('kor_z_exact')['hits']['hits']:
    if record['id'] != 18109461:
        add(f'https://zenodo.org/records/{record["id"]}','unconfirmed_namesake',query,'not_attributed',title=record['metadata']['title'])
for url in ('https://en.wikipedia.org/w/index.php?title=London_equations&oldid=1327053077','https://youtu.be/p08_KlTKP50'):
    add(url,'pdf_footnote',zen_url,'links_to')

add(arxiv,'preprint',status=200,title='Proving and Improving the Platonic Representation Hypothesis with JEPAs',version='v1',license='CC BY 4.0',**artifact_file('arxiv.html'))
for filename,url,kind in [
    ('arxiv_abs.html','https://arxiv.org/abs/2610.39302v1','abstract'),
    ('arxiv_latest','https://arxiv.org/abs/2610.39302','version_history'),
    ('arxiv.pdf','https://arxiv.org/pdf/2610.39302v1','paper_pdf'),
    ('arxiv_src','https://arxiv.org/src/2610.39302v1','tex_source'),
    ('openalex_paper','https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2610.39302','paper_index'),
    ('hf_paper','https://huggingface.co/papers/2610.39302','paper_index'),
]:
    add(url,kind,arxiv,'rendering_or_index',status=200,**artifact_file(filename))
gh_prh='https://github.com/galilai-group/prh-proof'
hf_demo='https://huggingface.co/spaces/galilai-group/prh_demo'
add(gh_prh,'github_repository',arxiv,'paper_code',revision='5f660895d370083eeecb6a8da86407835cf50ceb',license='MIT')
add(hf_demo,'space',arxiv,'paper_demo',revision=read('hf_demo')['sha'],private=False)
relations.add((hf_demo,gh_prh,'demo_code_origin'))
relations.add((hf_demo,arxiv,'paper_backlink'))
relations.add((gh_prh,hf_demo,'demo_backlink'))
relations.add((gh_prh,arxiv,'paper_backlink'))

authors = {
    'RandallBalestriero': ('Randall Balestriero','0000-0002-5692-4187','A5047293370','randall','https://randallbalestriero.github.io/','randall_home'),
    'ylecun': ('Yann LeCun','0000-0002-1992-2684','A5001226970','yann','http://yann.lecun.com/','yann_nyu'),
}
authors_meta={}
for login, (name, orcid, index_id, local, home, home_file) in authors.items():
    author=add(f'https://orcid.org/{orcid}','author',arxiv,'authored_by',display_name=name)
    add(f'https://pub.orcid.org/v3.0/{orcid}/person','author_identity',author,'orcid_record',status=200,**artifact_file(f'orcid_{local}'))
    local_works=f'{login.lower()}_orcid_works' if local=='yann' else 'randall_orcid_works'
    add(f'https://pub.orcid.org/v3.0/{orcid}/works','author_publications',author,'orcid_works',status=200,reported_total=len(read(local_works)['group']),**artifact_file(local_works))
    add(home,'author_site',author,'personal_site',status=200,**artifact_file(home_file))
    add(f'https://github.com/{login}','github_account',author,'public_account',status=200)
    add(f'https://huggingface.co/{login.lower()}','hf_account',author,'public_account',status=200)
    add(f'https://api.github.com/users/{login}/repos?per_page=100','github_listing',f'https://github.com/{login}','public_inventory',status=200,**artifact_file(f'{local}_gh'))
    items = read('works_A5047293370.json')['rows'] if local=='randall' else [row for filename in ('ylecun_openalex_first','ylecun_openalex_page2','ylecun_openalex_page3') for row in read(filename)['results']]
    index=add(f'https://openalex.org/{index_id}','author_index',author,'publications_index',works=len({i['id'] for i in items}))
    for item in items:
        location=item.get('primary_location') or {}
        add(item['id'],'indexed_work',index,'indexed_work',title=item['display_name'],year=item['publication_year'],doi=item['doi'],landing_page=location.get('landing_page_url'),publication_type=item.get('type'))
    for link in read(f'orcid_{local}').get('researcher-urls',{}).get('researcher-url',[]):
        add(link['url']['value'],'author_public_link',author,'orcid_link',title=link['url-name'])
    site=BeautifulSoup((raw/home_file).read_text(),'html.parser')
    for anchor in site.select('a[href]'):
        link=anchor['href']
        if re.match(r'https?://(?:arxiv\.org/(abs|search|find)/|scholar\.google\.com/citations\?|github\.com/)',link):
            if local=='yann' and 'theobdt' in link:
                continue
            add(link,'author_public_link',home,'site_link')
    add('https://amilabs.xyz/','affiliation',author,'affiliated_with',status=200,**artifact_file('ami_correct'))
    authors_meta[name]={'orcid':author,'openalex_works':len({i['id'] for i in items}),'orcid_public_work_groups':len(read(local_works)['group'])}

gh_group=add('https://github.com/galilai-group','github_org',gh_prh,'project_org',status=200)
hf_group=add('https://huggingface.co/galilai-group','hf_org',hf_demo,'space_org',status=200)
add('https://api.github.com/orgs/galilai-group/repos?per_page=100','github_listing',gh_group,'public_inventory',status=200,**artifact_file('galilai_gh'))
accounts = ['randallbalestriero','ylecun','galilai-group','brownu','CIANLabxBROWNUniv']
for org in read('randallbalestriero_users')['orgs']:
    add(f'https://huggingface.co/{org["name"]}','hf_org','https://huggingface.co/randallbalestriero','public_membership',title=org['fullname'])
for login in ('randallbalestriero','ylecun'):
    add(f'https://huggingface.co/api/users/{login}/overview','hf_public_profile',f'https://huggingface.co/{login}','public_profile',status=200,**artifact_file(f'{login}_users'))
hf_counts={}
for account in accounts:
    hf_counts[account]={}
    for family, kind in [('models','model'),('datasets','dataset'),('spaces','space')]:
        file=f'{account}_{family}'
        listing=add(f'https://huggingface.co/api/{family}?author={account}&limit=100','hf_listing',f'https://huggingface.co/{account}','public_inventory',status=200,**artifact_file(file))
        rows=[row for row in read(file) if row.get('private') is False]
        hf_counts[account][family]=len(rows)
        for row in rows:
            prefix='' if kind=='model' else family+'/'
            add(f'https://huggingface.co/{prefix}{row["id"]}',kind,listing,'lists',private=False,tags=row.get('tags'),gated=row.get('gated'),revision=row.get('sha'))

census=read('repo_census.json')
direct_parents = {
    'fastai/imagenette':arxiv,'minyoungg/platonic-rep':gh_prh,'dominik-schnaus/unpaired-rosetta':gh_prh,
    'lucas-maes/le-wm':'https://randallbalestriero.github.io/',
    'Leon-Leyang/curvature-tuning':'https://randallbalestriero.github.io/',
    'rbalestr-lab/lejepa':'https://arxiv.org/abs/2511.08544',
    'rmokady/CLIP_prefix_caption':'https://arxiv.org/abs/2111.09734',
}
for name, row in census.items():
    owner=name.split('/')[0]
    parent=f'https://github.com/{owner}'
    if parent not in nodes:
        parent=direct_parents.get(name,gh_prh)
    add(row['html_url'],'github_repository',parent,'public_repo_or_linked_code',
        private=False,default_branch=row['default_branch'],archived=row['archived'],fork=row['fork'],
        description=row['description'],
        branches=row['branches'],
        non_main_branches=[branch for branch in row['branches'].get('rows',[]) if branch['name']!='main'],
        open_prs=row['open_prs'])
    homepage=row['homepage']
    if homepage and urlsplit(homepage).scheme in ('http','https'):
        add(homepage,'repo_declared_homepage',row['html_url'],'homepage',access='declared link only')

add('https://github.com/galilai-group/stable-pretraining','github_repository',gh_prh,'dependency',paper_revision='ab836bf')
add('https://github.com/dominik-schnaus/unpaired-rosetta','github_repository',gh_prh,'dependency',paper_revision='fdfad84ea488f29702a61a455be71622c4ff5d49')
for asset_kind in ('datasets','models'):
    for asset in read('hf_demo').get(asset_kind,[]):
        prefix='datasets/' if asset_kind=='datasets' else ''
        add(f'https://huggingface.co/{prefix}{asset}',asset_kind[:-1],hf_demo,'listed_dependency',access='catalog link, weights/data not fetched')

nested=read('nested_fetch.json')
additional=read('additional_fetch.json')
for name, item in {**nested,**additional}.items():
    url=item['url']
    parent=arxiv
    if name.startswith(('prh_repo/','rosetta_readme','stable_readme')):
        parent=gh_prh if name.startswith('prh_repo/') else gh_prh
    elif name.startswith(('prh_space/','hf_demo','hf_real_discussions','hf_tree','hf_revisions','hf_discussions')):
        parent=hf_demo
    elif name.startswith(('kor_','zen_')):
        parent=kor if name.startswith('kor_') else zen_url
    elif name.startswith('dataset_cards/') or name.endswith(('_models','_datasets','_spaces')):
        parent=hf_group
    elif name.startswith('card_'):
        parent=hf_group
    elif name.startswith('orcid_'):
        parent='https://orcid.org/'+('0000-0002-5692-4187' if name.endswith('randall') else '0000-0002-1992-2684')
    local_evidence=artifact_file(name) if (raw/name).is_file() else {}
    add(url,'public_fetch',parent,'nested_fetch',**{k:v for k,v in item.items() if k != "url"},**{k:v for k,v in local_evidence.items() if k not in item})

add(peer,'peer_transcriptions',access='user-supplied transcriptions only',source_file='../PROMPT_peer_zenodo_arxiv_excavation.md')
for file in ('silc.png','1.png','2.jpeg','3.png','4.png'):
    add(f'local:peer-thread/{file}','peer_image',peer,'referenced_image',access='image bytes unavailable')
add('https://huggingface.co/datasets/roneneldan/TinyStories','dataset',peer,'reported_benchmark')
add('https://research.nvidia.com/labs/nemotron/dory2.0/','baseline',peer,'operator_comparison',status=200)
add('https://github.com/NVIDIA-NeMo/Automodel/blob/36c9e881558cefd040c3c9607bef8265b329b17f/nemo_automodel/components/models/dory2/gdp.py','baseline_source',peer,'verified_update',status=200,**artifact_file('dory_public_gdp.py'))
add('https://faculty.washington.edu/dbpengra/NMR/','operator_prior_art',peer,'rotating_frame_reference',status=200,**artifact_file('peer_nmr'))
add('https://epubs.siam.org/doi/10.1137/0910005','operator_prior_art',peer,'compact_wy_prior_art')
add('https://arxiv.org/abs/2502.10297','operator_prior_art',peer,'gdp_prior_art')
add('https://arxiv.org/abs/2611.12137','followup_preprint',arxiv,'postpublication_boundary')

bibs={'zenodo':[],'arxiv':[]}
text=(raw/'zenodo_pdf.txt').read_text().rsplit('References',1)[-1]
matches=list(re.finditer(r'^\s*\[(\d+)\]\s+',text,re.M))
for i,m in enumerate(matches):
    end=matches[i+1].start() if i+1<len(matches) else len(text)
    entry=re.sub(r'^\s*\d{3}\s*$','',text[m.end():end],flags=re.M)
    entry=' '.join(entry.split())
    idx=int(m[1])
    bibs['zenodo'].append({'number':idx,'citation':entry})
    for aid in re.findall(r'arXiv:\s*(\d{4}\.\d{5})',entry):
        add('https://arxiv.org/abs/'+aid,'bibliographic_paper',zen_url,'cites')
for line in (raw/'arxiv_full_text.txt').read_text().splitlines():
    m=re.match(r'\[(bib\.[^\]]+)\] \[(\d+)\] (.*)$',line)
    if not m: continue
    aid=re.search(r'arXiv:\s*(\d{4}\.\d{5})',m[3])
    entry={'number':int(m[2]),'citation':m[3].split(' Cited by:')[0],'anchor':arxiv+'#'+m[1]}
    if aid:
        entry['outbound']=add('https://arxiv.org/abs/'+aid[1],'bibliographic_paper',arxiv,'cites')
    bibs['arxiv'].append(entry)
for aid, item in read('cited_arxiv.json').items():
    url=item['url']
    parent=arxiv
    if aid=='2508.03908':
        parent=zen_url
    elif aid in ('2209.14778','2304.12210','2402.15555','2502.14819','2603.19312','2604.03208','2505.12477','2602.22617','2502.07783','2110.09485'):
        parent='https://randallbalestriero.github.io/'
    titles=item.get('title') or []
    add(url,'bibliographic_paper',parent,'public_bibliography_lookup',status=item.get('status'),display_title=titles[0] if titles else None,authors=item.get('author'))
    for link in item.get('direct_artifact_links',[]):
        if link in ('https://huggingface.co/docs/hub/spaces','https://huggingface.co/huggingface'):
            continue
        add(link,'bibliography_artifact',url,'paper_artifact')

# Build an acyclic traversal by assigning shortest distance from the three roots.
relations_all=sorted(relations)
outbound={}
for start,end,label in relations_all:
    if start not in nodes or end not in nodes:
        raise ValueError((start,end,label))
    outbound.setdefault(start,[]).append(end)
depth=dict.fromkeys(sources,0)
queue=deque(sources)
while queue:
    parent=queue.popleft()
    for child in outbound.get(parent,[]):
        if child not in depth:
            depth[child]=depth[parent]+1
            queue.append(child)
if set(nodes)!=set(depth):
    raise ValueError(f'unreachable nodes: {set(nodes)-set(depth)}')
edges=[]
cross_links=[]
for start,end,label in relations_all:
    edge={'from':start,'to':end,'relation':label}
    (edges if depth[start]<depth[end] else cross_links).append(edge)
for url, d in depth.items():
    nodes[url]['depth']=d

counts={
    'nodes':len(nodes),'edges':len(edges),'cross_links':len(cross_links),
    'github_repos':len(census),
    'github_repos_complete':sum(row['branches']['complete'] and row['open_prs']['complete'] for row in census.values()),
    'github_branches':sum(len(row['branches'].get('rows',[])) for row in census.values()),
    'github_non_main_branches':sum(branch['name']!='main' for row in census.values() for branch in row['branches'].get('rows',[])),
    'github_open_prs':sum(len(row['open_prs'].get('rows',[])) for row in census.values()),
    'zenodo_references':len(bibs['zenodo']),
    'arxiv_references':len(bibs['arxiv']),
    'hf_public_owner_census':hf_counts,
    'author_identity_and_index':authors_meta,
}
if [b['number'] for b in bibs['zenodo']]!=list(range(1,83)) or sorted(b['number'] for b in bibs['arxiv'])!=list(range(1,76)):
    raise ValueError('incomplete bibliography extraction')
out={
    'schema':'lpi341-link-dag-v1','snapshot_date':'2026-12-25','roots':sources,'counts':counts,
    'scope':{
        'github':'Public repos for the two verified author accounts and GalilAI, plus directly linked scientific repositories. Snapshot public branch refs and open PR listings; named default branches other than main count.',
        'papers':'Primary texts fully retrieved; primary bibliographies fully extracted; arXiv links resolved through public abstracts. OpenAlex author publication metadata indexed without claiming to have read every publication.',
        'huggingface':'Public namespace lists and direct model/dataset/Space dependencies. No gated or bulk weights/data.',
        'cross_links':'Edges within or back toward a traversal layer, including backlink cycles in the underlying web graph.',
        'access':'Unauthenticated public reads only; no CAPTCHA bypass; presence of a linked URL without fetch metadata means inventoried only.',
    },
    'nodes':[nodes[k] for k in sorted(nodes)],
    'edges':edges,'cross_links':cross_links,'bibliographies':bibs,
    'extra_repo_resolution':read('repo_extra_resolution.json'),
}
destination.parent.mkdir(parents=True,exist_ok=True)
destination.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(counts,indent=2))
