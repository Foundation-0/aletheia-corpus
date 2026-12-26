"""Inventory literal public citations and follow content links two hops."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from html import unescape
from http.client import HTTPException
from html.parser import HTMLParser
import ipaddress
import json
from pathlib import Path
import re
import socket
import subprocess
from urllib.error import HTTPError, URLError
from urllib.parse import urljoin, urlsplit, urlunsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

ROOT = 'https://github.com/nrdxp/grounding-necessity'
URLS = re.compile(r'https?://[^\s<>{}\[\]"`\\]+')
SKIP_PARTS = {'.env', '.ssh', 'chabi', 'meta', 'login', 'signin', 'sign-in', 'signup'}
SKIP_SUFFIXES = ('.css', '.js', '.jpg', '.png', '.ico', '.svg', '.woff', '.woff2')
TRACKING = {'utm_source', 'utm_medium', 'utm_campaign', 'trk'}


def normalize(link, base=''):
    try:
        
        if any(c.isspace() for c in link):
            return None
        p = urlsplit(urljoin(base, unescape(link).rstrip('.,);')))
        if re.search(r'(^|&)(action|requTask|do|intent)=(upload|delete|submit|edit|share)', p.query, re.I):
            return None
        host = p.hostname
        if p.scheme not in ('http', 'https') or not host or p.username or p.password:
            return None
        if any(x.lower() in SKIP_PARTS or x.lower().startswith('.env.') for x in p.path.split('/')):
            return None
        query = '&'.join(x for x in p.query.split('&') if x.split('=')[0] not in TRACKING)
        path = p.path.rstrip('/') or '/'
        if host in ('doi.org', 'dx.doi.org'):
            return 'https://doi.org' + path.lower()
        if host == 'arxiv.org' and path.startswith('/abs/'):
            path = re.sub(r'v\d+$', '', path)
        return urlunsplit((p.scheme, p.netloc.lower(), path, query, ''))
    except ValueError:
        return None


def public(url):
    host = urlsplit(url).hostname
    if not host or '.' not in host:
        return False
    try:
        addresses = socket.getaddrinfo(host, None)
    except OSError:
        return False
    return all(ipaddress.ip_address(entry[4][0]).is_global for entry in addresses)


class PublicRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not normalize(newurl) or not public(newurl):
            raise URLError('nonpublic or excluded redirect')
        return super().redirect_request(req, fp, code, msg, headers, newurl)


class ContentLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = set()
        self.exclusions = []

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if tag in {'header', 'footer', 'nav', 'aside', 'script', 'style'}:
            self.exclusions.append(tag)
        if tag == 'meta' and attrs.get('name', '').lower() in {'citation_pdf_url', 'citation_doi'}:
            value = attrs.get('content', '')
            if attrs['name'].lower() == 'citation_doi' and value:
                value = 'https://doi.org/' + value
            self.links.add(value)
        if tag == 'a' and not self.exclusions:
            href = attrs.get('href') or ''
            if href and not href.startswith('#'):
                self.links.add(href)

    def handle_endtag(self, tag):
        if tag in self.exclusions:
            self.exclusions.remove(tag)


def request(url, method):
    if not public(url):
        raise URLError('unresolved or nonpublic address')
    req = Request(url, method=method, headers={'User-Agent': 'Public citation inventory/1.0'})
    return build_opener(PublicRedirect).open(req, timeout=12)


def inspect(url, expand):
    details = {}
    links = defaultdict(set)
    try:
        method = 'GET' if expand and not urlsplit(url).path.endswith(('.pdf', '.gz', '.zip')) else 'HEAD'
        try:
            response = request(url, method)
        except HTTPError as error:
            if method != 'HEAD' or error.code not in (405, 501):
                raise
            response = request(url, 'GET')
        with response as page:
            details.update(status=page.status, final_url=normalize(page.geturl()), type=page.headers.get_content_type())
            if expand and method == 'GET' and details['type'] == 'text/html' and not re.fullmatch(r'https://github.com/[^/]+/[^/]+', url):
                data = page.read(2_000_001)
                if len(data) > 2_000_000:
                    details['expansion'] = 'HTML exceeded 2 MB response limit'
                    return url, details, links
                page_text = data.decode('utf-8', 'replace')
                if re.search(r'<title[^>]*>\s*(Just a moment|Access Denied|Attention Required|Robot Check)', page_text, re.I):
                    details['expansion'] = 'challenge page; stopped'
                    return url, details, links
                parser = ContentLinks()
                parser.feed(page_text)
                for raw in parser.links:
                    link = normalize(raw, page.geturl())
                    if not link or urlsplit(link).path.endswith(SKIP_SUFFIXES):
                        continue
                    # Same-site publisher navigation is excluded. Preserve article,
                    # repository, citation, PDF, and other outward content links.
                    hostname, path = urlsplit(link).hostname, urlsplit(link).path
                    if hostname == urlsplit(page.geturl()).hostname and not re.search(r'/((abs|pdf|html|article|articles|doi|publication|paper|research|project|bibtex)/)|\.pdf$', path):
                        continue
                    links[link].add('landing-page content or citation metadata')
            if expand and normalize(page.geturl()) != normalize(url):
                links[details['final_url']].add('HTTP redirect destination')
    except HTTPError as error:
        details.update(status=error.code, final_url=normalize(error.geturl()), expansion='HTTP error; stopped')
    except (URLError, TimeoutError, OSError, HTTPException, ValueError) as error:
        details.update(status=None, expansion=f'{type(error).__name__}; stopped')
    return url, details, links


def direct_links():
    links = defaultdict(set)
    files = subprocess.check_output(['git','--git-dir=repo','rev-list','--objects','--all'],text=True)
    for row in files.splitlines():
        sha, _, path = row.partition(' ')
        if not path or path.split('/')[-1] in SKIP_PARTS:
            continue
        if subprocess.check_output(['git','--git-dir=repo','cat-file','-t',sha],text=True).strip() != 'blob':
            continue
        blob = subprocess.check_output(['git','--git-dir=repo','cat-file','blob',sha])
        if path.endswith('.pdf'):
            original = subprocess.run(['pdfinfo','-url','-'], input=blob, capture_output=True,check=True).stdout.decode()
        else:
            original = blob.decode('utf-8')
        for line_no, line in enumerate(original.splitlines(),1):
            matches = URLS.findall(line) + ['https://doi.org/' + doi for doi in re.findall(r'^\s*doi\s*=\s*\{([^}]+)',line)]
            for raw in matches:
                link = normalize(raw)
                if link:
                    location = f'{path}:PDF-p{line.split()[0]}' if path.endswith('.pdf') else f'{path}:{line_no}'
                    links[link].add(f'{location}@{sha[:12]}')
    for link, label in {
        'https://github.com/leanprover/lean4/releases/tag/v4.29.1':'lean-toolchain:1 release resolved from pin',
        'https://github.com/leanprover-community/riemann-hypothesis':'docs/paper.qmd:224 reference resolved from description',
        'https://nrd.sh':'public author profile blog',
        'https://github.com/claudepalmeragent/grounding-necessity':'public fork API',
        'https://github.com/nrdxp/predicate':'public author inventory keyword candidate',
        'https://github.com/nrdxp/rfc-evidence':'public author inventory keyword candidate',
        'https://github.com/nrdxp/nrdxp.dev':'public author inventory website source',
        'https://github.com/nrdxp/nrdxp.github.io':'public author inventory legacy website source',
    }.items():
        links[link].add(label)
    return links


def github_content(url, pins):
    path = urlsplit(url).path.strip('/')
    out = defaultdict(set)
    # Only public repositories that were identified independently in committed
    # source, the user inventory, or public repository metadata are expanded.
    check = subprocess.run(['gh','api',f'repos/{path}','--jq','.visibility'],capture_output=True,text=True,timeout=20)
    if check.returncode or check.stdout.strip() != 'public':
        return out, {'github_source': 'metadata did not confirm public visibility'}
    ref = pins.get(path.lower())
    files = ([('readme', 'README'), ('contents/lake-manifest.json','lake-manifest.json'),
              ('contents/lean-toolchain','lean-toolchain')] if path.lower() != 'nixos/nixpkgs' else [('readme','README')])
    if path.lower() == 'cyphrme/factoring-trust':
        for label in ('docs/paper-1/main.tex', 'docs/paper-1/references.bib'):
            files.append((f'contents/{label}', label))
    if path.lower() == 'nrdxp/rfc-evidence':
        for label in ('rfc_evidences_experiences.md', 'thread_responses.md'):
            files.append((f'contents/{label}', label))
    statuses = {}
    for endpoint, label in files:
        query = f'repos/{path}/{endpoint}' + (f'?ref={ref}' if ref else '')
        body = subprocess.run(['gh','api','-H','Accept: application/vnd.github.raw+json',query],capture_output=True,text=True,timeout=20)
        statuses[label] = 'read' if not body.returncode else ('404' if '404' in body.stderr else 'unavailable')
        if body.returncode:
            continue
        for index,line in enumerate(body.stdout.splitlines(),1):
            found = URLS.findall(line)
            found += ['https://doi.org/' + doi for doi in re.findall(r'^\s*doi\s*=\s*\{([^}]+)', line, re.I)]
            found += re.findall(r'\]\((/[^\s)]+)\)',line)
            if label == 'lean-toolchain' and ':' in line:
                repo, tag = line.strip().split(':',1)
                if '/' in repo:
                    found.append(f'https://github.com/{repo}/releases/tag/{tag}')
            for raw in found:
                link = normalize(raw, url)
                if link and not urlsplit(link).path.endswith(SKIP_SUFFIXES):
                    out[link].add(f'{label}:{index}' + (f'@{ref[:12]}' if ref else ''))
    return out, {'github_source': statuses, 'ref': ref or 'default branch at fetch'}


def main():
    direct = direct_links()
    direct.pop(ROOT,None)
    manifest = json.loads(Path('checkout/lake-manifest.json').read_text())
    pins = {urlsplit(pkg['url']).path.strip('/').lower():pkg['rev'] for pkg in manifest['packages']}
    pins['cyphrme/factoring-trust'] = '6d4a9286c5654efc96dae335b502561681cbed73'
    pins['claudepalmeragent/grounding-necessity'] = '1e8cddc0be3ffdbcded940f25774309461863f0c'

    def expand(url):
        url, details, links = inspect(url, True)
        if re.fullmatch(r'https://github.com/[^/]+/[^/]+',url):
            library, provenance = github_content(url, pins)
            details.update(provenance)
            for link, refs in library.items():
                links[link].update(refs)
        return url, details, links

    nodes = {ROOT:{'depth':0,'status':200,'ref':'1e8cddc0be3ffdbcded940f25774309461863f0c'}}
    dag, cross = [], []
    pending = set()
    with ThreadPoolExecutor(max_workers=12) as pool:
        for url, details, links in pool.map(expand, sorted(direct)):
            nodes[url] = {'depth':1, **details}
            dag.append({'from':ROOT,'to':url,'evidence':sorted(direct[url])})
            for target, refs in sorted(links.items()):
                edge = {'from':url,'to':target,'evidence':sorted(refs)}
                if target == ROOT or target in direct:
                    cross.append(edge)
                else:
                    dag.append(edge)
                    pending.add(target)
        for url, details, _ in pool.map(lambda u: inspect(u,False), sorted(pending)):
            nodes[url] = {'depth':2, **details}
    data = {'root':ROOT,'max_depth':2,'coverage':'Tracked historical git blobs, PDF annotations, DOI fields and identified public metadata; depth 1 follows public repository README, companion manuscript and bibliography, dependency manifests, selected author documents, or landing-page content. Depth 2 is observation only. Filters omit static assets, site navigation, credentials and nonpublic destinations. Paywalls and anti-bot responses remain gaps.',
            'counts':{'nodes':len(nodes),'edges':len(dag),'cross_links':len(cross),
                      'by_depth':dict(Counter(x['depth'] for x in nodes.values())),
                      'by_status':dict(Counter(str(x['status']) for x in nodes.values()))},
            'nodes':nodes,'edges':dag,'cross_links_pruned_from_dag':cross}
    Path('LINK_DAG.json').write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps(data['counts'],indent=2))


if __name__ == '__main__':
    main()
