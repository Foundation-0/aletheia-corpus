import json,re,pathlib
from collections import Counter,defaultdict
D=pathlib.Path(__file__).parent
root=D.parent
out=root/'MATH0_ERDOS_TRACKER_ISSUE.md'
full=(D/'tracker_full_uncompressed.md').read_text()
# Remove the disallowed branch path from the public draft. Its immutable SHA remains.
full=re.sub(r'\[expedition/all-n-dn-and-e8-folds\]\(https://github.com/Foundation-0/incentre-lattices/tree/expedition/all-n-dn-and-e8-folds\)', '[head revision](https://github.com/Foundation-0/incentre-lattices/commit/3675c28169109d184bf538853cbc730c5ab82a89)', full)
# Correct the exact scope of the positive-denominator study.
full=full.replace('The problem asks for distinct denominators for $n>2$.','The problem asks for distinct denominators for $n>2$. The submitted formal predicate and scans certify positive denominators; distinctness must be checked against that stronger formulation.')
full=full.replace('for an ordered positive triple','for a positive triple with $x$ the least denominator')
full=full.replace('The general odd-circuit fiber estimate gives density', 'With $L$ the largest odd integer at most $n+1$, the general odd-circuit bound is $\\alpha_4/4^n\\le1/2-1/(2L)+\\min(2^n,(n+1)^2)/(2L\\cdot2^n)+1/2^{n+1}$. This gives density')
full=full.replace('Independent check count 8,208, upstream oracle 14 groups and 68 cuts.', 'Independent check count 8,208, upstream oracle 14 groups and 68 cuts. Across the two return contributions and Rényi recheck the total is 88,855 independent checks (165 + 80,397 + 8,208 + 85), with 30 rejected mutations. The counts are historical local replays at the published revisions.')
full=full.replace('This is the known single integer counterexample to the three-power representation, with repetitions allowed.', 'This is Grechuk’s known single integer exclusion from prime-plus-at-most-three-power representations, with repetitions allowed.')
# Keep links grouped by problem in the appendix and all relevant PRs in the revision index.
pattern=re.compile(r'\[([^\]]+)\]\((https://[^)]+)\)')
def refstyle(s):
    urls={}
    def replace(m):
        label,url=m.groups()
        if url not in urls: urls[url]=f'r{len(urls)+1}'
        return f'[{label}][{urls[url]}]'
    converted=pattern.sub(replace,s)
    return converted.rstrip()+'\n\n'+'\n'.join(f'[{ref}]: {u}' for u,ref in urls.items())+'\n'
head, meta=full.split('## Pull request revision and check index',1)
head, cross=head.split('## Cross-repository and upstream collaboration',1)
cross,active=cross.split('## Active / next open targets',1)
start, detail=head.split('## Detailed per-problem breakdown',1)
# All rows keep the direct PR and branch links. Two primary files per row.
lines=start.splitlines()
for idx,line in enumerate(lines):
    if line.startswith('| [#'):
        cells=line.split(' | ')
        if len(cells)>=7:
            last=cells[-1]
            ls=pattern.findall(last)
            if len(ls)>2:
                cells[-1]=', '.join(f'[{label}]({url})' for label,url in ls[:1])+' · source index |'
            lines[idx]=' | '.join(cells)
start='\n'.join(lines)+'\n'
# Separate every primary mathematical artifact link into the additional index,
# preserve all theorem prose, PR links and a compact set of core source links.
appendix_sections=[]
short_sections=[]
for sec in re.split(r'\n(?=### \[#)',detail):
    if not sec.strip(): continue
    title=sec.splitlines()[0]
    pairs=pattern.findall(sec)
    # All proof files go to the exact-source index, grouped by problem.
    artifact_pairs=[]
    for label,url in pairs:
        if '/blob/' in url and ('Foundation-0/' in url or '0thernes/' in url):
            pair=(label,url)
            if pair not in artifact_pairs: artifact_pairs.append(pair)
    if artifact_pairs:
        appendix_sections.append(title+'\n\n'+', '.join(f'[{label}]({url})' for label,url in artifact_pairs)+'.')
    # Reduce repeated proof file lists in the issue body; retain a proof/report link
    # and a verifier/certificate link for each relevant group of files.
    newlines=[]
    for l in sec.splitlines():
        if l.startswith('**Proofs and reproduction.**') or l.startswith('**Formal evidence.**'):
            links=pattern.findall(l)
            if links:
                # Keep all first formal Lean files if multiple; otherwise primary proof + verifier/cert.
                if l.startswith('**Formal evidence.**'):
                    sel=[p for p in links if p[0].startswith(('Lean','notes'))]
                else:
                    sel=links[:1]+[p for p in links[1:] if 'verify' in p[0].lower() or 'cert' in p[0].lower() or p[0]=='check.py'][:2]
                l=l.split('** ',1)[0]+'** '+', '.join(f'[{label}]({url})' for label,url in sel)+'.'
        elif len(l)>1400:
            # Compress any long inline list of repeated artifacts after the substantive prose.
            blob_matches=list(re.finditer(r'\[([^\]]+)\]\((https://github.com/[^)]+/blob/[^)]+)\)',l))
            if len(blob_matches)>3:
                for m in reversed(blob_matches[3:]):
                    a,b=m.span()
                    if l[max(0,a-2):a]==', ':a-=2
                    l=l[:a]+l[b:]
        if l.startswith('**Proofs and reproduction.**') or l.startswith('**Formal evidence.**'):
            continue
        # The exact file list accompanies this issue. Remove duplicate artifact URLs from the narrative.
        l=re.sub(r'\[([^\]]+)\]\((https://github.com/(?:Foundation-0|0thernes)/[^)]+/blob/[^)]+)\)',r'\1',l)
        l=re.sub(r', \[([^\]]+)\]\(https://github.com/[^)]+/tree/[^)]+\)', '', l)
        newlines.append(l)
    sec='\n'.join(newlines)
    short_sections.append(sec)
# In the body the related contribution list links each PR with its scope,
# while the supplementary index carries all their primary sources.
cross_lines=cross.splitlines()
cross_artifacts=[]
for idx,l in enumerate(cross_lines):
    if not l.startswith('- '):continue
    blobs=list(re.finditer(r'\[([^\]]+)\]\((https://github.com/[^)]+/blob/[^)]+)\)',l))
    if blobs:
        prlinks=[x for x in pattern.findall(l) if '/pull/' in x[1]][:1]
        cross_artifacts.append('- '+', '.join(f'[{a}]({b})' for a,b in [*prlinks,*[(m.group(1),m.group(2)) for m in blobs]])+'.')
        # retain first related primary proof file, all PR/branch links and all prose
        for m in reversed(blobs[1:]):
            a,b=m.span()
            if l[max(0,a-2):a]==', ':a-=2
            l=l[:a]+l[b:]
        cross_lines[idx]=l
# Related source paths are in the source appendix. Keep the cross-repo PR links in this issue body.
for idx,l in enumerate(cross_lines):
    l=re.sub(r'\[([^\]]+)\]\((https://github.com/[^)]+/blob/[^)]+)\)',r'\1',l)
    l=re.sub(r', \[([^\]]+)\]\(https://github.com/[^)]+/tree/[^)]+\)', '', l)
    cross_lines[idx]=l
body=start+'\n## Detailed per-problem breakdown\n\n'+'\n\n'.join(short_sections)+'\n\n## Cross-repository and upstream collaboration\n'+'\n'.join(cross_lines)+'\n\n## Active / next open targets\n'+active
body+='\n\n## Source and revision index\n\nThe expanded per-problem proof file index and public PR revision/check register are attached to this issue directly below. The primary links in the table and each mathematical account are pinned independently.\n'
body=refstyle(body)
print('BODY',len(body),len(body.encode()))
if len(body)>65000:
    # Table should be scannable. Avoid duplicating entire reference lists from the details.
    s=body
    print('over limit prompting extra reduction')
# Keep every unique artifact in grouped source appendix and exact PR metadata in another.
appendix=refstyle('## Proof, verifier and certificate index\n\nExact public files at the revisions in the tracker. The numbered accounts in the issue body give their mathematical scope.\n\n'+'\n\n'.join(appendix_sections)+'\n\n## Related mathematical studies and public return contributions\n\n'+'\n'.join(cross_artifacts))
rev=refstyle('## Pull request revision and check index'+meta)
# Full draft in evidence for local review; published public text is the body and two indices.
(D/'tracker_full_uncompressed.md').write_text(full)
out.write_text(body)
(root/'MATH0_ERDOS_TRACKER_SOURCE_INDEX.md').write_text(appendix)
(root/'MATH0_ERDOS_TRACKER_REVISION_INDEX.md').write_text(rev)
print('SOURCE',len(appendix),'REVISION',len(rev))
