from bs4 import BeautifulSoup
from urllib.parse import urlsplit
s = BeautifulSoup(open('raw/arxiv.html'),'html.parser')
for m in s.select('math'):
    m.replace_with(m.get('alttext') or m.get_text(' ',strip=True))
article = s.select_one('article') or s
with open('raw/arxiv_full_text.txt','w') as out:
    for tag in article.select('h1,h2,h3,h4,h5,p,.ltx_para,.ltx_eqn_table,.ltx_equation,.ltx_caption,.ltx_tabular,.ltx_bibitem'):
        if tag.find_parent(['td','th']) or any(tag.find_parent(class_=c) for c in ('ltx_eqn_table','ltx_equation','ltx_bibitem')): continue
        if tag.name=='p' and tag.parent.name not in ('div','section','blockquote'): continue
        if 'ltx_para' in tag.get('class',[]) and tag.find('p'): continue
        if 'ltx_tabular' in tag.get('class',[]):
            for row in tag.select('tr'):
                print(' | '.join(' '.join(cell.stripped_strings) for cell in row.find_all(['td','th'],recursive=False)),file=out)
        else: print(f'[{tag.get("id") or ""}]',' '.join(tag.stripped_strings),file=out)
with open('raw/arxiv_links.tsv','w') as out:
    for a in article.select('a[href]'):
        u=a['href']; h=urlsplit(u).netloc
        if h:
            ctx=a.find_parent(class_='ltx_bibitem'); print(ctx.get('id','') if ctx else '', ' '.join(a.stripped_strings),u,sep='\t',file=out)
