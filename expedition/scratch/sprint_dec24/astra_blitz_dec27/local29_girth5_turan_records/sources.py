from pathlib import Path
from hashlib import sha256
import json
R=Path('refs')
S={}
def src(name,citation,url,scope,file=None,**kw):
 a={'citation':citation,'url':url,'accessed':'2026-12-27','scope':scope}
 if file:a['sha256']=sha256((R/file).read_bytes()).hexdigest()
 a.update(kw)
 S[name]=a
src('Goedgebeur','Jan Goedgebeur, Jorik Jooken, Gwenaël Joret and Tibo Van den Eede. Improved lower bounds on the maximum size of graphs with girth 5. arXiv:2508.05562v2, 22 September 2026. Tables 1, 7, 8 and footnote 1.',
 'https://arxiv.org/pdf/2508.05562v2','Direct lower bounds through 203. The unversioned paper had the same digest. The authors omitted the lower bounds attributed by Bong to an unavailable manuscript. This comparison includes them.', 'g.pdf',article='https://doi.org/10.1080/10586458.2026.2731953',data='https://github.com/AGT-Kulak/searchMaxSizeMinGirth/tree/main/resultGraphs',archives=[dict(file=name,sha256=sha256((R/('g.zip' if name=='iter2DownXtra_150.zip' else name)).read_bytes()).hexdigest()) for name in ['iter1UpXtra_150.zip','iter1DownXtra_150.zip','iter2UpXtra_150.zip','iter2DownXtra_150.zip']])
src('Bong','N. H. Bong. Some new upper bounds of ex(n;{C3,C4}). AKCE International Journal of Graphs and Combinatorics 14 (2017), 251–260. Table 1, p. 259. DOI 10.1016/j.akcej.2017.03.006.',
 'https://www.tandfonline.com/doi/pdf/10.1016/j.akcej.2017.03.006#page=10','The first number in each cell is the lower bound. The caption says n ≤ 210. The last visible cell is row 200, column 9. No extrapolation to 210. Read through the indexed PDF text. No underlying graph files verified.',doi='https://doi.org/10.1016/j.akcej.2017.03.006')
src('Marshall','Kim Marshall. Extremal Networks and Connectivity. University of Newcastle PhD thesis, 2011. Table 4.3, p. 44 and Tables B.1 and B.2.',
 'https://ndownloader.figshare.com/files/54385331','Table 4.3 extends through 209. The appendix stops at 200. Table B.2 concerns girth at least six.','m.pdf',record='https://openresearch.newcastle.edu.au/articles/thesis/Extremal_networks_and_connectivity/29001785')
src('Pullagurla','Aditya Reddy Pullagurla. New bounds and exact values in extremal graph theory, Ramsey theory and combinatorial design (computer-assisted). Version 3, 24 December 2026. Section 5, Tables 10 and 11 and Section 5.7.',
 'https://zenodo.org/records/25607898/files/new-bounds-and-exact-values.pdf','Unrefereed. Table 10 covers 191–201. The comparison also uses the archive counts for 187–190, 202 and 204–210. In the archive those last seven examples carry no priority claim. Graph6 edge totals were recounted.','pull.pdf',doi='https://doi.org/10.5281/zenodo.25607898',archive='https://zenodo.org/records/25607898/files/new-bounds-and-exact-values.zip',archive_sha256=sha256((R/'pull.zip').read_bytes()).hexdigest(),paths=['results/girth5/README.md','results/girth5/certs/','results/girth5/no_literature/','results/higher-girth/results.csv','results/synthesis-graphs/'])
src('Jacklinge12','Jacklinge12. New lower bound for ex(198; {C3,C4}), December 2026.',
 'https://raw.githubusercontent.com/Jacklinge12/girth5-records/main/README.md','Single direct value of 1167.','girth5-records')
for id,n,m in [('25551382',198,1167),('25569824',199,1174),('25604838',64,231)]:
 a=next(row['attributes'] for row in json.load(open(R/'dois'))['data'] if row['id'].endswith(id))
 src('Larkin'+str(n),'Sean Larkin. '+a['titles'][0]['title']+'. December 2026.','https://doi.org/10.5281/zenodo.'+id,f'DataCite title and abstract report {m} edges on {n} vertices. Counted as prior public work.')
src('House','House of Graphs. Graph search, 27 December 2026.',
 'https://houseofgraphs.org/search','The numerical query returned 36 candidates and 36 results with no timeout. Counts came from adjacency lists. The keyword search returned 281 results across all orders and included the examples referenced by Goedgebeur et al. The catalogue may lack graphs or computed invariants.', 'hhh',api='https://houseofgraphs.org/api/enquiry?page=0&size=200',method='POST',query=json.load(open(R/'q3.json')),invariants={'9':'girth','14':'edges','15':'vertices'},keyword='maximum size of graphs with girth 5',matches=sorted([dict(n=len(x['adjacencyList']),m=sum(map(len,x['adjacencyList']))//2,id=x['graphId']) for x in json.load(open(R/'hhh'))['_embedded']['graphSearchModelList']],key=lambda x:(x['n'],x['id'])),graph_url='https://houseofgraphs.org/graphs/{id}')
src('Cages','House of Graphs. Cages, column for girth five.',
 'https://houseofgraphs.org/meta-directory/cages','Orders 203 and 226 at degrees 12 and 13. The two downloaded graphs were checked for order, regularity and absence of triangles and quadrangles.','house.js',table_asset='https://houseofgraphs.org/assets/index-C6OSk8-R.js')
src('Exoo','Geoffrey Exoo. A 12-regular graph of girth five, listed by House of Graphs.',
 'https://houseofgraphs.org/data/cages/k12_g5_n203.g6','203 vertices and 1218 edges. Used also for the deletion ceiling.','k12_g5_n203.g6')
src('Abajo226','E. Abajo, C. Balbuena, M. Bendala and X. Marcote. Improving bounds on the order of regular graphs of girth 5. Discrete Mathematics 342 (2019), 2900–2910. Theorem 3.1, q = 11.',
 'https://idus.us.es/server/api/core/bitstreams/89054962-efb0-477b-b075-63fee8b5d5ad/content','A 13-regular example with 226 vertices and 1469 edges. This supplies a deletion comparison. See Definition 2.1 and Proposition 2.1 for the related elliptic semiplane construction.','r.pdf',doi='https://doi.org/10.1016/j.disc.2019.02.007',graph='https://houseofgraphs.org/data/cages/k13_g5_n226.g6',graph_sha256=sha256((R/'226.g6').read_bytes()).hexdigest())
src('ExooJajcay','Geoffrey Exoo and Robert Jajcay. Dynamic Cage Survey. Electronic Journal of Combinatorics, DS16, version 3, 26 July 2013. Table 4.',
 'https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf','Earlier upper bounds on orders, 203 and 230. The latter was superseded in 2019.','cage.pdf')
src('Leaps','Leaps in Bounds. Cages, column for girth five.',
 'https://leapsinbounds.org/families/cage/','The order intervals for degrees 12 and 13 were [149,203] and [174,226]. The table concerns regular graphs.','leapsinbounds.org.2')
src('AfzalyMcKay','Narjess Afzaly and Brendan McKay. Extremal Graphs and Turan numbers. Sections for C4, {C3,C4} and {C3,C4,C5}.',
 'https://users.cecs.anu.edu.au/~bdm/data/extremal.html','The exact counts for 5–40 in the second section give the small deletion ceilings. The C4-only listings reach order 49.','anu')
src('Abajo','E. Abajo, C. Balbuena and A. Diánez. New families of graphs without short cycles and large size. Discrete Applied Mathematics 158 (2010), 1127–1135. Tables 1–3.',
 'https://idus.us.es/server/api/core/bitstreams/606c1f82-6503-4060-86f4-8d9736481dfe/content','The girth-five entries in Table 2 end at 176. Table 3 concerns a different girth.','a.pdf',doi='https://doi.org/10.1016/j.dam.2010.03.007')
src('OEIS5','OEIS A006856, maximum number of edges without triangles or quadrilaterals.',
 'https://oeis.org/A006856','The exact sequence runs through 53.','oeis5')
src('OEIS4','OEIS A006855, maximum number of edges without quadrilaterals.',
 'https://oeis.org/A006855','Separate problem. The main sequence ends at 40. Comments give bounds through 49. The page cites Clapham, Flockhart and Sheehan, Graphs without four-cycles, J. Graph Theory 13 (1989), 29–47.','A006855',reference='https://doi.org/10.1002/jgt.3190130107')
src('YangRowlinson','Y. Yang and P. Rowlinson. On extremal graphs without 4-cycles. Utilitas Mathematica 41 (1992), 204–210.',
 'https://www.stir.ac.uk/research/hub/publication/652985','Bibliographic record for the separate C4-only problem.','yang')
src('EventCompute','EventCompute. A graph with 50 vertices and 181 edges and no 4-cycle. October 2026.',
 'https://eventcompute.com/en/challenges/c4-free-50/','Separate C4-only example. No claim made for this problem.','ev')
src('Jacklinge6','Jacklinge12. New lower bounds for girth at least six, orders 186–194. December 2026.',
 'https://raw.githubusercontent.com/Jacklinge12/high-girth-records/main/girth6/README.md','Separate girth-six results, also compared by Pullagurla.','j6')
src('aiXiv','aiXiv. Turán number of graphs with girth five, problem 573.',
 'https://aixiv.online/problems/erdos-573','Asymptotic results and provenance of the recent constructions.','ai')
src('Howe','Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. A counterexample to the Erdős triangle–four-cycle asymptotic. November 2026.',
 'https://aixiv.online/pdf/2611.02209','Asymptotic family with q at least 659.','2611.02209')
src('Nagy','Zoltán Lóránt Nagy. Dense graphs of girth five. arXiv:2612.27630v1, 16 December 2026.',
 'https://arxiv.org/pdf/2612.27630','Asymptotic result. No direct comparison found in the reported interval.','2612.27630.pdf')
src('Quintero','Bernardo Quintero. Fourteen directions for graphs of girth at least five. December 2026.',
 'https://aixiv.online/pdf/2612.10028','Asymptotic family with q at least 169.','fourteen.pdf')
src('Ye','Zi-Ning Ye. The pair excess of (12,10)-free templates and denser graphs of girth five. December 2026.',
 'https://doi.org/10.5281/zenodo.25640685','DataCite abstract. Asymptotic construction over fields of order 121^k.')
src('LeeMarshall','Lee Marshall. A small improvement to the lower bound for ex(n, {C3, C4}). December 2026.', 'https://doi.org/10.5281/zenodo.24990980','DataCite abstract. An asymptotic construction, with the small instance at 859995 vertices.')
src('DataCite','DataCite title search for girth 5 or girth five.',
 'https://api.datacite.org/dois?query=titles.title:%22girth%205%22%20OR%20titles.title:%22girth%20five%22&page%5Bsize%5D=100','Metadata for recent records, including the entries by Larkin and Ye.','dois')
d={'accessed':'2026-12-27','scope':'Published articles, preprints, repositories and public data located by this date. A direct lower bound is an explicit count for that order. We did not exhaust unpublished graphs or all consequences of general constructions. No global priority claim. Digests refer to fetched bytes where available.','sources':S}
Path('deliverable/sources.json').write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
