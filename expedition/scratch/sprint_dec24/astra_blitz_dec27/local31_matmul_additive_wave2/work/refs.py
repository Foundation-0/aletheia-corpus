from pathlib import Path
import json,hashlib
from urllib.parse import urljoin
from collections import OrderedDict
paths={'kgp.pdf':'https://arxiv.org/pdf/2511.10786','fmm':'https://fmm.univ-lille.fr/','reed':'https://zenodo.org/records/25469924'}
for line in Path('raw/fetch.log').read_text().splitlines():
 name,status,n,url=line.split()
 if status=='200' and int(n)>0:paths[name]=url
def cite(name):
 return {'url':paths[name],'sha256':hashlib.sha256((Path('raw')/name).read_bytes()).hexdigest()}
out={
 'access_date':'2026-12-27',
 'scope':'Full ordered product of two independent symmetric 3 by 3 matrices. Original coordinates, shared two-input gates, no divisions or unpaid basis conversions. The comparison is against fixed published maps. No priority or unrestricted additive lower bound follows from this source audit.',
 'comparison':{
  'Khoruzhii, Gelß and Pokutta':{
   'title':'Faster Algorithms for Structured Matrix Multiplication via Flip Graph Search',
   'citation':'arXiv:2511.10786v2, Table 3, ss row at n = 3. The nnz column counts tensor entries, not factor weights.',
   'rank_upper':{'F2':15,'F3':14,'Z':15,'Q':14},
   'paper':cite('kgp.pdf'),'version_listing':cite('kgpAbs'),'factor_list':cite('flip'),
   'file':cite('checkss'),'license':cite('lic'),
   'factor_weight':[30,45,33],'separate_additions':69,
   'shared_additions':[12,15,21],
   'attribution':'We derived 48 for these fixed factors over Z and F2. The article lists ranks. The original text and its license are in data/. The new schedule in published.txt attains the bound.'},
  'Dustin Reed':{
   'title':'Exact Tensor Rank and Border Rank of 3 × 3 Symmetric Matrix Multiplication Across All Fields and a General Lower Bound in Arbitrary Dimension',
   'citation':'DOI 10.5281/zenodo.25469924, v2.0.1, Theorem 1.3 on p. 3, Corollary 1.7 and Remark 1.8 on p. 4.',
   'landing':cite('reed'),'latest_record':cite('rlatest'),'paper':cite('reed.pdf'),
   'rank':{'F2':15,'Z':15},
   'attribution':'The preprint credits the rank-15 upper bound to the preceding file. This is one shared baseline. The lower bound is cited, not replayed here.'},
  'this study':{
   'integer':{'rank_upper':15,'additions':[13,13,21],'weight':[37,37,41],'saves':1},
   'binary':{'rank_upper':15,'additions':[12,12,20],'weight':[37,36,49],'saves':4}}},
 'general_multiplication':{
  'scope':'Different tensors with unrestricted inputs. No symmetric pair of size three was identified in these comparison tables. Counts are those of the named source or algorithm. Null indicates an omitted row.',
  'format_order':['2x3x3','2x3x4','2x4x4','3x3x3','3x3x4','3x4x4'],
  'Sedoglavic':{'source':cite('fmm'),'bibliography':cite('biblio'),'version':'310e308547a55f7a353e3b294162f22e95ea7fa3',
   'citation':'Dataset, fast tensor rank column. Main table has no shared-addition column.',
   'ranks':[15,20,26,23,29,38],
   'credits':['Hopcroft and Kerr 1971','Hopcroft and Kerr 1971','Hopcroft and Kerr 1971','Laderman 1976','Smirnov 2013','Smirnov 2013']},
  'Smirnov':{'citation':'The bilinear complexity and practical algorithms for matrix multiplication, Comput. Math. Math. Phys. 53, 1781–1795 (2013), DOI 10.1134/S0965542513120129.',
   'metadata':cite('smdoi'),'3x3x4_rank29':cite('sm334data'),'3x4x4_rank38':cite('sm344data'),
   'scope':'Checked the catalogue attribution and downloaded both tensor files. Publisher article unavailable. No additive count inferred.'},
  'Kauers and Moosbauer':{'paper':cite('km.pdf'),'citation':'Flip Graphs for Matrix Multiplication, arXiv:2212.01175v1, Table 1, ranks found.', 'ranks':[15,20,26,23,29,38]},
  'Moosbauer and Poole':{'paper':cite('mp.pdf'),'citation':'Flip Graphs with Symmetry and New Matrix Multiplication Schemes, arXiv:2502.04514v1, abstract and final results.', 'general_rank_upper':{'5x5x5':93,'6x6x6':153}},
  'Fawzi et al.':{'citation':'Discovering faster matrix multiplication algorithms with reinforcement learning, Nature 610 (2022), DOI 10.1038/s41586-022-05172-4. AlphaTensor algorithm archives, final factor dimension in each indexed entry.',
   'index':cite('tensor'),'F2':cite('at_f2.npz'),'standard':cite('at_r.npz'),'ranks_in_both':[15,20,26,23,29,38]},
  'Novikov et al.':{'paper':cite('evolve.pdf'),'citation':'AlphaEvolve, arXiv:2506.13131v1, Appendix Table 3, achieved ranks. The table also includes complex schemes for other sizes.', 'ranks':[15,20,26,23,29,38]},
  'Mårtensson and Stankovski Wagner':{
   'citation':'The Number of the Beast, ePrint 2024/2063, Tables 2–4. On Why and How to Minimize the Arithmetic Complexity of Fast Matrix Multiplication Algorithms, ePrint 2026/849, Tables 3.2–3.6. Greedy Potential, standard coordinates.',
   'records':[cite('mwa'),cite('mwabs')],'full_text_mirrors':[cite('mw24open.pdf'),cite('mwopen.pdf')],
   'code_indexes':[cite('mwread'),cite('mww')],
   'Moosbauer_Z_tables_3_and_3.4':[48,99,173,None,105,198],
   'Moosbauer_binary_tables_4_and_3.5':[48,76,113,None,104,166],
   'table_3.3_ternary_AlphaTensor_then_AlphaEvolve_at_333':[46,60,94,64,None,None],
   'table_3.6_AlphaTensor_binary':[44,57,87,67,96,124],
   'note':'The alternative basis column gives 42 for 233, excluding conversions. It is a different cost model.'},
  'Mårtensson, Stankovski Wagner and Stapleton':{'paper':cite('mws.pdf'),'citation':'arXiv:2601.05272v1, Table 2, general 3x3, 23 products and 59 additions.'},
  'Perminov':{'table':cite('pradd'),'citation':'FastMatrixMultiplication, docs/additions.md, Reduced additions, ZT rows in the stated order. These are catalogue upper bounds.',
   'rank':[15,20,26,23,29,38],'additions':[43,54,81,55,87,122],'stages':[[10,13,20],[12,16,26],[18,27,36],[13,14,28],[21,24,42],[32,34,56]],
   'earlier_result':cite('per3.pdf'),'prior_additions_333':58},
  'Sidebottom':{'standard':cite('small.pdf'),'citation':'arXiv:2610.27451v1, abstract, 23 products and 55 additions (13 + 14 + 28). Sections 4 and 5 explain closure and transposition.',
   'alternative':cite('side.pdf'),'alternative_note':'arXiv:2611.12907v1, 51 per recursive step excludes conversion cost.'},
  'Tomar, Rousseau and Rudich':{'paper':cite('opt3.pdf'),'citation':'Optimal 3 × 3 Matrix Multiplication over Z, arXiv:2612.19539v1, abstract and Section 6. Rank 23 over F2 and Z. At 23 products, 139 minimum weight and 50 to 55 additions with reuse.'}},
 'additional_checks':{'zenodo_queries':[cite(k)for k in ['zsearch','zother','zsym','zadd']],
 'related_records':{'10.5281/zenodo.25370572':'Reed, larger dimensions and other input structures.', '10.5281/zenodo.25416458':'Reed, general dimension construction with 6 invertible. This does not supply a rank-14 integer or binary formula.'},
 'other_structured_rows':'Table 3 of arXiv:2511.10786 lists 4x4 kk at 21 over F2 and 20 over F3, 5x5 kk at 45 over F2 and 48 over Z, 3x3 sg at 18 and 4x4 uu at 19 over Z. These are source-specific upper bounds, not priority claims.'}
}
Path('deliverable/sources.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
