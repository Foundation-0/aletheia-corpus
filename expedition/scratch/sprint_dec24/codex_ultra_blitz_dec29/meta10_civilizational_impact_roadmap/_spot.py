import runpy
d=runpy.run_path('verify_portfolio_meta_audit.py')
a=d['Audit']({})
for i,p in a.where.items():
 for f in p.glob('DOOR*.md'):a.report[i]=str(f.relative_to(d['ROOT']));a.info[i]='complete'
a.counts['D29']['thm']=651
a.spot()
print(a.checked)
