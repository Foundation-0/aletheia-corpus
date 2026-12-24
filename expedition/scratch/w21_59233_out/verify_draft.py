from pathlib import Path
import sys, json, subprocess, re
sys.path.insert(0,str(Path.cwd()))
from scripts.graph import graph_batch as g
out=Path(__file__).parent
body,reply=[(out/f).read_text() for f in ('body.md','reply.md')]
title='Add Fermat–Catalan and Beal finiteness from abc'
draft='## Proposed PR body\n\n'+body+'\n## Proposed review reply\n\n'+reply
assert not re.search(r'—|&mdash;|---|textemdash|\bCLA\b|/home/|\baf_|w21_|after this lands|once this ships|when this merges|should be closed|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay',draft,re.I)
assert g.place_lines(body,g.GRAPH)==['new'],g.place_lines(body,g.GRAPH)
places=g.place_lines(body)
assert len(places)==2
for value,existing in zip(places,['WantedExt/NumberTheory/AbcConjectureWanted','MathlibExt/NumberTheory/GeneralizedFermatExponents']):
    module,field,topic=g.parse_place(value)
    assert Path('library',module+'.lean').is_file()
    entry=json.loads(Path('graph/taxonomy',existing+'.json').read_text())
    assert (field,topic)==(entry['to'],entry['title'])
    assert Path('graph/roadmap',field).is_dir()
    print(module,field,topic)
branch=subprocess.check_output(['git','branch','--show-current'],text=True).strip()
for name,content in [('body',body),('reply',reply)]:
    (out/(name+'.json')).write_text(json.dumps(dict(title=title,body=content,branch=branch)))
Path(sys.argv[1]).write_text(draft)
