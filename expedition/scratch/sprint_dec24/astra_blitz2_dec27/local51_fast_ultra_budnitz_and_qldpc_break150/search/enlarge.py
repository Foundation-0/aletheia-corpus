from pathlib import Path
base=Path('../deliverable')
text=(base/'src/python/search_lean.py').read_text()
text=text.replace('    for key in ("X", "Z", "dualX", "dualZ"):', '''    projected = "blocksX" in entry
    for key in (("X", "Z") if projected else ("X", "Z", "dualX", "dualZ")):''')
text=text.replace('    yield f"theorem {name}_certificate', '''    if projected:
        for key in ("blocksX", "blocksZ"):
            yield f"def {name}_{key} : List Nat := {entry[key]}"
    yield f"theorem {name}_certificate''')
text=text.replace('    yield f"  apply Code.sound', '''    if projected:
        yield f"  apply Code.projectSound (bx := {name}_blocksX) (bz := {name}_blocksZ)"
    else:
        yield f"  apply Code.sound''')
text=text.replace("    src = src[:src.index('/- Every shift in the two templates')]", """    projection = src[src.index('/- Normalizing a sparse vector'):src.index('def sProject ')]
    src = src[:src.index('/- Every shift in the two templates')]""")
text=text.replace('    yield "set_option maxHeartbeats 8000000"', '''    yield projection.rstrip()
    yield ""
    yield """'''+Path('projection.txt').read_text().rstrip()+'''"""
    yield "set_option maxHeartbeats 8000000"''')
text=text.replace('    yield "end Twists"', '''    yield from certificate(json.loads((ROOT/'data/search_witness6.json').read_text()))
    yield ""
    yield "end Twists"''')
Path('newlean.py').write_text(text)
exec(text.replace("ROOT = Path(__file__).resolve().parents[2]","ROOT = Path('../deliverable')").replace("ROOT/'data/search_witness6.json'", "Path('sixselected.json')").replace("if __name__ == '__main__':","if False:"))
Path('lean/Twists.lean').write_text('\n'.join(module())+'\n')
