from pathlib import Path
def get(name):
    return Path(name+".md").read_text().strip()
main=get("main").replace("## Single-stream depth control",get('caveat')+'\n\n## Single-stream depth control')
def optional(name):
    return get(name) if Path(name+".md").is_file() else ""
top="""# Generation, adaptive depth and four-bit weights

The single-stream dispatcher cleared the speed and energy thresholds on the program task. The 4B verifier recovered every measured output and final cache state but took longer than fixed decoding. Both four-bit fits improved teacher agreement on held-out text.
"""
s='\n\n'.join([top.strip(),main,optional('warm'),optional('lang'),get('causal'),optional('release'),optional('probe'),get('metrics'),get("replay")])
Path("deliverable/RESULTS.md").write_text(s+'\n')
