from pathlib import Path
root=Path(__file__).resolve().parent
parts="""intro methods native geometry energy routes metric metrics_read cuts standard standard_read interaction gains
pool_read pool fixed_read fixed r1 restore r2 bands r3 flips qdepth qbands qlens lens qroles control
qroles_read value_method sign qsign value qvalue ledger audit checks""".split()
titles={"fixed":"All 64 fixed-format conditions by template and operator",
        "sign":"Local signs and downstream changes for the seven prompts",
        "lens":"All 24 layers and all seven changed prompts"}
def read(k):
    s=(root/(k+".md")).read_text().strip()
    if k in titles:
        s="<details>\n<summary>"+titles[k]+"</summary>\n\n"+s+"\n\n</details>"
    return s
if (root/"parity.md").exists(): parts.append("parity")
Path("SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md").write_text("\n\n".join(read(k) for k in parts)+"\n")
