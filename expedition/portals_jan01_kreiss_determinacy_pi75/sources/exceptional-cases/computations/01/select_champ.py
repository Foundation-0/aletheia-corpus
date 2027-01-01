"""Extract the original CHAMP v1.6 database members used in this calculation."""
import hashlib
import sys
import zipfile

with open(sys.argv[1], "rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
assert digest == "218e2b77127f8a6427f1994c300b40a055a6f5abe60e47c213e4cba7b74a4eda"
with zipfile.ZipFile(sys.argv[1]) as db, zipfile.ZipFile("tables.zip","w",compression=zipfile.ZIP_DEFLATED) as out:
    for i in range(4,29):
        keys = ["Representations/CharacterData","Hecke/RouquierFamilies"]
        if i < 16 or i > 22:
            keys.append("Cherednik/Gordon")
        for key in keys:
            name = f"Champ-DB/ReflectionGroups/G{i}_CHEVIE/{key}.o.m"
            if name not in db.namelist():
                name += ".bz2"
            raw = db.read(name)
            print(hashlib.sha256(raw).hexdigest(), name)
            out.writestr(zipfile.ZipInfo(name),raw,compress_type=zipfile.ZIP_DEFLATED)
