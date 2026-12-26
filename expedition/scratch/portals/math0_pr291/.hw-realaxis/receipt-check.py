from pathlib import Path
from re import findall
receipt = Path('../RECEIPT_HW_REAL_AXIS.md')
text = receipt.read_text()
assert len(text.splitlines()) <= 30
assert text.split('```lean\n')[1].split('```')[0] == Path('Signatures.lean').read_text()
for link in findall(r'\]\(([^)]+)\)', text):
    assert (receipt.parent / link).is_file(), link
print('Verified receipt length, links, and exact identity with Lean-checked input.')
