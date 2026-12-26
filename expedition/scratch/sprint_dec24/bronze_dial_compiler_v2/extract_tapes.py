"""CPU-only: turn `cuobjdump -sass` text into compact instruction tapes (timed region only, no timings involved).

Usage: extract_tapes.py SASS_TEXT OUT.txt
Tape line: kernel followed by one token per timed instruction, `<class>.<stall>.<wb>.<rb>.<mask>[.k]`.
Classes: G LDGSTS.128, C LDGDEPBAR (commit), Q DEPBAR.LE (wait_group k), S LDS.128, A everything else.
Control word, sm_86: bits 105..108 stall, 109 yield, 110..112 write barrier, 113..115 read barrier, 116..121 wait mask.
"""
import re
import sys

FUNC = re.compile(r'Function : probe_(\d+)')
INST = re.compile(r'\s+/\*[0-9a-f]{4,}\*/\s+(.*?);\s+/\* 0x[0-9a-f]{16} \*/')
CTRL = re.compile(r'\s+/\* 0x([0-9a-f]{16}) \*/')


def tapes(path):
    out, cur, text, on = {}, None, None, False
    with open(path) as fh:
        for line in fh:
            m = FUNC.search(line)
            if m:
                cur, text, on = out.setdefault(int(m[1]), []), None, False
                continue
            if cur is None:
                continue
            m = INST.match(line)
            if m:
                text = m[1].strip()
                continue
            m = CTRL.match(line)
            if not (m and text):
                continue
            c, s, text = int(m[1], 16) >> 41, text, None
            tok = [c & 15, c >> 5 & 7, c >> 8 & 7, c >> 11 & 63]
            if 'SR_CLOCKLO' in s:
                if on:
                    cur.append(('E', *tok))
                    on, cur = False, None
                else:
                    on = True
                    cur.append(('B', *tok))
                continue
            if not on:
                continue
            if 'LDGSTS' in s:
                cur.append(('G', *tok))
            elif 'LDGDEPBAR' in s:
                cur.append(('C', *tok))
            elif 'DEPBAR.LE SB0' in s:
                cur.append(('Q', *tok, int(re.search(r'SB0, 0x([0-7])', s)[1])))
            elif 'LDS.128' in s:
                cur.append(('S', *tok))
            else:
                cur.append(('A', *tok))
    return out


if __name__ == '__main__':
    data = tapes(sys.argv[1])
    with open(sys.argv[2], 'w') as fh:
        for uid in sorted(data):
            fh.write(f'{uid} ' + ' '.join('.'.join(map(str, t)) for t in data[uid]) + '\n')
    print(len(data), 'tapes', sum(map(len, data.values())), 'timed instructions')
