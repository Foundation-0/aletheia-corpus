def unpack(field):
    length = 0
    parts = []
    for token in re.split(r'(\{[1-9][0-9]{0,4}\})',field):
        if token.startswith('{'):
            digits = int(token[1:-1])
            length += digits
            check(6<=digits and length<=32768,'zero run')
            parts.append('0'*digits)
        else:
            check(re.fullmatch('[0-9a-f]*',token) is not None,'bitmap encoding')
            length += len(token)
            parts.append(token)
    check(length==32768,'bitmap length')
    return int.from_bytes(bytes.fromhex(''.join(parts)),'little')


def verify_bitmaps(records):
    seen = set()
    union = {}
    with (OUT/'outcomes.csv').open(newline='') as f:
        reader = csv.reader(f)
        check(next(reader)==['cell','fail_x','fail_z','osd_x','osd_z'],'outcome labels')
        for cell,xf,zf,xo,zo in reader:
            slug,r,u = cell.removesuffix('.json').split('_')
            key = slug,int(r),int(u)
            check(key not in seen,'duplicate outcome')
            seen.add(key)
            trial = records[key][2]
            x,z,a,b = masks = tuple(map(unpack,(xf,zf,xo,zo)))
            check([v.bit_count() for v in masks]==[trial['x'],trial['z'],*trial['osd']],
                  'failure and fallback populations')
            check((x&z).bit_count()==trial['both'] and (x|z).bit_count()==trial['fail'],
                  'joint outcome')
            union[key] = x|z
            index = {0,1}|{(m&-m).bit_length()-1 for m in masks if m}
            check(sorted(index)==[sample['shot'] for sample in trial['audit']],'first diagnostics')
            for sample in trial['audit']:
                for j,sector in enumerate(sample['sectors']):
                    check(masks[j]>>sample['shot']&1==sector['failure'] and
                          masks[j+2]>>sample['shot']&1==sector['osd'],'per-shot outcomes')
    check(seen==set(records),'bitmap inventory')
    with (OUT/'paired.csv').open(newline='') as f:
        expected = []
        for r in (1,3,12):
            for u in (1,2,3,5):
                i,j = ('144-12-12',r,u),('144-12-12-r',r,u)
                check(records[i][2]['seed']==records[j][2]['seed'],'pairing')
                x,y = union[i],union[j]
                expected.append([r,u,131072-(x|y).bit_count(),(x&~y).bit_count(),
                                 (y&~x).bit_count(),(x&y).bit_count()])
        rows = csv.reader(f)
        check(next(rows)==['cycles','p_milli','neither','control_only','rescheduled_only','both']
              and [list(map(int,row)) for row in rows]==expected,'paired outcomes')


