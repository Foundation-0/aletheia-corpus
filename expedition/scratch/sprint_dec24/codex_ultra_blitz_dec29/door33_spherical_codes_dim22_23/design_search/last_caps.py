from extend import trial, HERE, ProcessPoolExecutor, json
def main():
    parent=json.loads((HERE/'seeds.json').read_text())['23-99']
    opts=[]
    for initial,ratio in [('0.277','0.137'),('0.277','0.141'),('0.272','0.143'),('0.275','0.146'),('0.277','0.151')]:
        for end in ['0.16','0.21','0.18']:
            for omit in [[63],[14],[13,63],[63,14],[],[]]:
                pairs=parent['pairs']
                if omit==[] and len(opts)%6==5:
                    pairs=pairs+[[13,63],[14,64]]
                opts.append(dict(parent,pairs=pairs,initial=initial,ratio=ratio,end=end,omit=omit,gap=('1.56e-13' if len(omit)==2 else '9.22e-14'),iterations=5800))
    with ProcessPoolExecutor(max_workers=4) as pool:
        for i,item in enumerate(pool.map(trial,opts)):
            if item:
                (HERE/f'last-{i}.json').write_text(json.dumps(item))
if __name__=='__main__':
    main()
