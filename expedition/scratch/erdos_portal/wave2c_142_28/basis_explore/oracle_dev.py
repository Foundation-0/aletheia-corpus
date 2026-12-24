def roots(start,end,cap):
    words=[]
    counts=[0]*(2*end+1)
    counts[0]=1
    chosen=[0]
    def extend(first_blank):
        while first_blank<=end and counts[first_blank]:
            first_blank+=1
        if first_blank>end:
            words.append(tuple(chosen))
        for last in range(chosen[-1]+1,min(first_blank,end)+1):
            for val in chosen:
                j=val+last
                if start<=j<=end and counts[j]>cap-2:
                    break
            else:
                for val in chosen:
                    counts[val+last]+=2
                counts[last*2]+=1
                chosen.append(last)
                extend(first_blank)
                chosen.pop()
                counts[last*2]-=1
                for val in chosen:
                    counts[val+last]-=2
    extend(start)
    return words
for b,hh in [(4,[55,55,59,59,59,59,59,70,70,87,87,99,99,115,115,133]),(5,[69,69,71,71,71,71,83,83,103])]:
    for m,n in enumerate(hh):
        ans=roots(m,n,b)
        print(b,m,n,len(ans),len(roots(m,n+1,b)),flush=True)
