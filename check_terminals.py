#!/usr/bin/env python3
"""Independent exact-integer replay of all short records, not part of proof."""
from collections import Counter
import json, math, sys
from pathlib import Path
root=Path(__file__).resolve().parent
data=Path(sys.argv[1]) if len(sys.argv)>1 else root/'p19_data'
table=Path(sys.argv[2]) if len(sys.argv)>2 else root/'p19_directions.json'
def fold(m,x):
    r=x%m
    return min(r,m-r)
def product(v):
    for i in range(len(v)):
        w=v[:i]+v[i+1:]
        if len(w)==9 and w==tuple(w[0]*j for j in range(1,10)):
            return True
    return False
stats=Counter(); other=set()
for p in sorted(data.glob('cert_*.txt'),key=lambda p:int(p.stem.split('_')[1])):
    with p.open() as f:
        m,n,k=map(int,f.readline().split()); M=2*m
        for _ in range(k):
            f.readline()
        rows=0; rowstats=Counter()
        for line in f:
            rows+=1
            x,wt,st,edge=[list(map(int,t.split())) for t in line.split('|')]
            assert len(x)==10
            for t in st:
                choices=[[fold(M,t*d) for d in (a,m-a) if 95*fold(M,t*d)<=M] for a in x]
                assert all(len(z)==1 for z in choices),(m,x,t)
                w=[z[0] for z in choices]
                g=math.gcd(*w); assert g>0
                v=tuple(sorted(d//g for d in w))
                if 0 in v or len(set(v))!=len(v): kind='invalid'
                elif product(v): kind='product'
                else: kind='other'; other.add(v)
                stats[kind]+=1; rowstats[kind]+=1
        assert rows==n
        print(f'M={M:6d} parents={n:5d} short={sum(rowstats.values()):5d} invalid={rowstats["invalid"]:3d} product={rowstats["product"]:5d} other={rowstats["other"]:2d}')
records=json.loads(table.read_text())
assert len(records)==25
assert other=={tuple(v) for v,t,m in records}
assert len(other)==25
assert stats==Counter(invalid=344,product=68070,other=50)
survivors=[]
for v,t,m in records:
    if m==0:
        survivors.append(v)
        continue
    assert 0<t<m and all(10*fold(m,t*d)>=m for d in v),(v,t,m)
assert survivors==[[1,2,3,4,5,6,7,9,16,30]]
print('TOTAL',sum(stats.values()),dict(stats))
print('Distinct non-product directions:',len(other))
print('Valid rational witnesses:',len(records)-len(survivors))
print('Remaining candidate:',survivors[0])
print('Exact loneliness value of remaining candidate is proved separately in Lean, not asserted by this Python replay.')
