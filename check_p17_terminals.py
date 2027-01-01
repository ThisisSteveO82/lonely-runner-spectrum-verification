"""Recompute terminal directions and sieve record arithmetic, and generate
explicit rational witnesses. Not a substitute for Lean's full mask coverage."""
from collections import Counter
import json, math, sys
from pathlib import Path
from fractions import Fraction
root=Path(__file__).resolve().parent
data=root/'p17_data'
def fold(m,x):
 r=x%m;return min(r,m-r)
def product(v):
 return any((w:=v[:i]+v[i+1:])==tuple(w[0]*j for j in range(1,10)) for i in range(len(v)))
stats=Counter(); other=set(); cutstats=Counter(); parents=0; last=None
for p in sorted(data.glob('cert_*.txt'),key=lambda p:int(p.stem.split('_')[1])):
 with p.open() as f:
  m,n,k=map(int,f.readline().split()); M=2*m; parents+=n
  nxt=[tuple(map(int,f.readline().split())) for _ in range(k)]
  rows=[]; rowstats=Counter(); cs=Counter()
  for line in f:
   x,wt,st,edge,cuts=[list(map(int,t.split())) for t in line.split('|')]
   assert len(x)==10
   rows.append(tuple(x))
   assert len(cuts)%2==0
   for code,e in zip(cuts[::2],cuts[1::2]):
    assert 0<=code<1024 and e>0 and M%(d:=2**e)==0
    y=[m-a if (code>>j)&1 else a for j,a in enumerate(x)]
    assert sum(0 if a%d==0 else 2 if (2*a)%d==0 else 1 for a in y)<4
    cs[e]+=1
   for t in st:
    choices=[[fold(M,t*d) for d in (a,m-a) if 95*fold(M,t*d)<=M] for a in x]
    assert all(len(z)==1 for z in choices),(m,x,t)
    w=[z[0] for z in choices]
    g=math.gcd(*w); assert g>0
    v=tuple(sorted(d//g for d in w))
    if 0 in v or len(set(v))!=len(v): kind='invalid'
    elif product(v): kind='product'
    else: kind='other'; other.add(v)
    stats[kind]+=1;rowstats[kind]+=1
  assert len(rows)==n
  if last is not None:assert last==rows
  else:assert rows==[(1,1,1,2,3,4,5,6,7,8),(1,1,2,2,3,4,5,6,7,8),(1,1,2,3,3,4,5,6,7,8),(1,1,2,3,4,4,5,6,7,8),(1,1,2,3,4,5,5,6,7,8)]
  last=nxt;cutstats.update(cs)
  print(f'M={M:6d} parents={n:6d} next={k:6d} short={sum(rowstats.values()):6d} cuts={dict(cs)}')
assert last==[]
survivors=[];records=[]
for v in sorted(other):
 # All possible starts of closed good intervals at threshold 1/10.
 witness=None
 for a in v:
  for j in range(a):
   t=Fraction(10*j+1,10*a)
   if all(10*fold(t.denominator,t.numerator*b)>=t.denominator for b in v):
    witness=t;break
  if witness is not None:break
 if witness is None:
  survivors.append(v);records.append([v,0,0])
 else:records.append([v,witness.numerator,witness.denominator])
assert len(other)==41
assert survivors==[(1,2,3,4,5,6,7,9,16,30),(1,5,6,7,8,11,13,19,20,27)]
(root/'p17_directions.json').write_text(json.dumps(records,indent=2)+'\n')
print('TOTAL',sum(stats.values()),dict(stats))
print('Parents',parents,'raw bit assignments',1024*parents)
print('Sieve cuts by exponent',dict(cutstats))
print('Distinct non-product directions:',len(other))
print('Rational witnesses:',len(records)-len(survivors))
print('Remaining candidates:',survivors)
