#!/usr/bin/env python3
"""Propose finite core interval covers. Every endpoint is proved by Lean.
Peak-left and peak-right lemmas work uniformly for every natural s > 0.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd
ROOT=Path(__file__).resolve().parent

def q(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 else f'({x.numerator} / {x.denominator})'

def cover(n):
    r=F(1,n+1)
    intervals=[(F(k-r,d),F(k+r,d),'base',d,k,None) for d in range(1,n) for k in range(d+1)]
    for k in range(1,n):
        if gcd(k,n)!=1: continue
        d=pow(k,-1,n); z=(d*k-1)//n
        intervals.append((F(z,d),F(k,n),'left',d,z,k))
        d=n-d; z=(d*k+1)//n
        intervals.append((F(k,n),F(z,d),'right',d,z,k))
    x=F(0); out=[]
    while x<1:
        l,r,kind,d,z,k=max((v for v in intervals if v[0]<=x),key=lambda v:(v[1],v[2]=='base',-v[3]))
        if r<=x: raise RuntimeError(f'uncovered {n}, {x}')
        b=min(r,F(1)); out.append((x,b,kind,d,z,k)); x=b
    return out

def proof(parts,indent=2):
    pre=' '*indent
    if len(parts)==1:
        a,b,kind,d,z,k=parts[0]
        if kind=='base':
            return [pre+f'exact family_baseline_piece (d := {d}) (z := {z}) hs (by decide) (by norm_num) (by norm_num)']
        return [pre+f'exact family_peak_{kind} (k := {k}) (d := {d}) (z := {z}) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)']
    m=len(parts)//2
    lines=[pre+f'refine upper_join (b := {q(parts[m][0])}) ?_ ?_']
    for p in (parts[:m],parts[m:]):
        child=proof(p,indent+2)
        lines.append(pre+'· '+child[0].lstrip()); lines.extend(child[1:])
    return lines

lines=['import LonelyRunner.FamilyBase','','/-! Parametric exact values, generated interval covers for the two fixed cores. -/','namespace LonelyRunner','set_option maxHeartbeats 0','']
for n in (9,10):
    parts=cover(n)
    print(n, len(parts), {kind:sum(x[2]==kind for x in parts) for kind in ('base','left','right')})
    lines += [f'theorem family{n}_upper (s : ℕ) (hs : 0 < s) :',f'    UpperOn (family {n} s) (familyRadius {n} s) 0 1 := by'] + proof(parts)
    lines += ['',f'theorem family{n}_exact (s : ℕ) (hs : 0 < s) :', f'    ExactLoneliness (family {n} s) (familyRadius {n} s) :=',f'  exact_of_cover (family_lower (by decide) hs) (family{n}_upper s hs)','',f'theorem family{n}_value (s : ℕ) (hs : 0 < s) :',f'    loneliness ({[i for i in range(1,n)]} ++ [{n}*s]) = (s : ℝ) / ({n}*(s : ℝ)+1) :=',f'  exact_value (family{n}_exact s hs)','',f'theorem family{n}_below (s : ℕ) (hs : 0 < s) : loneliness (family {n} s) < 1/{n} := by',f'  rw [exact_value (family{n}_exact s hs)]',f'  exact family_radius_lt (by decide) s','']
lines.append('end LonelyRunner\n')
(ROOT/'LonelyRunner'/'Families.lean').write_text('\n'.join(lines))
