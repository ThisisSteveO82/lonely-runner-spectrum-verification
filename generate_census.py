#!/usr/bin/env python3
"""Propose lower-bound witness proofs for the finite recovered-direction census.
No claim is made here that the modular trees recovered all possible directions.
"""
from pathlib import Path
from fractions import Fraction as F
import csv
ROOT=Path(__file__).resolve().parent

def q(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator} / {x.denominator})'
def ll(vals): return '['+', '.join(map(str,vals))+']'
def rows(file):
    with file.open() as f:
        return list(csv.DictReader(f,delimiter='\t'))
for n,word,count in [(9,'nine',183),(10,'ten',93)]:
    raw=rows(ROOT/'data'/f'{word}_candidates.tsv')
    sp=rows(ROOT/'data'/f'{word}_sporadic.tsv')
    assert len(raw)==count and len({r['speeds'] for r in raw})==count
    assert {r['speeds'] for r in sp}=={r['speeds'] for r in raw if r['near_tight']=='1'}
    spnames=[f'v{n}_{i}' for i in range(1,len(sp)+1)]
    names=[]
    out=['import LonelyRunner.Arithmetic','', '/-! Finite recovered-direction census only. Witnesses are checked over all integers. -/','namespace LonelyRunner','set_option maxHeartbeats 0','set_option maxRecDepth 10000','']
    for i,row in enumerate(raw,1):
        if row['near_tight']=='1': continue
        v=list(map(int,row['speeds'].split())); t=F(row['attaining_time']); r=F(1,n)
        assert len(v)==n
        for d in v:
            y=d*t; m=y.__floor__(); assert m+r<=y<=m+1-r, (v,t,d)
        name=f'c{n}_{i}'; names.append(name)
        out.extend([f'def {name} : List ℕ := {ll(v)}', f'theorem {name}_feasible : Feasible {name} (1/{n}) := by',f'  refine ⟨{q(t)}, ?_⟩', '  intro d hd',f'  change d ∈ {ll(v)} at hd', '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd', '  rcases hd with '+' | '.join(['rfl']*n)])
        for d in v:
            m=(d*t).__floor__()
            out.append(f'  · exact lower_cell (m := {m}) (by norm_num) (by norm_num) (by norm_num)')
        out.append('')
    out += [f'def excluded{n} : List (List ℕ) := {ll(names)}','', f'theorem excluded{n}_all : ∀ v ∈ excluded{n}, Feasible v (1/{n}) := by','  intro v hv',f'  simp only [excluded{n}, List.mem_cons, List.not_mem_nil, or_false] at hv', '  rcases hv with '+' | '.join(['rfl']*len(names))]
    out += [f'  · exact {name}_feasible' for name in names]
    out += ['',f'theorem sporadic{n}_not_feasible : ∀ v ∈ sporadic{n}, ¬ Feasible v (1/{n}) := by','  intro v hv',f'  simp only [sporadic{n}, List.mem_cons, List.not_mem_nil, or_false] at hv', '  rcases hv with '+' | '.join(['rfl']*len(spnames))]
    for name in spnames:
        out += [f'  · intro h', f'    have hle := {name}_exact.2 h',f'    norm_num at hle']
    out += ['',f'def recovered{n} := sporadic{n} ++ excluded{n}', f'theorem recovered{n}_count : recovered{n}.length = {count} := by decide', f'theorem recovered{n}_nodup : recovered{n}.Nodup := by decide', f'theorem excluded{n}_count : excluded{n}.length = {count-len(sp)} := by decide','',f'theorem recovered{n}_classification (v : List ℕ) (hv : v ∈ recovered{n}) :',f'    (¬ Feasible v (1/{n})) ↔ v ∈ sporadic{n} := by','  constructor','  · intro h',f'    change v ∈ sporadic{n} ++ excluded{n} at hv','    rcases List.mem_append.mp hv with hs | he','    · exact hs', f'    · exact False.elim (h (excluded{n}_all v he))',f'  · exact sporadic{n}_not_feasible v','','end LonelyRunner\n']
    (ROOT/'LonelyRunner'/f'Census{n}.lean').write_text('\n'.join(out))
    print(n, count, len(names))
