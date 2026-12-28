#!/usr/bin/env python3
"""Generate *untrusted* certificate proposals from the archived TSVs.
Lean proves their correctness; no Python result is an axiom or proof input.
"""
from fractions import Fraction as F
from pathlib import Path
import csv
ROOT = Path(__file__).resolve().parent

def q(x):
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f'({x.numerator} / {x.denominator})'

def listlit(xs):
    return '[' + ', '.join(map(str, xs)) + ']'

def cover(v, r):
    intervals = [(F(k-r, d), F(k+r, d), d, k) for d in v for k in range(d+1)]
    x = F(0)
    out = []
    while x < 1:
        left,right,d,k = max((i for i in intervals if i[0] <= x), key=lambda i: (i[1], -i[2], -i[3]))
        if right <= x:
            raise ValueError(f'not covered: {v}, {r}, {x}')
        b = min(right, F(1))
        out.append((x,b,d,k))
        x = b
    return out

def upper_proof(parts, indent=2):
    pre = ' '*indent
    if len(parts) == 1:
        a,b,d,k = parts[0]
        return [pre+f'exact upper_piece (d := {d}) (k := {k}) (by decide) (by norm_num) (by norm_num)']
    n=len(parts)//2
    lines=[pre+f'refine upper_join (b := {q(parts[n][0])}) ?_ ?_']
    # use bullets for each branch, keeping their own tactic sequence indentation
    for p in (parts[:n],parts[n:]):
        child=upper_proof(p, indent+2)
        lines.append(pre+'· '+child[0].lstrip())
        lines.extend(child[1:])
    return lines

def read(n):
    fname='nine' if n==9 else 'ten'
    with (ROOT/'data'/f'{fname}_sporadic.tsv').open() as f:
        for i,row in enumerate(csv.DictReader(f, delimiter='\t'), 1):
            v = list(map(int,row['speeds'].split()))
            assert len(v)==n
            yield f'v{n}_{i}',v, F(row['loneliness']),F(row['attaining_time']),int(row['squared_norm'])

sets=[*read(9),*read(10)]
lines=['import LonelyRunner.Basic', '', '/-! Generated explicit interval and point certificates. See generate.py. -/', 'namespace LonelyRunner', 'set_option maxHeartbeats 0', '']
stats=[]
for name,v,r,t,norm in sets:
    parts=cover(v,r)
    stats.append((name,len(parts)))
    lines.extend([f'def {name} : List ℕ := {listlit(v)}', '',f'theorem {name}_upper : UpperOn {name} {q(r)} 0 1 := by'])
    lines+=upper_proof(parts)
    lines.extend(['',f'theorem {name}_lower : Feasible {name} {q(r)} := by',f'  refine ⟨{q(t)}, ?_⟩', '  intro d hd',f'  change d ∈ {listlit(v)} at hd', '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd', '  rcases hd with '+ ' | '.join(['rfl']*len(v))])
    for d in v:
        m=(d*t).__floor__()
        lines.append(f'  · exact lower_cell (m := {m}) (by norm_num) (by norm_num) (by norm_num)')
    lines.extend(['',f'theorem {name}_exact : ExactLoneliness {name} {q(r)} := exact_of_cover {name}_lower {name}_upper',f'theorem {name}_value : loneliness {name} = {q(r)} := exact_value {name}_exact',''])
lines.append('end LonelyRunner\n')
(ROOT/'LonelyRunner'/'Sporadic.lean').write_text('\n'.join(lines))
# The arithmetic endpoints are literal and every decision is kernel checked.
lines=['import LonelyRunner.Sporadic','','namespace LonelyRunner','set_option maxHeartbeats 0','',
       'def sqNorm (v : List ℕ) : ℕ := (v.map (fun d => d * d)).sum',
       'def primitive (v : List ℕ) : Prop := v.foldl Nat.gcd 0 = 1','',
       'def HasAdditiveTriple (v : List ℕ) : Prop := ∃ a b c : ℕ, a ∈ v ∧ b ∈ v ∧ c ∈ v ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c','']
for name,v,r,t,norm in sets:
    a,b,c=next((a,b,a+b) for a in v for b in v if a<b and a+b in v)
    n = len(v)
    lines += [f'theorem {name}_length : {name}.length = {n} := by decide',f'theorem {name}_nodup : {name}.Nodup := by decide',f'theorem {name}_positive : ∀ d ∈ {name}, 0 < d := by',f'  intro d hd; change d ∈ {listlit(v)} at hd','  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd','  rcases hd with '+' | '.join(['rfl']*len(v))+' <;> decide',f'theorem {name}_primitive : primitive {name} := by unfold primitive; decide',f'theorem {name}_norm : sqNorm {name} = {norm} := by decide',f'theorem {name}_triple : HasAdditiveTriple {name} := by',f'  exact ⟨{a}, {b}, {c}, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩',f'theorem {name}_below : loneliness {name} < (1 : ℝ) / {n} := by rw [{name}_value]; norm_num','']
for n in (9,10):
    names=[name for name, v,r,t,norm in sets if len(v)==n]
    mx=max(norm for name,v,r,t,norm in sets if len(v)==n)
    lines += [f'def sporadic{n} : List (List ℕ) := {listlit(names)}',f'theorem sporadic{n}_max_norm : ((sporadic{n}.map sqNorm).foldl max 0) = {mx} := by decide','']
lines.append('end LonelyRunner\n')
(ROOT/'LonelyRunner'/'Arithmetic.lean').write_text('\n'.join(lines))
for name,count in stats: print(name,count)
print('Total interval certificates',sum(n for _,n in stats))
