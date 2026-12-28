#!/usr/bin/env python3
"""Propose candidate root orbits and certificates for three small primes.
The Lean finite predicates prove the coverage and orbit separation themselves.
"""
from itertools import combinations_with_replacement
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def fold(p,x):
    r=x%p; return min(r,p-r)
def canon(p,v):
    return min(tuple(sorted(fold(p,u*d) for d in v)) for u in range(1,p))

def ll(v): return '['+', '.join(map(str,v))+']'
def reps(p,n):
    h=p//2; k=n-h
    return sorted(set(canon(p,tuple(range(1,h+1))+ex) for ex in combinations_with_replacement(range(1,h+1),k)))

lines=['import LonelyRunner.RootBase','','/-! Exact root-stage pilot for p=13 (nine speeds), p=17,19 (ten speeds). -/','namespace LonelyRunner','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']
for p,n in [(13,9),(17,10),(19,10)]:
    h=p//2; k=n-h; rep=reps(p,n); r=len(rep)
    names='abc'[:k]; args=' '.join(names); vars=' '.join(f'{a}' for a in names)
    extras=ll([f'{a}.val+1' for a in names])
    lines += [f'def roots{p} : List (List ℕ) := {ll([ll(a) for a in rep])}','',
              f'theorem roots{p}_count : roots{p}.length={r} := by decide',
              f'theorem root{p}_single_bad : ∀ a : Fin {h}, ∃ t : Fin {p}, ∀ b : Fin {h},',f'    {n}*folded {p} (t.val*(b.val+1)) < {p} ↔ b=a := by decide','',
              f'theorem root{p}_table ( {vars} : Fin {h}) :',f'    ∃ u : Fin {p}, ∃ i : Fin roots{p}.length, 0 < u.val ∧',f'      ((rootSupport {h} ++ {extras}).map (fun d => folded {p} (u.val*d))).Perm (roots{p}.get i) := by',
              f'  revert {args}', '  decide','',
              f'theorem roots{p}_distinct_orbits : ∀ i j : Fin roots{p}.length, ∀ u : Fin {p},',f'    0 < u.val → ((roots{p}.get i).map (fun d => folded {p} (u.val*d))).Perm (roots{p}.get j) → i=j := by decide','',
              f'theorem roots{p}_witnessless_check : ∀ i : Fin roots{p}.length, ∀ t : Fin {p},',f'    ((roots{p}.get i).any (fun d => {n}*folded {p} (t.val*d) < {p})) = true := by decide','',
              f'theorem root{p}_cover (v : List ℕ) (hlen : v.length={n})',f'    (hbound : ∀ d ∈ v, 1 ≤ d ∧ d ≤ {h}) (hno : GridWitnessless v {n} {p}) :',f'    ∃ u : ℕ, 0 < u ∧ u < {p} ∧ ∃ r ∈ roots{p}, (v.map (fun d => folded {p} (u*d))).Perm r := by',
              f'  have hs := forced_full_support hbound root{p}_single_bad hno',
              f'  obtain ⟨extra, hlen\', he, hp⟩ := root_extra_decomposition hlen hs',f'  change extra.length={k} at hlen\'']
    lemma={1:'length_eq_one_iff',2:'length_eq_two',3:'length_eq_three'}[k]
    lines.append(f'  obtain ⟨{", ".join(names)}, rfl⟩ := List.{lemma}.mp hlen\'')
    for a in names:
        lines += [f'  obtain ⟨h{a}1,h{a}2⟩ := hbound {a} (he {a} (by simp))',f'  let {a}i : Fin {h} := ⟨{a}-1, by omega⟩',f'  have h{a} : {a}i.val+1={a} := by dsimp [{a}i]; omega']
    lines += [f'  obtain ⟨u,i,hu,hr⟩ := root{p}_table '+ ' '.join(a+'i' for a in names),f'  rw [{", ".join("h"+a for a in names)}] at hr',f'  exact ⟨u.val,hu,u.isLt,roots{p}.get i,List.get_mem _ _,(hp.map _).trans hr⟩','']
    print(p,n,r,rep)
lines += ['end LonelyRunner\n']
(ROOT/'LonelyRunner'/'RootPilot.lean').write_text('\n'.join(lines))
