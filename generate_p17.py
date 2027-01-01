from pathlib import Path
import json
root=Path(__file__).resolve().parent
out=Path(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else root/'LonelyRunner'
out.mkdir(parents=True,exist_ok=True)
rs=json.loads((root/'p17_directions.json').read_text())
w=[(v,t,m) for v,t,m in rs if m]
assert len(w)==39
s='''import LonelyRunner.P19Directions
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def p17Witnesses : List (List ℕ × ℕ × ℕ) := [
'''+',\n'.join(f'  ({v}, {t}, {m})' for v,t,m in w)+'''
]
def p17Candidates : List (List ℕ) := v10_1 :: v10_2 :: p17Witnesses.map Prod.fst

theorem p17_candidates_count : p17Candidates.length=41 := by decide
theorem p17_candidates_nodup : p17Candidates.Nodup := by decide
theorem p17_witnesses_count : p17Witnesses.length=39 := by decide

theorem p17_witness_table : ∀ i : Fin p17Witnesses.length,
    let w := p17Witnesses.get i
    0 < w.2.2 ∧ w.1.all (fun d => decide (w.2.2 ≤ 10*folded w.2.2 (w.2.1*d)))=true := by decide

theorem p17_witness_sound {w : List ℕ × ℕ × ℕ} (hw : w ∈ p17Witnesses) :
    Feasible w.1 (1/10) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hw
  obtain ⟨hm,hg⟩ := p17_witness_table i
  exact grid_witness_sound (by decide : 0<10) hm
    (by simpa only [GridGood,List.all_eq_true,decide_eq_true_eq] using hg)

theorem p17_candidate_survivor {v : List ℕ} (hv : v ∈ p17Candidates)
    (hnear : ¬ Feasible v (1/10)) : v=v10_1 ∨ v=v10_2 := by
  simp only [p17Candidates,List.mem_cons,List.mem_map] at hv
  rcases hv with he|he|⟨w,hw,rfl⟩
  · exact Or.inl he
  · exact Or.inr he
  · exact False.elim (hnear (p17_witness_sound hw))

theorem v10_2_near : ¬ Feasible v10_2 (1/10) := by
  intro h
  have hh := v10_2_exact.2 h
  norm_num at hh
end LonelyRunner
'''
(out/'P17Directions.lean').write_text(s)
files=sorted((root/'p17_data').glob('cert_*.txt'),key=lambda p:int(p.stem.split('_')[1]))
mods=[int(f.stem.split('_')[1]) for f in files]
assert mods==[17*2**i for i in range(1,14)]
s='''import LonelyRunner.SievedTree
import LonelyRunner.P17Directions
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 20000

'''
for m in mods:s+=f'def p17Layer{m} : SievedLayer := parseSievedLayer (include_str "../p17_data/cert_{m}.txt")\n'
for i,m in enumerate(mods):
 cur='roots17' if i==0 else f'p17Layer{mods[i-1]}.next.toList'
 s+=f'theorem p17_layer{m}_native : sievedLayerOK p17Candidates {m//2} ({cur}) p17Layer{m} = true := by native_decide\n'
s+=f'theorem p17_final_empty_native : p17Layer{mods[-1]}.next.toList.isEmpty = true := by native_decide\n'
s+='def p17Layers : List SievedLayer := ['+','.join(f'p17Layer{m}' for m in mods)+']\n'
expr=f'(p17Layer{mods[-1]}.next.toList.isEmpty)'
for i in reversed(range(len(mods))):
 m=mods[i];cur='roots17' if i==0 else f'p17Layer{mods[i-1]}.next.toList'
 expr=f'(sievedLayerOK p17Candidates {m//2} ({cur}) p17Layer{m} && {expr})'
s+='theorem p17_tree_native : sievedTreeOK p17Candidates 17 roots17 p17Layers = true := by\n'
s+='  change '+expr+' = true\n'
s+='  simp only ['+','.join(f'p17_layer{m}_native' for m in mods)+',p17_final_empty_native,Bool.true_and]\n'
s+='''
theorem p17_classified_short_native (v : List ℕ) (hlen : v.length=10)
    (havoid : ∀ d ∈ v, ¬ 17 ∣ d) (hnear : ¬ Feasible v (1/10))
    (hprim : primitive v) (hsieve : DivisibilitySieve10 v) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 13 ∧ ClassifiedShort p17Candidates (17*2^k) v := by
  have hh := sieved_tree_sound (by decide : 0 < 17) p17_tree_native hnear
    (primitive_has_odd hprim) hsieve (actual_root17_odd v hlen havoid hnear)
  simpa only [p17Layers,List.length_cons,List.length_nil] using hh
#print axioms p17_classified_short_native
end LonelyRunner
'''
(out/'P17Native.lean').write_text(s)
