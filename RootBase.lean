import LonelyRunner.ModularLift

/-! Logical root search rules. Finite certificates can use these lemmas
without assuming that an external executable enumerated every branch. -/
namespace LonelyRunner

def badClause (n m t : ℕ) (avail : Finset ℕ) : Finset ℕ :=
  avail.filter (fun d => n*folded m (t*d) < m)

/-- Root witnesslessness is precisely the hitting-set condition. -/
theorem root_hits_iff {v : List ℕ} {n m : ℕ} {avail : Finset ℕ}
    (hv : ∀ d ∈ v, d ∈ avail) : GridWitnessless v n m ↔
    ∀ t < m, (v.toFinset ∩ badClause n m t avail).Nonempty := by
  constructor
  · intro h t ht
    have hb := h t ht
    unfold GridGood at hb
    push_neg at hb
    obtain ⟨d,hd,hbad⟩ := hb
    exact ⟨d, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hd, Finset.mem_filter.mpr ⟨hv d hd, hbad⟩⟩⟩
  · intro h t ht hg
    obtain ⟨d,hd⟩ := h t ht
    obtain ⟨hdv,hbad⟩ := Finset.mem_inter.mp hd
    exact (not_lt_of_ge (hg d (List.mem_toFinset.mp hdv))) (Finset.mem_filter.mp hbad).2

/-- Empty restricted clauses cannot be hit by any remaining extension. -/
theorem empty_clause_prune {A : Type} [DecidableEq A] {clause avail extension : Finset A}
    (he : extension ⊆ avail) (hc : clause ∩ avail = ∅) : ¬ (clause ∩ extension).Nonempty := by
  intro h
  obtain ⟨d,hd⟩ := h
  have hh := Finset.mem_inter.mp hd
  have : d ∈ clause ∩ avail := Finset.mem_inter.mpr ⟨hh.1,he hh.2⟩
  rw [hc] at this
  exact Finset.not_mem_empty d this

/-- Pairwise disjoint restricted clauses require distinct hits. This proves
the combinatorial packing prune, independently of any greedy packing algorithm. -/
theorem disjoint_clause_capacity {A : Type} [DecidableEq A] (clauses : Finset (Finset A))
    (chosen : Finset A)
    (hpair : ∀ a ∈ clauses, ∀ b ∈ clauses, a ≠ b → Disjoint a b)
    (hhit : ∀ a ∈ clauses, (a ∩ chosen).Nonempty) : clauses.card ≤ chosen.card := by
  classical
  have hh (a : {x // x ∈ clauses}) : ∃ d : A, d ∈ a.val ∩ chosen := hhit a.val a.property
  choose f hf using hh
  have hcard : clauses.attach.card ≤ chosen.card := Finset.card_le_card_of_injOn f
    (fun a _ => (Finset.mem_inter.mp (hf a)).2) (by
      intro a _ b _ he
      by_contra hn
      have hab : a.val ≠ b.val := fun h => hn (Subtype.ext h)
      have hdis := hpair a.val a.property b.val b.property hab
      have ha := (Finset.mem_inter.mp (hf a)).1
      have hb := (Finset.mem_inter.mp (hf b)).1
      exact (Finset.disjoint_left.mp hdis ha) (he ▸ hb))
  simpa using hcard

/-- A one-slot extension hits all remaining clauses iff the chosen element
belongs to every remaining restricted clause. -/
theorem last_slot_iff {A : Type} [DecidableEq A] (clauses : Finset (Finset A)) (x : A) :
    (∀ a ∈ clauses, (a ∩ {x}).Nonempty) ↔ ∀ a ∈ clauses, x ∈ a := by
  constructor
  · intro h a ha
    obtain ⟨d,hd⟩ := h a ha
    obtain ⟨hd1,hd2⟩ := Finset.mem_inter.mp hd
    simpa using (Finset.mem_singleton.mp hd2) ▸ hd1
  · intro h a ha
    exact ⟨x,Finset.mem_inter.mpr ⟨h a ha,Finset.mem_singleton.mpr rfl⟩⟩

/-- All values 1..h, each once, form the required folded support for the
small-prime pilot. -/
def rootSupport (h : ℕ) := List.range' 1 h

theorem rootSupport_mem {h a : ℕ} : a ∈ rootSupport h ↔ 1 ≤ a ∧ a ≤ h := by
  unfold rootSupport
  rw [List.mem_range'_1]
  omega

/-- If every possible folded root value is the sole bad residue for some
multiplier, witnesslessness forces the entire support to occur. -/
theorem forced_full_support {v : List ℕ} {n m h : ℕ}
    (hbound : ∀ d ∈ v, 1 ≤ d ∧ d ≤ h)
    (hbad : ∀ a : Fin h, ∃ t : Fin m, ∀ b : Fin h,
      n*folded m (t.val*(b.val+1)) < m ↔ b=a)
    (hno : GridWitnessless v n m) : ∀ a ∈ rootSupport h, a ∈ v := by
  intro a ha
  have ha' := rootSupport_mem.mp ha
  let ai : Fin h := ⟨a-1, by omega⟩
  obtain ⟨t,ht⟩ := hbad ai
  by_contra hn
  apply hno t.val t.isLt
  intro d hd
  obtain ⟨hd1,hd2⟩ := hbound d hd
  let di : Fin h := ⟨d-1, by omega⟩
  have he : di.val+1=d := by dsimp [di]; omega
  by_contra! hlt
  have hh : di=ai := (ht di).mp (by rwa [he])
  have hh' := congrArg Fin.val hh
  change d-1=a-1 at hh'
  have : d=a := by omega
  exact hn (this ▸ hd)

/-- Removing the forced support leaves exactly the extra multiplicities.
The output is a permutation statement, not just a count. -/
theorem root_extra_decomposition {v : List ℕ} {h n : ℕ}
    (hv : v.length=n) (hs : ∀ a ∈ rootSupport h, a ∈ v) :
    ∃ extra : List ℕ, extra.length=n-h ∧ (∀ d ∈ extra, d ∈ v) ∧
      v.Perm (rootSupport h ++ extra) := by
  have hnodup : (rootSupport h).Nodup := List.nodup_range'
  have hsub : (↑(rootSupport h) : Multiset ℕ) ≤ (↑v : Multiset ℕ) :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnodup)).mpr (by
      intro a ha; exact Multiset.mem_coe.mpr (hs a (Multiset.mem_coe.mp ha)))
  let extra := v.diff (rootSupport h)
  have hp : v.Perm (rootSupport h ++ extra) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add, add_comm]
    change (↑v : Multiset ℕ) = ↑(v.diff (rootSupport h)) + ↑(rootSupport h)
    rw [← Multiset.coe_sub, Multiset.sub_add_cancel hsub]
  have hlen := hp.length_eq
  rw [hv, List.length_append] at hlen
  simp only [rootSupport, List.length_range'] at hlen
  exact ⟨extra, by omega, fun d hd => List.diff_subset _ _ hd, hp⟩

end LonelyRunner
