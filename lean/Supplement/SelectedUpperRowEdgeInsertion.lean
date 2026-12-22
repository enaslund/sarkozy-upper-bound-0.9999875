module

public import Supplement.SelectedUpperRowEdgeFibres

/-! A uniform conditional bound for adding one arc, summed over every
feasible choice of the other free labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]

structure Step (m price : ℕ) (G H : OrientedGraph V) (u v : V) : Prop where
  edges : G.E=insert (u,v) H.E
  fresh : (u,v)∉H.E
  degree : nbrCount H (frozen u v) u≤9 ∧ nbrCount H (frozen u v) v≤9
  paid : 100*best m (nbrCount H (frozen u v) u) (nbrCount H (frozen u v) v)≤98*price

variable {m price : ℕ}

private theorem unchanged (G H : OrientedGraph V) (u v : V) (s : Step m price G H u v)
    (A : Finset V) (hA : A⊆frozen u v) (t : V) (x : V→ZMod p) :
    vertexAdmissible G A x t=vertexAdmissible H A x t := by
  have eq (a : V) (ha : a∈A) (t : V) : ((a,t)∈G.E ↔ (a,t)∈H.E) ∧ ((t,a)∈G.E ↔ (t,a)∈H.E) := by
    have h := frozen_mem.mp (hA ha)
    simp [s.edges,Prod.mk.injEq,h.1,h.2]
  ext z
  simp only [vertexAdmissible,mem_filter,mem_univ,true_and]
  constructor <;> rintro ⟨i,j,k⟩
  · exact ⟨i,fun a ha e=>j a ha ((eq a ha t).1.mpr e),fun a ha e=>k a ha ((eq a ha t).2.mpr e)⟩
  · exact ⟨i,fun a ha e=>j a ha ((eq a ha t).1.mp e),fun a ha e=>k a ha ((eq a ha t).2.mp e)⟩

private theorem feasible_iff (G H : OrientedGraph V) (u v : V) (s : Step m price G H u v)
    (A : Finset V) (hA : A⊆frozen u v) (x : V→ZMod p) :
    Feasible (ZMod p) G A x ↔ Feasible (ZMod p) H A x := by
  constructor <;> rintro ⟨i,j⟩
  · exact ⟨i,fun e he=>j e (s.edges ▸ mem_insert_of_mem he)⟩
  · refine ⟨i,?_⟩
    intro e he hu hv
    rcases mem_insert.mp (s.edges ▸ he) with rfl | m
    · exact ((frozen_mem.mp (hA hu)).1 rfl).elim
    · exact j e m hu hv

private theorem base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    {G H : OrientedGraph V} (u v : V) (s : Step m price G H u v)
    (small : (frozen u v).card≤ m) (hm : m≤34) (cap : price≤20000000) (x : V→ZMod p) (hx : Feasible (ZMod p) H (frozen u v) x) :
    Real.exp (-((price:ℝ)/(p:ℝ)))*(extCount H (frozen u v) x:ℝ)≤2*extCount G (frozen u v) x ∧
    2*(extCount G (frozen u v) x:ℝ)≤Real.exp ((price:ℝ)/(p:ℝ))*(extCount H (frozen u v) x:ℝ) := by
  let R := frozen u v
  have eG : (u,v)∈G.E := s.edges ▸ mem_insert_self _ _
  have hne : u≠v := by rintro rfl;exact G.loopless _ eG
  have noG := G.oriented u v eG
  have noH : (v,u)∉H.E := fun m=>noG (s.edges ▸ mem_insert_of_mem m)
  have eqE := terminal H x u v hne false (by simpa only [Bool.false_eq_true,iff_false] using s.fresh) noH hx
  have eqF := terminal G x u v hne true (by simpa only [iff_true] using eG) noG ((feasible_iff G H u v s R (Subset.refl _) x).mpr hx)
  rw [unchanged G H u v s R (Subset.refl _) u x,unchanged G H u v s R (Subset.refl _) v x] at eqF
  let f := cellOf H R x u
  let g := cellOf H R x v
  have inj : Set.InjOn x (R : Set V) := fun a ha b hb=>hx.1 a ha b hb
  have a : f.roots.card=nbrCount H R u := degree_exact H R x u inj
  have b : g.roots.card=nbrCount H R v := degree_exact H R x v inj
  have bias := pair_ratio hp h3 W TV (card_image_le.trans small) hm f g
    (a.trans_le s.degree.1) (b.trans_le s.degree.2) cap (by rw [a,b];exact s.paid)
  rw [eqE,eqF,←values_vertex h3 H R x (fun a ha b hb=>hx.1 a ha b hb) u,
    ←values_vertex h3 H R x (fun a ha b hb=>hx.1 a ha b hb) v]
  exact bias

theorem count (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    {G H : OrientedGraph V} (u v : V) (s : Step m price G H u v) (small : (frozen u v).card≤ m) (hm : m≤34) (cap : price≤20000000)
    (A : Finset V) (hA : A⊆frozen u v) (x : V→ZMod p) :
    Real.exp (-((price:ℝ)/(p:ℝ)))*(extCount H A x:ℝ)≤2*extCount G A x ∧
    2*(extCount G A x:ℝ)≤Real.exp ((price:ℝ)/(p:ℝ))*(extCount H A x:ℝ) := by
  classical
  by_cases h : Feasible (ZMod p) H A x
  · by_cases full : A=frozen u v
    · subst A;exact base hp h3 W TV u v s small hm cap x h
    · obtain ⟨t,ht,missing⟩ := exists_of_ssubset ((ssubset_iff_subset_ne ..).mpr ⟨hA,full⟩)
      let B := insert t A
      have hB : B⊆frozen u v := insert_subset ht hA
      have Hc (c : ZMod p) := count hp h3 W TV u v s small hm cap B hB (Function.update x t c)
      rw [extCount_insert H x missing,extCount_insert G x missing,unchanged G H u v s A hA t x]
      push_cast
      simp only [mul_sum]
      exact ⟨sum_le_sum fun c _=>(Hc c).1, sum_le_sum fun c _=>(Hc c).2⟩
  · have q : extCount H A x=0 := by by_contra nz;exact h (feasible_of_extCount_ne_zero H nz)
    have z : extCount G A x=0 := by by_contra nz;exact h ((feasible_iff G H u v s A hA x).mp (feasible_of_extCount_ne_zero G nz))
    simp [q,z]
termination_by (frozen u v \ A).card
decreasing_by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun z hz=>mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h=>(mem_sdiff.mp hz).2 (mem_insert_of_mem h)⟩,?_⟩
  intro eq
  have m : t∈frozen u v \ A := mem_sdiff.mpr ⟨ht,missing⟩
  exact (mem_sdiff.mp (eq ▸ m)).2 (mem_insert_self ..)

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
