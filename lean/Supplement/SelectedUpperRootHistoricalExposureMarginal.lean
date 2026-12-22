module

public import Supplement.SelectedUpperRootHistoricalExposureSigns

/-! Exact marginals before and after exposing an edge. Both probabilities
are expectations under the same actual size-biased law on the remaining
coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings
variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

omit [Fintype W] in
private theorem old_gate (G : OrientedGraph W) (k : W) (A T : Finset W) (hT : T⊆A)
    (j : W) (hj : j∉A) (z : W→ZMod p) (b a : ZMod p) :
    Gate G k (insert j A) T (Function.update z j b) a ↔ Gate G k A T z a ∧ b≠a := by
  have hag (v : W) (hv : v∈A) : Function.update z j b v=z v := Function.update_of_ne (fun (h:v=j)=>hj (h ▸ hv)) _ _
  have hi : (insert j A).image (Function.update z j b)=insert b (A.image z) := by rw [image_insert,Function.update_self,image_congr hag]
  simp only [Gate,hi,mem_insert,not_or]
  constructor
  · rintro ⟨⟨hab,ha⟩,hs⟩
    refine ⟨⟨ha,fun v hv=>?_⟩,Ne.symm hab⟩
    rw [←hag v (hT hv)]
    exact hs v hv
  · rintro ⟨⟨ha,hs⟩,hba⟩
    exact ⟨⟨Ne.symm hba,ha⟩,fun v hv=>by rw [hag v (hT hv)]; exact hs v hv⟩

omit [Fintype W] in
private theorem new_gate (G : OrientedGraph W) (k : W) (A T : Finset W) (hT : T⊆A)
    (j : W) (hj : j∉A) (z : W→ZMod p) (b a : ZMod p) :
    Gate G k (insert j A) (insert j T) (Function.update z j b) a ↔ Gate G k A T z a ∧
      quadraticChar (ZMod p) (b-a)=edgeSign (p:=p) G k j := by
  have he : Gate G k (insert j A) (insert j T) (Function.update z j b) a ↔
      Gate G k (insert j A) T (Function.update z j b) a ∧ quadraticChar (ZMod p) (b-a)=edgeSign (p:=p) G k j := by
    simp only [Gate,mem_insert,forall_eq_or_imp,Function.update_self]
    tauto
  rw [he,old_gate G k A T hT j hj]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · exact fun h=>⟨⟨h.1,sign_ne G k j h.2⟩,h.2⟩

private theorem gated_sum {X : Type*} (B : Finset X) (P : Prop) [Decidable P] (f : X→Prop) [DecidablePred f] :
    (∑ b∈B,if P ∧ f b then (1:ℝ) else 0)=(if P then (1:ℝ) else 0)*((B.filter f).card:ℝ) := by
  by_cases hp : P
  · simp only [hp,true_and,ite_true,one_mul]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  · simp [hp]

/-- Indicator of the conditions already fixed on the other coordinates. -/
noncomputable def previous (G : OrientedGraph W) (k : W) (A T : Finset W) (z : W→ZMod p) (a : ZMod p) : ℝ := by
  classical exact if Gate G k A T z a then 1 else 0

omit [Fintype W] in
theorem previous_cases (G : OrientedGraph W) (k : W) (A T : Finset W) (z : W→ZMod p) (a : ZMod p) :
    previous G k A T z a=0 ∨ previous G k A T z a=1 := by
  classical unfold previous; split_ifs <;> simp

omit [Fintype W] in
theorem previous_avoids (G : OrientedGraph W) (k : W) (A T : Finset W) (z : W→ZMod p) (a : ZMod p)
    (h : previous G k A T z a≠0) : a∉A.image z := by
  classical unfold previous at h
  split_ifs at h with hh
  · exact hh.1
  · exact (h rfl).elim

theorem old_fraction (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A T : Finset W)
    (hT : T⊆A) (j : W) (hj : j∉A) (hl : j∉L) (hn : (pinned G L x (insert j A)).Nonempty) (a : ZMod p) :
    fraction G L x k (insert j A) T a =
      (fibreLaw G L x A j hj hl hn).expect (fun z=>previous G k A T z.val a*different (vertexAdmissible G A z.val j) a) := by
  classical
  unfold fraction
  rw [fibre_average G L x hj hl hn]
  apply FiniteLaw.expect_congr
  intro z
  simp_rw [old_gate G k A T hT j hj]
  rw [gated_sum]
  have h : ((vertexAdmissible G A z.val j).filter fun b=>b≠a)=(vertexAdmissible G A z.val j).erase a := by ext b; simp [and_comm]
  rw [h]
  unfold previous different
  ring

theorem new_fraction (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A T : Finset W)
    (hT : T⊆A) (j : W) (hj : j∉A) (hl : j∉L) (hn : (pinned G L x (insert j A)).Nonempty) (a : ZMod p) :
    fraction G L x k (insert j A) (insert j T) a =
      (fibreLaw G L x A j hj hl hn).expect (fun z=>previous G k A T z.val a*
        signMass (vertexAdmissible G A z.val j) (edgeSign (p:=p) G k j) a) := by
  classical
  unfold fraction
  rw [fibre_average G L x hj hl hn]
  apply FiniteLaw.expect_congr
  intro z
  simp_rw [new_gate G k A T hT j hj]
  rw [gated_sum]
  unfold previous signMass
  ring

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
