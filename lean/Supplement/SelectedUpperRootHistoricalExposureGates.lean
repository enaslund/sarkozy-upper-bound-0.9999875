module

public import Supplement.SelectedUpperRootHistoricalExposureFibres
public import Supplement.SelectedUpperRootHistoricalExposureGeometry

/-! The oriented sign and the events prescribing successive neighbours. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings
variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

def edgeSign (G : OrientedGraph W) (k j : W) : ℤ :=
  if (k,j)∈G.E then 1 else quadraticChar (ZMod p) (-1)

omit [Fintype W] in
theorem edge_sign (G : OrientedGraph W) (k j : W) :
    edgeSign (p:=p) G k j=1 ∨ edgeSign (p:=p) G k j= -1 := by
  unfold edgeSign
  split_ifs
  · exact Or.inl rfl
  · exact quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0))

omit [Fintype W] in
theorem sign_ne (G : OrientedGraph W) (k j : W) {a b : ZMod p}
    (h : quadraticChar (ZMod p) (b-a)=edgeSign (p:=p) G k j) : b≠a := by
  intro e
  rw [e,sub_self,quadraticChar_zero] at h
  rcases edge_sign (p:=p) G k j with h'|h' <;> omega

private theorem reverse_sub {K : Type*} [Field K] (a b : K) : a-b=(-1)*(b-a) := by ring

omit [Fintype W] in
theorem sign_iff (G : OrientedGraph W) (k j : W) (he : (k,j)∈G.E ∨ (j,k)∈G.E) (b a : ZMod p) :
    quadraticChar (ZMod p) (b-a)=edgeSign (p:=p) G k j ↔
      ((k,j)∈G.E → quadraticChar (ZMod p) (b-a)=1) ∧ ((j,k)∈G.E → quadraticChar (ZMod p) (a-b)=1) := by
  by_cases h : (k,j)∈G.E
  · simp [edgeSign,h,G.oriented k j h]
  · have h' := he.resolve_left h
    have rev : quadraticChar (ZMod p) (a-b) = quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (b-a) :=
      (congrArg (quadraticChar (ZMod p)) (reverse_sub a b)).trans (map_mul _ _ _)
    have hs (u v : ℤ) (hu : u=1 ∨ u= -1) : v=u ↔ u*v=1 := by
      rcases hu with rfl|rfl <;> constructor <;> intro hv <;> linarith only [hv]
    rw [edgeSign,ite_eq_right h,rev]
    simp only [h,h',false_implies,true_implies,true_and]
    exact hs _ _ (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)))

def Gate (G : OrientedGraph W) (k : W) (A T : Finset W) (z : W→ZMod p) (a : ZMod p) : Prop :=
  a∉A.image z ∧ ∀ v∈T,quadraticChar (ZMod p) (z v-a)=edgeSign (p:=p) G k v

noncomputable def fraction (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p) (k : W) (A T : Finset W) (a : ZMod p) : ℝ := by
  classical exact (∑ z∈pinned G L x A, if Gate G k A T z a then (1:ℝ) else 0)/(pinned G L x A).card

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
