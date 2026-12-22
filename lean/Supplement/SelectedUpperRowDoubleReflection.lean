module

public import Supplement.SelectedUpperRowDoubleMarginal

/-! Negating the labels and interchanging the two endpoints preserves all
24 directed differences. Reflection of the excluded set therefore
transports the ordinary matching row bound to the column bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows
variable {p : ℕ} [Fact p.Prime]

private theorem reflect_raw (x y : Fin 6→ZMod p) :
    Coll.rawKer sign x y=Coll.rawKer sign (-y) (-x) := by
  classical
  change OrdinaryEdge.raw x y=OrdinaryEdge.raw (-y) (-x)
  rw [OrdinaryEdge.raw_value,OrdinaryEdge.raw_value]
  have d : OrdinaryEdge.disjointRows x y ↔ OrdinaryEdge.disjointRows (-y) (-x) := by
    unfold OrdinaryEdge.disjointRows
    constructor
    · intro h i j e
      exact h j i (neg_injective e).symm
    · intro h i j e
      exact h j i (congrArg Neg.neg e.symm)
  have s : OrdinaryEdge.edgesOK x y ↔ OrdinaryEdge.edgesOK (-y) (-x) := by
    unfold OrdinaryEdge.edgesOK
    simp only [Pi.neg_apply,show ∀ a b : ZMod p,-a- -b=b-a from fun _ _=>by abel]
    exact ⟨fun h i j neq=>h j i (Ne.symm neq), fun h i j neq=>h j i (Ne.symm neq)⟩
  rw [d,s]

private theorem reflect_mem (M : Finset (ZMod p)) (x : Fin 6→ZMod p) :
    x∈tuples M ↔ -x∈tuples (M.image Neg.neg) := by
  classical
  simp only [tuples,pinLab,pinAllowed,zeroPins,mem_filter,mem_univ,true_and,ne_eq,not_true_eq_false,
    false_implies,forall_const,and_true,Pi.neg_apply,mem_image]
  constructor
  · rintro ⟨hi,ha⟩
    exact ⟨fun a b e=>hi a b (neg_injective e),fun j ⟨a,hm,eq⟩=>ha j ((neg_injective eq) ▸ hm)⟩
  · rintro ⟨hi,ha⟩
    exact ⟨fun a b e=>hi a b (congrArg Neg.neg e),fun j h=>ha j ⟨x j,h,rfl⟩⟩

theorem second_raw (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    nrm μ (fun x => kone' μ (Coll.rawKer sign) x - 1) ≤ 21*(√(p:ℝ))⁻¹ := by
  classical
  let e := Equiv.neg (Fin 6→ZMod p)
  let N := M.image Neg.neg
  let ν := μ.map e
  have weight (x) : μ.weight x=ν.weight (e x) := by simp only [ν,map_equiv_weight,Equiv.symm_apply_apply]
  have card : (tuples M).card=(tuples N).card := card_equiv e (reflect_mem M)
  have hν (x) : ν.weight x=if x∈tuples N then ((tuples N).card:ℝ)⁻¹ else 0 := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [←weight,hμ,card]
    simp only [show y∈tuples M ↔ e y∈tuples N from reflect_mem M y]
  have K (x) : kone' μ (Coll.rawKer sign) x=kone ν (Coll.rawKer sign) (e x) :=
    kone_equiv e weight (T:=fun y z=>Coll.rawKer sign z y) (T':=Coll.rawKer sign)
      (fun y z=>reflect_raw z y) x
  rw [nrm_equiv e weight]
  simp only [K,e.apply_symm_apply]
  exact first_raw hp h3 W N (card_image_le.trans hM) ν hν

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
