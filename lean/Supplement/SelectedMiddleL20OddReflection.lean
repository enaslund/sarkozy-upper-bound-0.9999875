module

public import Supplement.SelectedMiddleL20OddGeometry

/-! Negate and reverse the core to exchange the first and last two
coordinates of the physical odd completions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
open Finset Sarkozy.L20Cap
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def flip : Fin 4 → Fin 4 := ![2,3,0,1]
theorem flip_twice (k : Fin 4) : flip (flip k)=k := by fin_cases k <;> rfl

def negPair (b : PairT K) : PairT K :=
  ⟨(-b.val.1,-b.val.2), by simpa only [ne_eq,neg_inj] using b.property⟩

def reverseCore (C : CoreT K) : CoreT K := by
  refine ⟨fun k => -(C.val (flip k)),?_,?_,?_,?_,?_⟩
  · intro i j he
    exact (Function.Involutive.injective flip_twice) (C.property.1 (neg_inj.mp he))
  · change quadraticChar _ (-C.val 0- -C.val 2)=1
    simpa only [neg_sub_neg] using C.property.2.1
  · change quadraticChar _ (-C.val 1- -C.val 2)=1
    simpa only [neg_sub_neg] using C.property.2.2.2.1
  · change quadraticChar _ (-C.val 0- -C.val 3)=1
    simpa only [neg_sub_neg] using C.property.2.2.1
  · change quadraticChar _ (-C.val 1- -C.val 3)=1
    simpa only [neg_sub_neg] using C.property.2.2.2.2

theorem reverse_twice (C : CoreT K) : reverseCore (reverseCore C)=C := by
  apply Subtype.ext; funext k
  change -(-(C.val (flip (flip k))))=C.val k
  rw [flip_twice,neg_neg]

theorem reverse_accepts (hm : quadraticChar K (-1)= -1) (z : K) (C : CoreT K) :
    Accepts (-z) (reverseCore C).val ↔ Accepts z C.val := by
  change (chi (-z- -C.val 2)= -1 ∧ chi (-z- -C.val 3)= -1 ∧
    chi (-z- -C.val 0)=1 ∧ chi (-z- -C.val 1)=1) ↔ _
  have h (i : Fin 4) := chi_sub_comm hm (C.val i) z
  simp only [neg_sub_neg,h,neg_eq_iff_eq_neg,neg_neg,Accepts]
  tauto

theorem reverse_slice (hm : quadraticChar K (-1)= -1) (b : PairT K) (k : Fin 4) (v : K) :
    ((odd b).filter fun C => C.val k=v).card =
      ((odd (negPair b)).filter fun C => C.val (flip k)= -v).card := by
  classical
  have memO (b' : PairT K) (D : CoreT K) : D ∈ odd b' ↔ good D b' :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have ge (C : CoreT K) : reverseCore C ∈ odd (negPair b) ↔ C ∈ odd b := by
    rw [memO,memO]; exact and_congr (reverse_accepts hm _ _) (reverse_accepts hm _ _)
  apply card_bij' (fun C _ => reverseCore C) (fun C _ => reverseCore C)
  · intro C h
    obtain ⟨hC,he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(ge C).2 hC,?_⟩
    change - (C.val (flip (flip k)))= -v
    rw [flip_twice,he]
  · intro C h
    obtain ⟨hC,he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(ge (reverseCore C)).1 (by simpa only [reverse_twice] using hC),?_⟩
    change - (C.val (flip k))=v
    rw [he,neg_neg]
  · exact fun C _ => reverse_twice C
  · exact fun C _ => reverse_twice C

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Odd
