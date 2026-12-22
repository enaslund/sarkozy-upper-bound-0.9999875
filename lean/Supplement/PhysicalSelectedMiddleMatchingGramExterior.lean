module

public import Supplement.PhysicalSelectedMiddleMatchingBackgroundParts
public import Sarkozy.RecordExpansion.SubsetExpansion

/-! The actual positive Gram product outside any finite set splits into
the all-invariant product and the sum of the terms containing a generic
tag. The complete product and every marked term have the common R₅ symmetry. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.EnvelopeSteps Sarkozy.Envelopes
  Sarkozy.RecordExpansion ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

local notation "blocks" => paperAtomMap blockMap

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H
abbrev OutsideLabel (L : ℕ) (S : Finset (ScaleAtom L)) := POut (m₀:=paperM0) (blk:=blocks) (p:=paperTail) L S

private theorem outside_moves {J : Type} [Fintype J] [DecidableEq J] {X : J→Type}
    [∀j,Fintype (X j)] [∀j,DecidableEq (X j)] (r : Fin 6) (K : ∀j,SlotMeasure (X j))
    (h : ∀j,slotPush (slotEquiv r) (K j)=K j) : slotPush (slotEquiv r) (tensorLaw K)=tensorLaw K := by
  rw [slotPush_tensorLaw]
  exact congrArg tensorLaw (funext h)

noncomputable def exteriorTerm (L : ℕ) (S : Finset (ScaleAtom L)) (f : {a // a∉S}→Bool) : SlotMeasure (OutsideLabel L S) :=
  tensorLaw fun a : {a // a∉S}=>if f a then genericPart hW L a.1 else invariantPart U H L a.1

noncomputable def invariantOut (L : ℕ) (S : Finset (ScaleAtom L)) : SlotMeasure (OutsideLabel L S) :=
  tensorLaw fun a : {a // a∉S}=>invariantPart U H L a.1

noncomputable def genericOut (L : ℕ) (S : Finset (ScaleAtom L)) : SlotMeasure (OutsideLabel L S) :=
  N0Out (D) L S-invariantOut U H L S

theorem positive_terms (L : ℕ) (S : Finset (ScaleAtom L)) (f : {a // a∉S}→Bool) :
    reservedCut.Positive (exteriorTerm U H L S f) := by
  apply ReflectionCut.Positive.tensor
  intro a
  split
  · exact genericPart_positive _ _
  · exact invariant_positive U H L a.1

theorem terms_reflected (L : ℕ) (S : Finset (ScaleAtom L)) (f : {a // a∉S}→Bool) :
    slotPush (slotEquiv 1) (exteriorTerm U H L S f)=exteriorTerm U H L S f := by
  apply outside_moves
  intro a
  split
  · exact genericPart_moves U H L a.1
  · exact invariant_moves U H L a.1 1

theorem invariantOut_positive (L : ℕ) (S : Finset (ScaleAtom L)) : reservedCut.Positive (invariantOut U H L S) :=
  ReflectionCut.Positive.tensor fun a=>invariant_positive U H L a.1

theorem invariantOut_moves (L : ℕ) (S : Finset (ScaleAtom L)) (r : Fin 6) :
    slotPush (slotEquiv r) (invariantOut U H L S)=invariantOut U H L S :=
  outside_moves r _ fun a=>invariant_moves U H L a.1 r

theorem exterior_expansion (L : ℕ) (S : Finset (ScaleAtom L)) :
    N0Out (D) L S=∑ f,exteriorTerm U H L S f := by
  let I (a : {a // a∉S}) := invariantPart U H L a.1
  let E (a : {a // a∉S}) := genericPart hW L a.1
  have h (a : {a // a∉S}) : (D).GB.N₀ L a.1=I a+E a := (sub_add_cancel _ _).symm
  calc N0Out (D) L S=tensorLaw (fun a : {a // a∉S}=>I a+E a) :=
         congrArg tensorLaw (funext h)
       _ = _ := tensorLaw_add_eq_sum I E

private theorem difference_sum {J M : Type} [Fintype J] [DecidableEq J] [AddCommGroup M]
    (f : J→M) (t : J) (u v : M) (he : u=∑j,f j) (ht : f t=v) :
    u-v=∑j∈univ.erase t,f j := by
  rw [he,←Finset.sum_erase_add (s:=univ) f (mem_univ t),ht,add_sub_cancel_right]

private theorem term_zero {J : Type} [Fintype J] [DecidableEq J] {X : J→Type}
    [∀j,Fintype (X j)] [∀j,DecidableEq (X j)] (I E : ∀j,SlotMeasure (X j)) :
    tensorLaw (fun j=>if false=true then E j else I j)=tensorLaw I := by
  simp only [Bool.false_eq_true,ite_false]

theorem genericOut_eq (L : ℕ) (S : Finset (ScaleAtom L)) :
    genericOut U H L S=∑f∈univ.erase (fun _ : {a // a∉S}=>false),exteriorTerm U H L S f :=
  difference_sum (exteriorTerm U H L S) (fun _=>false) (N0Out (D) L S) (invariantOut U H L S)
    (exterior_expansion U H L S) (term_zero (fun a : {a // a∉S}=>invariantPart U H L a.1)
      (fun a=>genericPart hW L a.1))

theorem genericOut_positive (L : ℕ) (S : Finset (ScaleAtom L)) : reservedCut.Positive (genericOut U H L S) := by
  rw [genericOut_eq U H L S]
  exact ReflectionCut.Positive.sum _ (fun f _=>positive_terms U H L S f)

private theorem move_difference {X : Type} [Fintype X] (N I : SlotMeasure X)
    (hN : slotPush (slotEquiv 1) N=N) (hI : slotPush (slotEquiv 1) I=I) :
    slotPush (slotEquiv 1) (N-I)=N-I := by
  apply LinearMap.ext
  intro F
  exact congrArg₂ (·-·) (congrArg (fun P : SlotMeasure X=>P F) hN) (congrArg (fun P : SlotMeasure X=>P F) hI)

theorem genericOut_reflected (L : ℕ) (S : Finset (ScaleAtom L)) :
    slotPush (slotEquiv 1) (genericOut U H L S)=genericOut U H L S :=
  move_difference (N0Out (D) L S) (invariantOut U H L S)
    (outside_moves 1 (fun a : {a // a∉S}=>(D).GB.N₀ L a.1) (fun a=>production_gram_moves U H L a.1))
    (invariantOut_moves U H L S 1)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
