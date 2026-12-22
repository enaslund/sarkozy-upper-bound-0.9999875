module

public import Supplement.PhysicalUpperSoftNinePhase
public import Supplement.PhysicalUpperSoftNineTestDD10
public import Supplement.PhysicalUpperSoftNineTestDD11
public import Supplement.PhysicalUpperSoftNineTestDD12
public import Supplement.PhysicalUpperSoftNineTestDD20
public import Supplement.PhysicalUpperSoftNineTestDD21
public import Supplement.PhysicalUpperSoftNineTestDD22
public import Supplement.PhysicalUpperSoftNineTestDS10
public import Supplement.PhysicalUpperSoftNineTestDS11
public import Supplement.PhysicalUpperSoftNineTestDS20
public import Supplement.PhysicalUpperSoftNineTestDS21
public import Supplement.PhysicalUpperSoftNineTestSD00
public import Supplement.PhysicalUpperSoftNineTestSD01
public import Supplement.PhysicalUpperSoftNineTestSD02
public import Supplement.PhysicalUpperSoftNineTestSD10
public import Supplement.PhysicalUpperSoftNineTestSD11
public import Supplement.PhysicalUpperSoftNineTestSD12

/-! The printed symmetric and skew star caps for every changed DD, DS and SD
record, with the physical signed matrices and the complete higher-star block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Sarkozy.UpperComparison Sarkozy.PartV Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC

private theorem four {C : Bool → Bool → Prop} (a : C false false) (b : C false true)
    (c : C true false) (d : C true true) : ∀ s t,C s t := by
  intro s t
  cases s <;> cases t <;> assumption

theorem changed_checks (k : Fin 3) (φ : Pat (st k)) (hc : upperFate (true,⟨st k,φ⟩)=.changed) :
    ∀ s t, PSD.check (realTest (old k) (new φ) (cap k s) s t)=true := by
  fin_cases k
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 3 at b
    fin_cases a
    · exfalso
      fin_cases b <;> revert hc <;> decide +kernel
    · fin_cases b
      · exact four DD10.gate_false_false DD10.gate_false_true
          DD10.gate_true_false DD10.gate_true_true
      · exact four DD11.gate_false_false DD11.gate_false_true
          DD11.gate_true_false DD11.gate_true_true
      · exact four DD12.gate_false_false DD12.gate_false_true
          DD12.gate_true_false DD12.gate_true_true
    · fin_cases b
      · exact four DD20.gate_false_false DD20.gate_false_true
          DD20.gate_true_false DD20.gate_true_true
      · exact four DD21.gate_false_false DD21.gate_false_true
          DD21.gate_true_false DD21.gate_true_true
      · exact four DD22.gate_false_false DD22.gate_false_true
          DD22.gate_true_false DD22.gate_true_true
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 2 at b
    fin_cases a
    · exfalso
      fin_cases b <;> revert hc <;> decide +kernel
    · fin_cases b
      · exact four DS10.gate_false_false DS10.gate_false_true
          DS10.gate_true_false DS10.gate_true_true
      · exact four DS11.gate_false_false DS11.gate_false_true
          DS11.gate_true_false DS11.gate_true_true
    · fin_cases b
      · exact four DS20.gate_false_false DS20.gate_false_true
          DS20.gate_true_false DS20.gate_true_true
      · exact four DS21.gate_false_false DS21.gate_false_true
          DS21.gate_true_false DS21.gate_true_true
  · rcases φ with ⟨a,b⟩
    change Fin 2 at a
    change Fin 3 at b
    fin_cases a
    · fin_cases b
      · exact four SD00.gate_false_false SD00.gate_false_true
          SD00.gate_true_false SD00.gate_true_true
      · exact four SD01.gate_false_false SD01.gate_false_true
          SD01.gate_true_false SD01.gate_true_true
      · exact four SD02.gate_false_false SD02.gate_false_true
          SD02.gate_true_false SD02.gate_true_true
    · fin_cases b
      · exact four SD10.gate_false_false SD10.gate_false_true
          SD10.gate_true_false SD10.gate_true_true
      · exact four SD11.gate_false_false SD11.gate_false_true
          SD11.gate_true_false SD11.gate_true_true
      · exact four SD12.gate_false_false SD12.gate_false_true
          SD12.gate_true_false SD12.gate_true_true

theorem cap_pos : ∀ (k : Fin 3) (s : Bool), 0 < cap k s := by decide +kernel

/-- Both block norms prior to multiplication by the half-law synthesis bound. -/
theorem signed_norms (k : Fin 3) (φ : Pat (st k)) (hc : upperFate (true,⟨st k,φ⟩)=.changed) :
    NormLe (matI (symM (m0 (old k) (new φ))) (skewM (m1 (old k) (new φ)))) (cap k false : ℝ) ∧
    NormLe (matI (skewM (m0 (old k) (new φ))) (symM (m1 (old k) (new φ)))) (cap k true : ℝ) :=
  ⟨symmetric_of_checks _ _ _ (cap_pos k false) (changed_checks k φ hc false),
   skew_of_checks _ _ _ (cap_pos k true) (changed_checks k φ hc true)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
