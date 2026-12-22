module

public import Supplement.PhysicalSelectedMiddleMatchingArmBrackets

/-! Product diagonals and physical bracket costs on the marked matching pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.EnvelopeSteps Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper MatchingPair

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

noncomputable def pairDiagonal (w : Target.Weil) (b c : Blk) (s t : Bool) :=
  reservedCut.diagonalLaw (jointHalfWeight w b c s t)

theorem binary_diagonal (w : Target.Weil) (b c : Blk) (s t : Bool) :
    binary (diagonal w b s) (diagonal w c t)=pairDiagonal w b c s t := by
  apply LinearMap.ext
  intro F
  have h (x : Half b) (y : Half c) :
      (fun v=>(reservedCut.join x x v,reservedCut.join y y v))=reservedCut.join (combine x y) (combine x y) := by
    funext v
    unfold ReflectionCut.join
    split <;> rfl
  rw [binary_apply]
  simp only [diagonal,pairDiagonal,ReflectionCut.diagonalLaw,sampleIntegral,LinearMap.coe_mk,AddHom.coe_mk,h]
  exact (joint_expectation w (b:=b) (c:=c) s t (fun z=>F (reservedCut.join z z))).symm

theorem binary_native (w : Target.Weil) (b c : Blk) (s t : Bool) :
    binary (oneLaw w b s) (oneLaw w c t)=wordLaw w b c s t 0 := by
  apply LinearMap.ext
  intro F
  rw [binary_apply,native_tensor]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem bracket_exterior {M K : SlotMeasure A} {ON O : SlotMeasure B}
    (hK : reservedCut.Bracket M K M) (hO : reservedCut.Bracket ON O ON) (G : (∀j,pairFam A B j)→ℝ) :
    |jointEnergy K O G|≤jointEnergy M ON G := by
  have h j : reservedCut.Bracket (pairLaws M ON j) (pairLaws K O j) (pairLaws M ON j) := by
    cases j
    · exact hO
    · exact hK
  have ht:=ReflectionCut.Bracket.tensor h
  have hf:=ht.folding (fun _=>G)
  have h0 : 0≤jointEnergy M ON G := ht.left_positive.diagonal_nonneg G
  change |jointEnergy K O G|^2≤jointEnergy M ON G*jointEnergy M ON G at hf
  nlinarith only [hf,h0,abs_nonneg (jointEnergy K O G)]

theorem energy_smul (a : ℝ) (K : SlotMeasure A) (O : SlotMeasure B) (G : (∀j,pairFam A B j)→ℝ) :
    jointEnergy (a • K) O G=a*jointEnergy K O G :=
  (jointEnergyL O G).map_smul a K

theorem energy_add (K T : SlotMeasure A) (O : SlotMeasure B) (G : (∀j,pairFam A B j)→ℝ) :
    jointEnergy (K+T) O G=jointEnergy K O G+jointEnergy T O G :=
  (jointEnergyL O G).map_add K T

theorem binary_cost (w : Target.Weil) (b c : Blk) (s t : Bool) {a d : ℝ} (K : SlotMeasure (Label b)) (T : SlotMeasure (Label c))
    (hk : reservedCut.Bracket (a • diagonal w b s) K (a • diagonal w b s))
    (ht : reservedCut.Bracket (d • diagonal w c t) T (d • diagonal w c t))
    (ON O : SlotMeasure B) (hO : reservedCut.Bracket ON O ON) (G : (∀j,pairFam (Label b×Label c) B j)→ℝ) :
    |jointEnergy (binary K T) O G|≤(a*d)*jointEnergy (pairDiagonal w b c s t) ON G := by
  have h:=bracket_exterior (binary_bracket hk ht) hO G
  rw [binary_smul_left,binary_smul_right,smul_smul,binary_diagonal,energy_smul] at h
  exact h

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
