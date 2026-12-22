module

public import Supplement.SelectedUpperChamberFrame
public import Supplement.SelectedUpperChamberELMatrix
public import Supplement.SelectedUpperChamberFLMatrix
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.OverlapPair
public import Sarkozy.SecondOrder.StarBudgets

/-! Identification of both signed matrix certificates with the quadratic
characters on the nine sites and all higher stars of each chamber cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open scoped BigOperators ComplexConjugate

private def siteCode (i : Site) : ℕ := i.val.2.1.val*3 + i.val.1.val

private def masks : Kind → List ℕ
  | .el => [5,13,45,37,69,325,261,9,41,33,65,321,257,18,130,12,44,36,68,324,260,40,104,360,296,72,328,264,144,96,352,288,320]
  | .fl => [3,19,5,69,325,261,17,65,321,257,18,130,12,44,20,36,68,324,260,40,104,72,80,144,400,272,96,320,384]

private def coeffR : (c : Kind) → Fin (dimension c) → Fin (dimension c) → ℤ
  | .el => ELMatrix.R | .fl => FLMatrix.R
private def coeffI : (c : Kind) → Fin (dimension c) → Fin (dimension c) → ℤ
  | .el => ELMatrix.I | .fl => FLMatrix.I

variable (c : Kind)
private theorem table_norm : NormLe (fun i j => gaussian (coeffR c i j) (coeffI c i j)) (rawPrice c:ℝ) := by
  cases c
  · rw [show (rawPrice .el:ℝ)=458258/100000 by norm_num [rawPrice]]
    exact ELMatrix.norm
  · rw [show (rawPrice .fl:ℝ)=410348/100000 by norm_num [rawPrice]]
    exact FLMatrix.norm

private def serial : (Index c) → ℕ
  | .inl i => siteCode i
  | .inr S => 9+(masks c).idxOf (∑ i ∈ S.val, 2^(siteCode i))

private theorem serial_small : ∀ a : (Index c), (serial c) a < dimension c := by cases c <;> decide +kernel

private def code (a : (Index c)) : Fin (dimension c) := ⟨(serial c) a,(serial_small c) a⟩

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem code_bijective : Function.Bijective (code c) := by
  constructor
  · change ∀ a b, (code c) a = (code c) b → a=b
    cases c <;> decide +kernel
  · change ∀ b, ∃ a, (code c) a = b
    cases c <;> decide +kernel

noncomputable abbrev intSign (i j : Site) : ℤ := edgeSign (edge c) baseCut.flip i.val j.val

variable (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site) : ℝ := chiRe (Spectral.sgnF (p:=p) (data c) i j)

noncomputable def left (i : Site) (S : Finset Site) : ℝ :=
  if S ⊆ (nb c) i then ∏ j ∈ S, (sign c) p i j else 0

noncomputable def right (S : Finset Site) (j : Site) : ℝ :=
  if S ⊆ (nb c) j then ∏ i ∈ S, (sign c) p i j else 0

private theorem sgn_eq (i j : Site) : (data c).sgn i j = (intSign c) i j :=
  sgn_eq_edgeSign (data c) _ (mem_edge c) i j

theorem sign_int (hp3 : p%4=3) (i j : Site) : (sign c) p i j = ((intSign c) i j:ℝ) := by
  unfold sign Spectral.sgnF
  rw [(sgn_eq c)]
  unfold intSign edgeSign
  split_ifs
  · norm_num [chiRe]
  · simpa only [Int.cast_neg,Int.cast_one] using Overlap.chiRe_neg_one (by omega : p ≠ 2) hp3
  · norm_num [chiRe]

theorem sign_zero {i j : Site} (h : i ∉ (nb c) j) : (sign c) p i j = 0 := by
  have hn : i ∉ (data c).Nset j := ((neighbors c) ▸ h)
  have hz : (data c).sgn i j = 0 := by
    simpa only [Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,not_not] using hn
  simp [sign,chiRe,Spectral.sgnF,hz]

private noncomputable def modelRe : (Index c) → (Index c) → ℤ
  | .inl _, .inl _ => 0
  | .inl i, .inr S => (-1)^S.val.card * (if S.val ⊆ (nb c) i then ∏ j ∈ S.val, (intSign c) i j else 0)
  | .inr S, .inl j => if S.val ⊆ (nb c) j then ∏ i ∈ S.val, (intSign c) i j else 0
  | .inr _, .inr _ => 0

private noncomputable def modelIm : (Index c) → (Index c) → ℤ
  | .inl i, .inl j => (intSign c) i j
  | _, _ => 0

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem chart : ∀ a b, (coeffR c) ((code c) a) ((code c) b) = (modelRe c) a b ∧
    (coeffI c) ((code c) a) ((code c) b) = (modelIm c) a b := by cases c <;> decide +kernel

private theorem entries (hp3 : p%4=3) (a b : (Index c)) :
    matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c)) a b =
      gaussian ((coeffR c) ((code c) a) ((code c) b)) ((coeffI c) ((code c) a) ((code c) b)) := by
  rw [((chart c) a b).1,((chart c) a b).2]
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [matI,starM0,starM1,left,right,(sign_int c) p hp3,modelRe,modelIm,gaussian]

/-- The norm bound for the signed matrix of the actual physical quadratic characters. -/
theorem matrix_norm (hp3 : p%4=3) :
    NormLe (matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c))) (rawPrice c:ℝ) := by
  let e := Equiv.ofBijective (code c) (code_bijective c)
  let M := fun a b => gaussian ((coeffR c) a b) ((coeffI c) a b)
  intro y x
  have h := (table_norm c) (y ∘ e.symm) (x ∘ e.symm)
  have hf : bform M (y ∘ e.symm) (x ∘ e.symm) =
      bform (matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c))) y x := by
    unfold bform
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro a _
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro b _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,(entries c) p hp3]
    rfl
  have hn (z : (Index c) → ℂ) : vnorm (z ∘ e.symm) = vnorm z := by
    unfold vnorm
    congr 1
    rw [←e.sum_comp]
    simp
  rw [←hf,←hn y,←hn x]
  exact h

end Sarkozy.RecordInduction.UpperPrime.Chamber.Frame
