module

public import Supplement.SelectedUpperFFFrame
public import Supplement.SelectedUpperFFSignedMatrix
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.OverlapPair
public import Sarkozy.SecondOrder.StarBudgets

/-! Identification of the signed FF22 matrix certificate with the actual
quadratic characters on the nine sites and fourteen higher stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FF.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open scoped BigOperators ComplexConjugate

private def siteCode (i : Site) : ℕ := i.val.1.val*3 + i.val.2.1.val

private def masks : List ℕ := [3,11,5,9,65,10,34,260,136,160,416,288,320,384]

private def serial : Index → ℕ
  | .inl i => siteCode i
  | .inr S => 9+masks.idxOf (∑ i ∈ S.val, 2^(siteCode i))

private theorem serial_small : ∀ a : Index, serial a < 23 := by decide +kernel

private def code (a : Index) : Fin 23 := ⟨serial a,serial_small a⟩

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem code_bijective : Function.Bijective code := by
  constructor
  · change ∀ a b, code a = code b → a=b
    decide +kernel
  · change ∀ b, ∃ a, code a = b
    decide +kernel

noncomputable abbrev intSign (i j : Site) : ℤ := edgeSign (twoLayerEdge typeF typeF) D.cut.flip i.val j.val

variable (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site) : ℝ := chiRe (Spectral.sgnF (p:=p) D i j)

noncomputable def left (i : Site) (S : Finset Site) : ℝ :=
  if S ⊆ nb i then ∏ j ∈ S, sign p i j else 0

noncomputable def right (S : Finset Site) (j : Site) : ℝ :=
  if S ⊆ nb j then ∏ i ∈ S, sign p i j else 0

private theorem sgn_eq (i j : Site) : D.sgn i j = intSign i j :=
  sgn_eq_edgeSign D _ (fun u v => mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.F.rel_proper (u,v)) i j

theorem sign_int (hp3 : p%4=3) (i j : Site) : sign p i j = (intSign i j:ℝ) := by
  unfold sign Spectral.sgnF
  rw [sgn_eq]
  unfold intSign edgeSign
  split_ifs
  · norm_num [chiRe]
  · simpa only [Int.cast_neg,Int.cast_one] using Overlap.chiRe_neg_one (by omega : p ≠ 2) hp3
  · norm_num [chiRe]

theorem sign_zero {i j : Site} (h : i ∉ nb j) : sign p i j = 0 := by
  have hn : i ∉ D.Nset j := (neighbors ▸ h)
  have hz : D.sgn i j = 0 := by
    simpa only [Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,not_not] using hn
  simp [sign,chiRe,Spectral.sgnF,hz]

private noncomputable def modelRe : Index → Index → ℤ
  | .inl _, .inl _ => 0
  | .inl i, .inr S => (-1)^S.val.card * (if S.val ⊆ nb i then ∏ j ∈ S.val, intSign i j else 0)
  | .inr S, .inl j => if S.val ⊆ nb j then ∏ i ∈ S.val, intSign i j else 0
  | .inr _, .inr _ => 0

private noncomputable def modelIm : Index → Index → ℤ
  | .inl i, .inl j => intSign i j
  | _, _ => 0

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem chart : ∀ a b, MatrixCertificate.R (code a) (code b) = modelRe a b ∧
    MatrixCertificate.I (code a) (code b) = modelIm a b := by decide +kernel

private theorem entries (hp3 : p%4=3) (a b : Index) :
    matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs) a b =
      gaussian (MatrixCertificate.R (code a) (code b)) (MatrixCertificate.I (code a) (code b)) := by
  rw [(chart a b).1,(chart a b).2]
  cases a <;> cases b <;> apply Complex.ext <;>
    simp [matI,starM0,starM1,left,right,sign_int p hp3,modelRe,modelIm,gaussian]

/-- The norm bound for the signed matrix of the actual physical quadratic characters. -/
theorem matrix_norm (hp3 : p%4=3) :
    NormLe (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) (312335/100000) := by
  let e := Equiv.ofBijective code code_bijective
  let M := fun a b => gaussian (MatrixCertificate.R a b) (MatrixCertificate.I a b)
  intro y x
  have h := MatrixCertificate.norm (y ∘ e.symm) (x ∘ e.symm)
  have hf : bform M (y ∘ e.symm) (x ∘ e.symm) =
      bform (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) y x := by
    unfold bform
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro a _
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro b _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,entries p hp3]
    rfl
  have hn (z : Index → ℂ) : vnorm (z ∘ e.symm) = vnorm z := by
    unfold vnorm
    congr 1
    rw [←e.sum_comp]
    simp
  rw [←hf,←hn y,←hn x]
  exact h

end Sarkozy.RecordInduction.UpperPrime.FF.Frame
