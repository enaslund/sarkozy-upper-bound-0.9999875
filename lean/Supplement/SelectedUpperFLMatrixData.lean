module

public import Supplement.SelectedUpperFLSigned
public import Supplement.SelectedUpperFLFrame
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.OverlapPair
public import Sarkozy.SecondOrder.StarBudgets

/-! Integer entries of the physical FL22 star frame and its eighteen-site Gram matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

def dec (i : Signed.V) : Site :=
  ⟨(⟨i.val/6,by omega⟩,((i.val%6:ℕ):ZMod 6),0), (BlockAdapter.mem_upHalf _ _ _).mpr rfl⟩

def enc (i : Site) : Signed.V :=
  ⟨i.val.1.val*6+i.val.2.1.val,by have h := i.val.2.1.val_lt; have := i.val.1.isLt; omega⟩

def siteEquiv : Site ≃ Signed.V where
  toFun := enc
  invFun := dec
  left_inv := by change ∀ i,dec (enc i)=i; decide +kernel
  right_inv := by change ∀ i,enc (dec i)=i; decide +kernel

noncomputable def chart := siteEquiv.sumCongr (Equiv.refl pairs)
noncomputable abbrev intSign (i j : Site) : ℤ := edgeSign (twoLayerEdge typeF typeL) D.cut.flip i.val j.val

variable (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site) : ℝ := chiRe (Spectral.sgnF (p:=p) D i j)

noncomputable def left (i : Site) (S : Finset Site) : ℝ :=
  if S ⊆ nb i then ∏ j ∈ S, sign p i j else 0

noncomputable def right (S : Finset Site) (j : Site) : ℝ :=
  if S ⊆ nb j then ∏ i ∈ S, sign p i j else 0

private theorem sgn_eq (i j : Site) : D.sgn i j = intSign i j :=
  sgn_eq_edgeSign D _ mem_edge i j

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

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem site_sign : ∀ i j : Site, intSign i j = Signed.d (enc i) (enc j) := by decide +kernel

noncomputable def coef (i : Site) (S : Finset Site) : ℤ :=
  if S ⊆ nb i then ∏ j ∈ S, intSign j i else 0

noncomputable def B : Matrix Signed.V pairs ℂ := fun i S => (coef (dec i) S:ℂ)

theorem left_int (i : Site) (S : pairs) :
    (-1:ℤ)^S.val.card*(if S.val ⊆ nb i then ∏ j ∈ S.val, intSign i j else 0) = coef i S := by
  have ha : ∀ i j : Site,intSign i j = -intSign j i := by decide +kernel
  dsimp only [coef]
  split_ifs
  · rw [←Finset.prod_const (s:=S.val) (-1:ℤ),←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [neg_one_mul,ha j i]
  · exact mul_zero _

noncomputable def inside (i j : Signed.V) := ((nb (dec i) ∩ nb (dec j)).powerset).filter (fun S => 2 ≤ S.card)

theorem gram_value : ∀ i j : Signed.V,
    ∑ S ∈ inside i j, coef (dec i) S * coef (dec j) S = Signed.g i j := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.FL.Frame
