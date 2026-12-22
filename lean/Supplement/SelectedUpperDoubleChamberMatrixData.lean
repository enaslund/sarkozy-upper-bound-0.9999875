module

public import Supplement.SelectedUpperEL21Signed
public import Supplement.SelectedUpperFL21Signed
public import Supplement.SelectedUpperDoubleChamberFrame
public import Supplement.SelectedUpperDoubleChamberChart
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.OverlapPair
public import Sarkozy.SecondOrder.StarBudgets

/-! Integer entries of the physical EL21 and FL21 star frame and its eighteen-site Gram matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

set_option synthInstance.maxSize 8192

variable (c : Kind)

noncomputable instance subsetNb (S : Finset Site) (i : Site) : Decidable (S ⊆ (nb c) i) :=
  @Finset.instDecidableRelSubset Site inferInstance S ((nb c) i)

abbrev dec := Chart.dec
abbrev enc := Chart.enc
abbrev siteEquiv := Chart.siteEquiv

def d₀ : Kind → Fin 18 → Fin 18 → ℤ | .el => EL21Signed.d | .fl => FL21Signed.d
def g₀ : Kind → Fin 18 → Fin 18 → ℤ | .el => EL21Signed.g | .fl => FL21Signed.g

noncomputable def chart := siteEquiv.sumCongr (Equiv.refl (pairs c))
noncomputable abbrev intSign (i j : Site) : ℤ := edgeSign (edge c) (data c).cut.flip i.val j.val

variable (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site) : ℝ := chiRe (Spectral.sgnF (p:=p) (data c) i j)

noncomputable def left (i : Site) (S : Finset Site) : ℝ :=
  if S ⊆ (nb c) i then ∏ j ∈ S, sign c p i j else 0

noncomputable def right (S : Finset Site) (j : Site) : ℝ :=
  if S ⊆ (nb c) j then ∏ i ∈ S, sign c p i j else 0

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

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem site_sign : ∀ i j : Site, intSign c i j = d₀ c (enc i) (enc j) := by cases c <;> decide +kernel

noncomputable def coef (i : Site) (S : Finset Site) : ℤ :=
  if S ⊆ (nb c) i then ∏ j ∈ S, intSign c j i else 0

noncomputable def B : Matrix (Fin 18) (pairs c) ℂ := fun i S => ((coef c) (dec i) S:ℂ)

theorem left_int (i : Site) (S : (pairs c)) :
    (-1:ℤ)^S.val.card*(if S.val ⊆ (nb c) i then ∏ j ∈ S.val, intSign c i j else 0) = (coef c) i S := by
  have ha : ∀ i j : Site,intSign c i j = -(intSign c) j i := by cases c <;> decide +kernel
  dsimp only [coef]
  split_ifs
  · rw [←Finset.prod_const (s:=S.val) (-1:ℤ),←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [neg_one_mul,ha j i]
  · exact mul_zero _

noncomputable def inside (i j : (Fin 18)) := (((nb c) (dec i) ∩ (nb c) (dec j)).powerset).filter (fun S => 2 ≤ S.card)

theorem gram_value : ∀ i j : (Fin 18),
    ∑ S ∈ (inside c) i j, coef c (dec i) S * (coef c) (dec j) S = g₀ c i j := by cases c <;> decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Frame
