module

public import Supplement.SelectedUpperELSignedMatrix
public import Supplement.SelectedUpperELFrame
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.OverlapPair
public import Sarkozy.SecondOrder.StarBudgets

/-! Identify the 180-feature coefficient matrix of the physical EL22 layer cut with
the integer matrix certified in the eighteen-site chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix

def siteCode (i : Site) : Half := (i.val.1, i.val.2.1)

theorem site_bijective : Function.Bijective siteCode := by
  constructor
  · change ∀ i j, siteCode i = siteCode j → i=j
    decide +kernel
  · change ∀ j, ∃ i, siteCode i = j
    decide +kernel

noncomputable def siteEquiv : Site ≃ Half := Equiv.ofBijective siteCode site_bijective

theorem pair_mem : ∀ S : pairs, S.val.image siteCode ∈ UpperReference.Observed.supports := by decide +kernel

noncomputable def pairCode (S : pairs) : UpperReference.Observed.supports := ⟨S.val.image siteCode,pair_mem S⟩

theorem pair_bijective : Function.Bijective pairCode := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    exact Subtype.ext (Finset.image_injective site_bijective.1 (congrArg Subtype.val h))
  · rw [Fintype.card_coe,Fintype.card_coe,pairs_card,supports_card]

noncomputable def chart := siteEquiv.sumCongr (Equiv.ofBijective pairCode pair_bijective)

noncomputable abbrev intSign (i j : Site) : ℤ := edgeSign (twoLayerEdge typeE typeL) D.cut.flip i.val j.val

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

private theorem site_sign : ∀ i j, intSign i j = crossD (siteCode i) (siteCode j) := by decide +kernel

private theorem left_code : ∀ (i : Site) (S : pairs),
    (-1:ℤ)^S.val.card*(if S.val ⊆ nb i then ∏ j ∈ S.val, intSign i j else 0) =
      starB (siteCode i) (pairCode S).val := by decide +kernel

private theorem right_code : ∀ (S : pairs) (j : Site),
    (if S.val ⊆ nb j then ∏ i ∈ S.val, intSign i j else 0) =
      starB (siteCode j) (pairCode S).val := by decide +kernel

theorem entries (hp3 : p%4=3) (i j : Index) :
    matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs) i j =
      Matrix.fromBlocks (Complex.I • toC Dfull) starBfull starBfullᴴ 0 (chart i) (chart j) := by
  rcases i with i|S <;> rcases j with j|T
  · change 0+Complex.I*(sign p i j:ℂ) = Complex.I*(crossD (siteCode i) (siteCode j):ℂ)
    rw [sign_int p hp3,site_sign]
    simp
  · change (((-1)^T.val.card*left p i T.val:ℝ):ℂ) + Complex.I*0 = (starB (siteCode i) (pairCode T).val:ℂ)
    simp only [mul_zero,add_zero]
    rw [←left_code,left]
    simp only [sign_int p hp3]
    push_cast
    split <;> simp [*]
  · change ((right p S.val j:ℝ):ℂ)+Complex.I*0 = conj ((starB (siteCode j) (pairCode S).val:ℤ):ℂ)
    simp only [mul_zero,add_zero,map_intCast]
    rw [←right_code,right]
    simp only [sign_int p hp3]
    push_cast
    split <;> simp [*]
  · change (0:ℂ)+Complex.I*0=0
    simp

theorem matrix_norm (hp3 : p%4=3) :
    NormLe (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) (rawPrice:ℝ) := by
  let e := chart
  let M := Matrix.fromBlocks (Complex.I • toC Dfull) starBfull starBfullᴴ 0
  intro y x
  have h := MatrixCertificate.norm Complex.I (Or.inl rfl) (y ∘ e.symm) (x ∘ e.symm)
  have hf : bform M (y ∘ e.symm) (x ∘ e.symm) =
      bform (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) y x := by
    unfold bform
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,entries p hp3]
    rfl
  have hn (z : Index → ℂ) : vnorm (z ∘ e.symm) = vnorm z := by
    unfold vnorm
    congr 1
    rw [←e.sum_comp]
    simp
  rw [←hf,←hn y,←hn x]
  simpa [rawPrice] using h

end Sarkozy.RecordInduction.UpperPrime.EL.Frame
