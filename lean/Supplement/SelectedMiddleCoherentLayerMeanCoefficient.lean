module

public import Supplement.SelectedMiddleCoherentLayerRawFactor
public import Supplement.SelectedMiddleCoherentLayerFrameUpperData
public import Sarkozy.PositiveRoots.CoherentMeanOrder

/-! Collect the invariant trace contribution into the physical 15 by 15
matrix. Each signed row has absolute mass at most one third. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open scoped ComplexConjugate

def layerSupport (i : Fin 15) := meanSupport .layer i

def pairCoeff (ij : Fin 15 × Fin 15) := CoherentMean.layerCoefficient (CoherentMean.index .layer ij.1) (CoherentMean.index .layer ij.2)
def pairs15 := (List.finRange 15).flatMap fun i=>(List.finRange 15).map fun j=>(i,j)
def terms := (pairs15.filter fun ij=>pairCoeff ij≠0).map fun ij=>
  (layerSupport ij.1,layerSupport ij.2,pairCoeff ij)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem terms_check : (dictionary39.map fun sc=>(halfSupport false sc.1,halfSupport true sc.1,sc.2)).Perm terms := by decide +kernel

theorem sum_mean_terms (F : Finset (Fin 6)→Finset (Fin 6)→ℂ) :
    (terms.map fun t=>(t.2.2:ℂ)*F t.1 t.2.1).sum=
      ∑ i,∑ j,(pairCoeff (i,j):ℂ)*F (layerSupport i) (layerSupport j) := by
  unfold terms
  simp only [List.map_map,Function.comp_def]
  trans (pairs15.map fun ij=>(pairCoeff ij:ℂ)*F (layerSupport ij.1) (layerSupport ij.2)).sum
  · exact sum_filter_coeff pairs15 pairCoeff (fun ij=>F (layerSupport ij.1) (layerSupport ij.2))
  unfold pairs15
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  rw [sum_flatMap_complex]
  simp only [←Fin.sum_univ_def]

def meanAbs (i j : Fin 15) : ℕ :=
  let a := (CoherentMean.index .layer i).val
  let b := (CoherentMean.index .layer j).val
  (keyCell (keyRow layerKeys a) a b).natAbs

theorem mean_prices : (∀ i j,meanAbs i j=meanAbs j i) ∧ (∀ i, (∑ j,meanAbs i j)≤5) := by decide +kernel

theorem mean_norm : NormLe (CoherentMean.leading .layer) (1/3) := by
  let B := fun i j=>(meanAbs i j:ℝ)/15
  apply normLe_schur _ B (fun _ _=>by unfold B;positivity)
    (fun i j=>by unfold B;rw [mean_prices.1 i j])
  · intro i j
    apply le_of_eq
    rw [CoherentMean.layer_leading,CoherentMean.layerCoefficient_eq]
    simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,norm_div,Complex.norm_ofNat,
      B,meanAbs,←numerator_keys,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  · intro i
    dsimp only [B]
    rw [←sum_div]
    have h : (∑ j,(meanAbs i j:ℝ))≤5 := by exact_mod_cast (mean_prices.2 i)
    exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤15)).trans_eq (by norm_num)

variable {p : ℕ} [Fact p.Prime]

theorem invariant_matrix (μ : (Fin 6→ZMod p)→ℝ) (g f : (Fin 6→ZMod p)→ℂ) :
    meanForm μ g f=(rp p:ℂ)⁻¹*bform (CoherentMean.leading .layer)
      (fun i=>meanStarAdj μ (layerSupport i) g) (fun i=>meanStarAdj μ (layerSupport i) f) := by
  have h := (terms_check.map fun t=>(t.2.2:ℂ)*(conj (meanStarAdj μ t.1 g)*meanStarAdj μ t.2.1 f)).sum_eq
  simp only [List.map_map,Function.comp_def] at h
  rw [sum_mean_terms (fun A B=>conj (meanStarAdj μ A g)*meanStarAdj μ B f)] at h
  unfold meanForm
  simp only [mul_assoc]
  rw [h]
  congr 1
  unfold bform pairCoeff
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [CoherentMean.layer_leading]
  ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
