module

public import Supplement.SelectedMiddleCoherentLayerMatchCoordinates
public import Sarkozy.PositiveRoots.CoherentLeadingIdentity

/-! The physical layer supports index the original 27 active complex arms.
The signed old entries and the 39 dictionary coefficients agree with the
existing, kernel-verified layer coefficient matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.PositiveRoots.CoherentOldChamber (index support_index idxSupport)
open scoped BigOperators ComplexConjugate
local notation "𝒮₆" => StarMatrix.supports (Fin 6)

def halfSupport (b : Bool) (S : Support) := univ.filter fun i=>Matching.halfFeature b S i=true
def auxFeature (b : Bool) (S : Support) : Feature := supportFeature (halfSupport b S)

def sign21 (i j : Fin 6) : ℝ := CoherentEndpoint.layerSign i j
theorem sgn_antisymm : ∀ i j, CoherentEndpoint.layerSign j i= -(CoherentEndpoint.layerSign i j) := by decide +kernel
theorem physical_signs : ∀ i j,L21.cut.sgn (L21.v i) (L21.v j)=CoherentEndpoint.layerSign i j := by decide +kernel

theorem layer_feature_indices : ∀ sc ∈ dictionary39,
    (CoherentOldChamber.index (auxFeature false sc.1)).val = CoherentMean.layerCode sc.1 0 ∧
      (CoherentOldChamber.index (auxFeature true sc.1)).val =
        CoherentMean.layerCode sc.1 1 := by
  decide +kernel

theorem layer_feature_iff (sc : Support × ℚ) (hsc : sc ∈ dictionary39) (a b : Feature) :
    (auxFeature false sc.1 = a ∧ auxFeature true sc.1 = b) ↔
      (CoherentMean.layerCode sc.1 0 = (CoherentOldChamber.index a).val ∧
        CoherentMean.layerCode sc.1 1 = (CoherentOldChamber.index b).val) := by
  rw [← (layer_feature_indices sc hsc).1, ← (layer_feature_indices sc hsc).2]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    exact ⟨CoherentOldChamber.index_injective (Fin.ext ha),
      CoherentOldChamber.index_injective (Fin.ext hb)⟩

def layerCoeff (a b : Feature) : ℚ :=
  (dictionary39.map fun sc =>
    if auxFeature false sc.1 = a ∧ auxFeature true sc.1 = b then sc.2 else 0).sum

theorem layerCoeff_eq (a b : Feature) :
    layerCoeff a b = CoherentMean.layerCoefficient
      (CoherentOldChamber.index a) (CoherentOldChamber.index b) := by
  unfold layerCoeff CoherentMean.layerCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro sc hsc
  simp only [layer_feature_iff sc hsc]

theorem layerCoeff_eval (F : Feature → Feature → ℂ) :
    (∑ a, ∑ b, (layerCoeff a b : ℂ) * F a b) =
      (dictionary39.map fun sc => (sc.2 : ℂ) *
        F (auxFeature false sc.1) (auxFeature true sc.1)).sum := by
  have he (a b : Feature) : (layerCoeff a b : ℂ) * F a b =
      (dictionary39.map fun sc =>
        if auxFeature false sc.1 = a ∧ auxFeature true sc.1 = b
        then (sc.2 : ℂ) * F a b else 0).sum := by
    unfold layerCoeff
    rw [Rat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sc _
    dsimp only [Function.comp_def]
    split_ifs <;> simp
  simp_rw [he, sum_list_map_complex]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sc _
  have inner (a : Feature) :
      (∑ b : Feature, if auxFeature false sc.1 = a ∧ auxFeature true sc.1 = b
        then (sc.2 : ℂ) * F a b else 0) =
      if auxFeature false sc.1 = a then (sc.2 : ℂ) * F a (auxFeature true sc.1)
        else 0 := by
    by_cases ha : auxFeature false sc.1 = a
    · simp only [ha, true_and, sum_ite_eq, mem_univ, ite_true]
    · simp only [ha, false_and, ite_false, sum_const_zero]
  simp_rw [inner]
  simp only [sum_ite_eq, mem_univ, ite_true]

theorem old_restricted (a b : Feature) :
    CoherentParameters.old .layer (index a) (index b) = softM sign21 a b := by
  have hr (S : {S // S ∈ supports (Fin 6)}) : 2 ≤ S.val.card :=
    (mem_filter.mp S.property).2
  have hg (z : ℤ) : gaussian z 0 = (z : ℂ) := by
    apply Complex.ext <;> simp [gaussian]
  rcases a with i | S <;> rcases b with j | T
  all_goals
    simp only [CoherentParameters.old, CoherentEndpoint.starReal,
      CoherentEndpoint.starImag, CoherentEndpoint.sign, support_index,
      idxSupport, Sum.elim_inl, Sum.elim_inr, card_singleton, 
      show ¬ (2 : ℕ) ≤ 1 by decide, false_and, and_false, ite_false,
      and_self, ite_true, sum_singleton, add_zero, zero_add]
  · apply Complex.ext <;> simp [gaussian, softM, matI, starM0, starM1, sign21]
  · have hT := hr T
    have hprod : (∏ b ∈ T.val, CoherentEndpoint.layerSign b i) = (-1) ^ T.val.card * ∏ b ∈ T.val, CoherentEndpoint.layerSign i b := by
      calc
        _ = ∏ b ∈ T.val, -CoherentEndpoint.layerSign i b := prod_congr rfl (fun b _ => sgn_antisymm i b)
        _ = _ := prod_neg _
    simp only [show T.val.card ≠ 1 by omega, hT, true_and, and_true, ite_true, ite_false]
    rw [hprod]
    simp only [softM, matI, starM0, starM1, softL,sign21, Complex.ofReal_zero,
      mul_zero, add_zero]
    rw [hg]
    push_cast
    rfl
  · have hS := hr S
    simp only [show S.val.card ≠ 1 by omega, hS, and_true, ite_true, ite_false]
    simp only [softM, matI, starM0, starM1, softR,sign21, Complex.ofReal_zero,
      mul_zero, add_zero]
    rw [hg]
    push_cast
    rfl
  · have hS := hr S
    have hT := hr T
    simp only [show S.val.card ≠ 1 by omega, show T.val.card ≠ 1 by omega,
      and_false, false_and, ite_false, add_zero]
    apply Complex.ext <;> simp [gaussian, softM, matI, starM0, starM1]

theorem old_real (a b : Feature) :
    (CoherentEndpoint.starReal .layer (CoherentOldChamber.index a)
      (CoherentOldChamber.index b) : ℝ) = starM0 (softL sign21) (softR sign21) 𝒮₆ a b := by
  have h := congrArg Complex.re (old_restricted a b)
  simpa [CoherentParameters.old, gaussian, softM, matI] using h

theorem old_imag (a b : Feature) :
    leading1 .layer a b = starM1 sign21 𝒮₆ a b := by
  have h := congrArg Complex.im (old_restricted a b)
  simpa [leading1, CoherentParameters.old, gaussian, softM, matI] using h

theorem leading_real (t : ℝ) (a b : Feature) :
    leading0 .layer t a b = starM0 (softL sign21) (softR sign21) 𝒮₆ a b +
      CoherentParameters.strength t * (layerCoeff a b : ℝ) := by
  have hc : (layerCoeff a b : ℝ) =
      (CoherentEndpoint.numerator .layer (CoherentOldChamber.index a)
        (CoherentOldChamber.index b) : ℝ) / 15 := by
    rw [layerCoeff_eq, CoherentMean.layerCoefficient_eq]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, CoherentEndpoint.numerator]
  unfold leading0
  rw [old_real, hc]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem leading_block (t : ℝ) (u v : Feature → ZMod p → ℂ) :
    blockForm (leading0 .layer t) (leading1 .layer) u v =
      blockForm (starM0 (softL sign21) (softR sign21) 𝒮₆) (starM1 sign21 𝒮₆) u v +
        (CoherentParameters.strength t : ℂ) *
          ∑ a, ∑ b, (layerCoeff a b : ℂ) * ip (u a) (v b) := by
  rw [blockForm_expand, blockForm_expand, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [leading_real, old_imag]
  push_cast
  ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
