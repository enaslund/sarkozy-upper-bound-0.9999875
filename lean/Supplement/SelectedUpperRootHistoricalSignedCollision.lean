module

public import Supplement.SelectedUpperRootCoincidenceWeight
public import Sarkozy.Extraction.CollisionCorollaries

/-! The compatibility test for a signed collision in the two physical root
graphs. A surviving pin must agree with every incident oriented edge. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Signed

open Finset Sarkozy.Extraction Sarkozy.SpectralD Sarkozy.Labellings
open Sarkozy.SpectralD.Root

private def innerSign (x y : Slot) : ℤ :=
  (if edgeB x y then 1 else 0)-(if edgeB y x then 1 else 0)

private def gamma (D : Cuts.SpecData Slot) (i j : D.cut.Half) : Prop :=
  (∀ k : D.cut.Half,innerSign k.1 j.1 * sgnB D.cut.flip k.1 i.1 ≠ -1) ∧
    (∀ k : D.cut.Half,innerSign i.1 k.1 * sgnB D.cut.flip j.1 k.1 ≠ -1)

private instance (D : Cuts.SpecData Slot) (i j : D.cut.Half) : Decidable (gamma D i j) := by
  unfold gamma
  infer_instance

private def weight (D : Cuts.SpecData Slot) (i j : D.cut.Half) : ℕ :=
  if gamma D i j then
    2^(#(univ.filter (fun v : D.cut.Half => sgnB D.cut.flip v.1 i.1 ≠ 0)) -
      (if sgnB D.cut.flip j.1 i.1 ≠ 0 then 1 else 0) +
      #(univ.filter (fun v : D.cut.Half =>
        (edgeB v.1 i.1 = true ∨ edgeB i.1 v.1 = true) ∧ sgnB D.cut.flip j.1 v.1 ≠ 0)))
  else 0

private theorem signed_eq (D : Cuts.SpecData Slot) (hG : D.G=rootGraph) (i j : D.cut.Half) :
    collisionSignedAdj D.halfGraph i j=innerSign i.1 j.1 := by
  unfold collisionSignedAdj innerSign
  simp only [Cuts.SpecData.mem_halfGraph,mem_E D hG]

private theorem compatible (D : Cuts.SpecData Slot) (hG : D.G=rootGraph) (i j : D.cut.Half) :
    collisionGamma D.halfGraph D.sgn i j ↔ gamma D i j := by
  simp only [collisionGamma,gamma,signed_eq D hG,sgn_eq D hG]

private theorem weight_eq (D : Cuts.SpecData Slot) (hG : D.G=rootGraph) (i j : D.cut.Half) :
    collisionAtilde D.halfGraph D.sgn i j=(weight D i j:ℝ) := by
  by_cases hg : gamma D i j
  · simp only [collisionAtilde,weight,compatible D hG,hg,↓reduceIte,Nat.cast_pow,Nat.cast_ofNat]
    unfold collisionA collisionR rowsMg rowsAdj rowsN
    congr 1
    simp only [Cuts.SpecData.mem_halfGraph,mem_E D hG,sgn_eq D hG,filter_filter,mem_filter,mem_univ,true_and]
  · simp only [collisionAtilde,weight,compatible D hG,hg,↓reduceIte,Nat.cast_zero]

def signedMass : Cut → ℕ | .chamber => 2752512 | .layer => 39813120

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem signed_total (c : Cut) :
    ∑ i : Site c,∑ j,weight (physical c) i j = signedMass c := by cases c <;> decide +kernel

theorem weight_sum (c : Cut) :
    ∑ i, ∑ j,collisionAtilde (physical c).halfGraph (physical c).sgn i j = (signedMass c:ℝ) := by
  have hG : (physical c).G=rootGraph := by cases c <;> rfl
  simp_rw [weight_eq (physical c) hG]
  exact_mod_cast signed_total c

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Signed
