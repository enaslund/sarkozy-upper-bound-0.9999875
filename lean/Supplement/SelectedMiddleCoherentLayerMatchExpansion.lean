module

public import Supplement.SelectedMiddleCoherentLayerMatchCoordinates
public import Supplement.SelectedMiddleCoherentLayerMatchMasks

/-! Exact physical expansion into the 4095 nonempty masks with their original
signs. Each direction contributes only one fixed scalar character. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.L20Cap

variable {p : ℕ} [Fact p.Prime]

def nonemptyMasks : Finset (Finset (Fin 12)) := (univ : Finset (Fin 12)).powerset.erase ∅

theorem count_masks : nonemptyMasks.card=4095 := by
  rw [nonemptyMasks,card_erase_of_mem (empty_mem_powerset _),card_powerset,card_univ,Fintype.card_fin]
  decide

noncomputable def maskSign (p : ℕ) [Fact p.Prime] (M : Finset (Fin 12)) :=
  ∏ e∈M,chi (Spectral.sgnF (p:=p) L21.cut (edgePair e).1 (edgePair e).2)

theorem maskSign_abs (M : Finset (Fin 12)) : |maskSign p M|≤1 := by
  rw [maskSign,abs_prod]
  exact prod_le_one₀ (fun _ _=>abs_nonneg _) (fun _ _=>abs_chi_le_one _)

theorem mask_product (M : Finset (Fin 12)) (x y : Fin 6→ZMod p) :
    graph (mask M) x y = ∏ e∈M,chi (y (codeEdge e).2-x (codeEdge e).1) := by
  unfold graph
  rw [←Fintype.prod_prod_type (f:=fun ij : Fin 6 × Fin 6=>if mask M ij.1 ij.2 then chi (y ij.2-x ij.1) else 1)]
  simp only [mask,Prod.mk.eta,decide_eq_true_eq,←prod_filter,filter_mem_eq_inter,univ_inter]
  exact prod_image (fun _ _ _ _ h=>codes_injective h)

noncomputable def monomial (M : Finset (Fin 12)) (x y : L21.Half→ZMod p) : ℝ :=
  maskSign p M*graph (mask M) (labels x) (labels y)

theorem physical_expansion (x y : L21.Half→ZMod p) :
    Cx.prodKer L21.cut x y-1=∑ M∈nonemptyMasks,monomial M x y := by
  let C := fun e : Fin 12=>chi (Spectral.sgnF (p:=p) L21.cut (edgePair e).1 (edgePair e).2*(y (edgePair e).2-x (edgePair e).1))
  have allM : Cx.prodKer L21.cut x y=∑ M∈(univ:Finset (Fin 12)).powerset,∏ e∈M,C e := by
    rw [←prod_one_add,Cx.prodKer,physical_edges,prod_image (fun _ _ _ _ h=>edges_injective h)]
    rfl
  have mon M : (∏ e∈M,C e)=monomial M x y := by
    simp only [C,chi_mul,prod_mul_distrib,monomial,maskSign,mask_product]
    rfl
  rw [allM,←sum_erase_add _ _ (empty_mem_powerset _)]
  simp only [prod_empty,add_sub_cancel_right]
  exact sum_congr rfl (fun M _=>mon M)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
