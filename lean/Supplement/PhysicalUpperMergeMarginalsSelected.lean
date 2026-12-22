module

public import Supplement.PhysicalUpperMergeSelected
public import Supplement.PhysicalUpperMergeMarginals

/-! The four merge families inserted into the selected theorem preserve
both old marginals before any observation or projection. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Extraction
open Nine.Soft Nine.Soft.Stars.Insertion
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
  (hne : UpperNonempty pr) (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (r : ℝ)
  (hr : ∀ i,(√(pr i:ℝ))⁻¹≤r) (r0 : 0≤r) (small : r≤1/1000)
  (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i))

set_option maxHeartbeats 1000000
section Strict
variable [∀ i,Nonempty (Nine.Strict.Half (ZMod (pr i)))] [∀ i,Nonempty (Nine.Strict.Full (ZMod (pr i)))]
theorem sr_preserves (φ) : Preserves pr hne (ofLayer pr hne (srLayer pr hne hp h3 r hr r0 small φ).toLayerLaw) :=
  preserves_renamed pr hne _ (strict_preserves pr hne (0,0) hp h3) srMap (fun _ => ee_auto _) (fun _ => ee_auto _)
theorem rs_preserves (φ) : Preserves pr hne (ofLayer pr hne (rsLayer pr hne hp h3 r hr r0 small φ).toLayerLaw) :=
  preserves_renamed pr hne _ (strict_preserves pr hne (0,0) hp h3) (rsMap φ) (fun _ => ee_auto _) (fun _ => ee_auto _)
end Strict

theorem dr_direct_preserves (φ hφ) : Preserves pr hne (ofLayer pr hne (drDirect pr hne hp h3 r hr r0 small w h4 φ hφ).toLayerLaw) :=
  preserves_renamed pr hne _ (soft_preserves (k:=1) pr hne (φ.1,(0:Fin 2)) (ds_changes φ.1 hφ) hp h3 w h4)
    (fun _ => drLocal) (fun _ => local_dr_auto) (fun _ => local_dr_auto)
theorem rd_direct_preserves (φ hφ) : Preserves pr hne (ofLayer pr hne (rdDirect pr hne hp h3 r hr r0 small w h4 φ hφ).toLayerLaw) :=
  preserves_renamed pr hne _ (soft_preserves (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4)
    (fun _ => rdLocal φ) (fun _ => ef_auto _) (fun _ => ef_auto _)
theorem dr_shift_preserves (φ hφ) : Preserves pr hne (ofLayer pr hne (drShifted pr hne hp h3 w h4 r r0 hr small φ hφ).toLayerLaw) :=
  preserves_renamed pr hne _ (preserves_original pr hne .F .E) drMap (fun k => dr_automorphism k) (fun k => dr_automorphism k)
theorem rd_shift_preserves (φ hφ) : Preserves pr hne (ofLayer pr hne (rdShifted pr hne hp h3 w h4 r r0 hr small φ hφ).toLayerLaw) :=
  preserves_renamed pr hne _ (soft_preserves (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4)
    (rdMap φ) (fun _ => ef_auto _) (fun _ => ef_auto _)

end Sarkozy.RecordInduction.UpperRepair.Rename
