module

public import Supplement.PhysicalUpperMergePerturbation
public import Supplement.PhysicalUpperMergeDirect

/-! The remaining twelve DR and RD patterns use different field
permutations on the two halves. Their covariance surcharge is 10/√b. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.PartVLaws Sarkozy.Labellings
open Sarkozy.Extraction Nine.Soft.Stars.Insertion

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime] (hne : UpperNonempty pr)
variable (hp : ∀ i,2^47≤pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i))
variable (r : ℝ) (r0 : 0≤r) (hr : ∀ i,(√(pr i:ℝ))⁻¹≤r) (small : r≤1/1000)

theorem dr_automorphism {L : Type} [Fintype L] [DecidableEq L] (k : Fin 2) :
    IsAutomorphism (fieldGraph .F .E L) (onLayers fun _ => drMap k) := by
  fin_cases k
  · exact fe_auto (Equiv.refl _)
  · exact fe_auto (Equiv.swap 0 2)

noncomputable def drShifted (φ : pattern (.D,.R)) (hφ : φ.1=0) : Layer pr hne r (.D,.R) φ 10 10 := by
  let D := originalField pr hne .F .E
  apply fromRenamed (t:=(.D,.R)) (φ:=φ) pr hne D drMap (fun k => dr_automorphism k)
  · intro x hx j i
    exact old_query pr hne (a:=.F) (b:=.E) (dr_old_edges φ hφ j) x hx i
  · intro f g
    have zero (u v : test pr .F .E) : |change pr hne D.law u v|≤0*r*norm pr hne u*norm pr hne v := by
      change |eval pr (original pr hne .F .E) u v-eval pr (original pr hne .F .E) u v|≤_
      rw [sub_self,abs_zero,zero_mul,zero_mul,zero_mul]
    have cov := original_covariance (k:=1) pr hne hp h3 w h4 ((1:Fin 3),(0:Fin 2)) (ds_changes 1 (by decide)) r r0 hr small
    have h := cost_renamed pr hne D drMap (fun k => dr_automorphism k) (fun k => dr_automorphism k) zero cov f g
    rw [show (0:ℝ)+2*5=10 by norm_num] at h
    exact h

noncomputable def rdShifted (φ : pattern (.R,.D)) (hφ : φ.1.2=2) : Layer pr hne r (.R,.D) φ
    (((Nine.perSym 2+Nine.perSkew 2:ℚ):ℝ)+10) (((Nine.perSym 2+Nine.perSkew 2:ℚ):ℝ)+10) := by
  let D := correctedField (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4
  let E := ofLayer (t:=Nine.Soft.st 2) pr hne D
  apply fromRenamed (t:=(.R,.D)) (φ:=φ) pr hne E (rdMap φ) (fun _ => ef_auto _)
  · intro x hx
    exact from_match pr (rd_shift_queries φ hφ) x (D.supported_queries x hx)
  · intro f g
    have cov := original_covariance (k:=2) pr hne hp h3 w h4 ((0:Fin 2),(0:Fin 3)) sd_changes r r0 hr small
    have price := raw_bound (t:=Nine.Soft.st 2) pr hne D
      (pricedFullBounds (k:=2) pr hne ((0:Fin 2),(0:Fin 3)) sd_changes hp h3 w h4 r r0 hr small)
    rw [Rat.cast_add]
    have h := cost_renamed pr hne E (rdMap φ) (fun _ => ef_auto _) (fun _ => ef_auto _) price cov f g
    rw [show (2:ℝ)*5=10 by norm_num] at h
    exact h

end Sarkozy.RecordInduction.UpperRepair.Rename
