module

public import Supplement.PhysicalUpperLineDenseLowRemainders
public import Supplement.SelectedUpperELStarKernel
public import Supplement.SelectedUpperELStars
public import Sarkozy.SpectralD.StarMatrixReal
import all Supplement.PhysicalUpperLineDenseLowOldNonstar

/-! The physical complete old star kernel is the EL22 star kernel in either
orientation; the centered estimate therefore transports to the actual dense charts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD Sarkozy.SpectralC
open Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.RecordInduction.UpperPrime WeakExtraction Sarkozy.PartV
set_option maxRecDepth 10000
variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem original_factor (h3 : p%4=3) (x y : I→ZMod p) (e : I×I) :
    (original s e.1 e.2 : ℝ)*chiRe (y e.2-x e.1) = chiPair (sgn s) e x y := by
  change _=chiRe ((sgn s e.1 e.2:ZMod p)*(y e.2-x e.1))
  unfold original sgn
  by_cases a : edge s e.1 e.2
  · simp [a]
  by_cases b : edge s e.2 e.1
  · simp [a,b,chiRe_neg (by omega : p≠2) h3]
  · simp [a,b,chiRe]

private theorem old_star_kernel (h3 : p%4=3) (x y : I→ZMod p) :
    High.star (original s) x y=Spectral.starKer EL.D (x∘chartEquiv) (y∘chartEquiv) := by
  let D := original s
  have ns : Cx.nsKer EL.D (x∘chartEquiv) (y∘chartEquiv)=nonstar D x y := by
    rw [Cx.nsKer_eq,kernel (s:=s) (by omega) h3,←cross s]
    exact (F3Kernel.nonstar_kernel_equiv chartEquiv EL.D.crossPairs EL.D.sgn (sgn s) (geometry s).2.1 x y).symm
  have pr : softKer (fun i j=>(D i j:ℝ)) x y=Cx.prodKer EL.D (x∘chartEquiv) (y∘chartEquiv) := by
    rw [softKer]
    calc _ = ∏ e∈occupied D,(1+(D e.1 e.2:ℝ)*chiRe (y e.2-x e.1)) := by
                apply (prod_subset (subset_univ _) ?_).symm
                intro e _ he
                have zd : D e.1 e.2=0 := by simpa [occupied] using he
                simp [zd]
         _ = ∏ e∈occupied D, (1+chiPair (sgn s) e x y) := by
                apply prod_congr rfl
                intro e _
                rw [original_factor (s:=s) h3]
         _ = _ := by
                rw [←cross s,prod_map]
                apply prod_congr rfl
                intro e _
                change 1+chiRe (((sgn s (code e.1) (code e.2):ℤ):ZMod p)*(y _-x _))=_
                rw [(geometry s).2.1]
                rfl
  rw [Cx.nsKer] at ns
  rw [full_expansion] at pr
  change _-1-_=nonstar D x y at ns
  change softStarPart (fun i j=>(D i j:ℝ)) x y=_
  linarith only [ns,pr]

private theorem centered_real {T : Type*} [Fintype T] [DecidableEq T] (μ : FiniteLaw (T→ZMod p))
    (f : (T→ZMod p)→ℝ) (hf : μ.expect f=0) :
    cent μ.weight (fun x=>(f x:ℂ))=fun x=>(f x:ℂ) := by
  funext x
  simp only [cent,muE_ofReal,hf,Complex.ofReal_zero,sub_zero]

private theorem transport (hn : (injLabellings (ZMod p) (G s)).Nonempty)
    (hn₂ : (injLabellings (ZMod p) EL.D.G).Nonempty) (h3 : p%4=3) (f g : (I→ZMod p)→ℝ) :
    High.form (halfLaw hn) (High.star (original s)) f g =
      High.form (EL.D.halfLaw hn₂) (Spectral.starKer EL.D)
        (fun x=>f (x∘chartEquiv.symm)) (fun y=>g (y∘chartEquiv.symm)) := by
  let η := EL.D.halfLaw hn₂
  let pull := fun (t : (I→ZMod p)→ℝ) (x : EL.Site→ZMod p) => t (x∘chartEquiv.symm)
  have law (t : (I→ZMod p)→ℝ) : (halfLaw hn).expect t=η.expect (pull t) :=
    Cuts.graphLaw_iso EL.D.halfGraph (halfGraph s) chartEquiv (geometry s).1 (EL.D.half_nonempty hn₂) (chart_nonempty hn) t
  have form : High.form (halfLaw hn) (High.star (original s)) f g=High.form η (Spectral.starKer EL.D) (pull f) (pull g) := by
    rw [High.form_nested,High.form_nested,law]
    apply η.expect_congr
    intro x
    change f _*(halfLaw hn).expect _=f _*η.expect _
    rw [law]
    congr 1
    apply η.expect_congr
    intro y
    simp only [pull,old_star_kernel h3,Function.comp_def,Equiv.symm_apply_apply]
  exact form

theorem old_star_centered (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (f g : (I→ZMod p)→ℝ)
    (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    |High.form (halfLaw hn) (High.star (original s)) f g|≤6*rp p*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  have hn₂ := (PartVLaws.tailNonempty_explicit p w (PartVLaws.threshold_le_P3.trans (Nat.cast_le.mpr hp))).two .E .L
  let η := EL.D.halfLaw hn₂
  let pull := fun (t : (I→ZMod p)→ℝ) (x : EL.Site→ZMod p) => t (x∘chartEquiv.symm)
  have law (t : (I→ZMod p)→ℝ) : (halfLaw hn).expect t=η.expect (pull t) :=
    Cuts.graphLaw_iso EL.D.halfGraph (halfGraph s) chartEquiv (geometry s).1 (EL.D.half_nonempty hn₂) (chart_nonempty hn) t
  have form := transport hn hn₂ h3 f g
  have realForm : kernelForm η η (Spectral.starKer EL.D) (pull f) (pull g)=High.form η (Spectral.starKer EL.D) (pull f) (pull g) :=
    (kernelForm_apply ..).trans (High.form_nested ..).symm
  have h46 : 2^46≤p := (by decide : 2^46≤P3).trans hp
  have b := EL.Frame.star_bilinear h46 h3 w hn₂ (fun x=>(pull f x:ℂ)) (fun x=>(pull g x:ℂ))
  rw [centered_real η (pull f) ((law f).symm.trans hf),centered_real η (pull g) ((law g).symm.trans hg),
    bil_ofReal,Complex.norm_real,Real.norm_eq_abs,realForm] at b
  have norms (t : (I→ZMod p)→ℝ) : √(∑ x,η.weight x*‖(pull t x:ℂ)‖^2)=nrm (halfLaw hn) t := by
    rw [real_energy,←High.sqrt_energy]
    exact congrArg Real.sqrt (law (fun y=>t y^2)).symm
  rw [norms,norms] at b
  have r := UpperPrime.FE.rate h46
  change rp p≤_ at r
  have r0 : 0≤rp p := by unfold rp; positivity
  have cost : rp p*(EL.Frame.rawPrice:ℝ)*(1+(EL.Frame.featurePrice:ℝ)*rp p)≤6*rp p := by
    have lim : (EL.Frame.rawPrice:ℝ)*(1+(EL.Frame.featurePrice:ℝ)*rp p)≤6 := by
      norm_num [EL.Frame.rawPrice,EL.Frame.featurePrice]
      linarith only [r]
    rw [mul_assoc,mul_comm 6]
    exact mul_le_mul_of_nonneg_left lim r0
  rw [form]
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (nrm_nonneg ..)) (nrm_nonneg ..))

open Sarkozy.InfluenceGlue Sarkozy.Spectral
open scoped InnerProductSpace

theorem old_star_mean (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) :
    |High.form (halfLaw hn) (High.star (original s)) (fun _=>1) (fun _=>1)|≤360*rp p+252/(p:ℝ) := by
  have hn₂ := (PartVLaws.tailNonempty_explicit p w (PartVLaws.threshold_le_P3.trans (Nat.cast_le.mpr hp))).two .E .L
  let e := cutOne EL.D hn₂
  have hu : ‖e‖=1 := norm_cutOne EL.D hn₂
  have hh : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hard := EL.row_mean w hn₂
  rw [transport hn hn₂ h3,High.form_nested,←kernelForm_apply,←Spectral.inner_l2Map_kernelOp]
  change |⟪e,starOp EL.D hn₂ e⟫_ℝ|≤_
  rw [show starOp EL.D hn₂ e = _ from stars_c EL.D (by omega : p≠2) hn₂,inner_add_right,inner_smul_right,hh,mul_one]
  change |⟪e,l2Map (EL.D.halfLaw hn₂) (EL.star p)⟫_ℝ+⟪e,l2Map (EL.D.halfLaw hn₂) (EL.star p)⟫_ℝ|≤_
  exact (abs_add_le ..).trans ((add_le_add hard hard).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
