module

public import Supplement.SelectedOrdinaryColumnVerified
public import Supplement.SelectedOrdinaryPrincipalRepair
public import Supplement.SelectedOrdinaryPrincipalRegular

/-! Every positive physical matching label in every selected band satisfies the ordinary-L marginal price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.UpperRecords Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime]

theorem physical_principal (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let μ:=Base.law hp W hb
    let ν:=Base.sites hp W hb
    let r:=(√(p:ℝ))⁻¹
    nrm μ (Principal.principal ν)≤(leading+7000000*r)*r := by
  intro μ ν r
  let J:=fun x=>∑T∈Principal.supports,wOp ν T (Principal.ideal b T) x
  have core : nrm μ J≤(leading+6000000*r)*r := Principal.strict_regular hp h3 W hW hM hb
  have err : nrm μ (fun x=>Principal.principal ν x-J x)≤1000000*r^2 := Principal.ideal_comparison hp h3 W hb
  have eq : Principal.principal ν=(fun x=>(Principal.principal ν x-J x)+J x) := by funext x;ring
  rw [eq]
  exact (Cuts.nrm_add_le μ _ J).trans ((add_le_add err core).trans_eq (by ring))

theorem principal_at (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    ∃c : ℝ,nrm (Base.law hp W hb) (fun x=>Principal.principal (Base.sites hp W hb) x-c)≤
      (leading+10000000*(√(p:ℝ))⁻¹)*(√(p:ℝ))⁻¹ := by
  refine ⟨0,?_⟩
  simp only [sub_zero]
  apply (physical_principal hp h3 W hW hM hb).trans
  nlinarith only [sq_nonneg ((√(p:ℝ))⁻¹)]

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (hW : Target.Weil) (hM : Target.MovingRoot) (n : TailNonempty p) (b : X p)
    (he : (nuOf (OrdinaryLayer.E n)).weight b≠0) :
    nrm (nubOf (OrdinaryLayer.E n) b) (fun x=>kone (nubOf (OrdinaryLayer.E n) b)
      (foldUnit (OrdinaryLayer.E n) (F n) b) x-1)≤((((entry k).prices true .L).marginal:ℝ)*(√(p:ℝ))⁻¹) :=
  selected_of_principal k lo h3 W hW hM n b he
    (principal_at ((RowFoldE.band_prices k).1.trans lo) h3 W hW hM (middle_inj n b he))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
