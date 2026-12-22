module

public import Supplement.SelectedOrdinarySingleReflect
public import Supplement.SelectedOrdinarySingleTrace
public import Supplement.SelectedOrdinarySingleOrdered
public import Supplement.SelectedOrdinaryMarginalRow

/-! Centered first moments for both orientations of the individual ordinary L kernels on
their actual strict exterior reference law, throughout the selected prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
  Sarkozy.UpperRecords Sarkozy.PartV Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

noncomputable def constant (d : Bool) (b : Flat p) : ℝ :=
  1+(∑j,(Marginal.normalizer b j-2))+fixedPart d b

theorem hard (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b x : Flat p}
    (hb : Function.Injective b) (good : x∈S b) (d : Bool) :
    |kone (Base.law hp W hb) (Coll.rawKer (matrix d)) x-constant d b-∑i,strand d b x i| ≤ 1210000000/(p:ℝ) := by
  let R := kone (Base.law hp W hb) (Coll.rawKer (matrix d)) x
  let U := ∑j,(ratio b x (matrix d) j-1)
  let V := ∑j,Marginal.soft b x d j
  let Z := ∑j,(Marginal.normalizer b j-2)
  let F := ∑i,strand d b x i
  let C := fixedPart d b
  have pp : 0≤(p:ℝ)⁻¹ := by positivity
  have exterior : |R-1-U|≤12*10^8/(p:ℝ) := Marginal.raw_linear hp W hb good d
  have columns : |U-V-Z|≤12*(200000/(p:ℝ)) := by
    dsimp only [U,V,Z]
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _j : I,200000/(p:ℝ) := by
            apply sum_le_sum;intro j _
            rw [show ((ratio b x (matrix d) j-1)-Marginal.soft b x d j)-(Marginal.normalizer b j-2)=
              ratio b x (matrix d) j-Marginal.soft b x d j-(Marginal.normalizer b j-1) by ring]
            exact Marginal.ratio_soft hp W hb good d j
         _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have trace : |V-C-F|≤12288/(p:ℝ) := remainder h3 d hb good
  change |R-(1+Z+C)-F|≤_
  rw [show R-(1+Z+C)-F=(R-1-U)+(U-V-Z)+(V-C-F) by ring]
  have A := abs_add_le (R-1-U) (U-V-Z)
  have B := abs_add_le ((R-1-U)+(U-V-Z)) (V-C-F)
  rw [div_eq_mul_inv] at exterior columns trace ⊢
  linarith only [A,B,exterior,columns,trace,pp]

theorem centered_one (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ := Base.law hp W hb
    let K := Coll.rawKer (F:=ZMod p) (matrix d)
    nrm μ (cen μ (kone μ K))≤850*(√(p:ℝ))⁻¹ := by
  intro μ K
  let F := fun x=>∑i,strand d b x i
  let C := constant d b
  let e := fun x=>kone μ K x-C-F x
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have f : nrm μ F≤729*r := ordered hp h3 W hW hM hb d
  have err : nrm μ e≤121*r := by
    apply nrm_le_of_abs_le μ e (by positivity)
    intro x hx
    have good : x∈S b := by by_contra o;exact hx (ite_eq_right o)
    have pay := hard hp h3 W hb good d
    rw [div_eq_mul_inv,←rr] at pay
    change |e x|≤_ at pay
    nlinarith only [pay,mul_le_mul_of_nonneg_right r1 r0]
  have eq : cen μ (kone μ K)=cen μ (fun x=>F x+e x) := by
    have id : (fun x=>F x+e x) = fun x=>kone μ K x-C := funext (fun x=>by dsimp only [e];ring)
    rw [id]
    funext x
    simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]
    ring
  rw [eq]
  apply (RowsA.nrm_cen_le μ _).trans
  apply (Cuts.nrm_add_le μ F e).trans
  change nrm μ F+nrm μ e≤850*r
  linarith only [f,err]

theorem centered (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    let μ := Base.law hp W hb
    let K := Coll.rawKer (F:=ZMod p) (matrix d)
    nrm μ (cen μ (kone μ K))≤850*(√(p:ℝ))⁻¹ ∧
      nrm μ (cen μ (kone' μ K))≤850*(√(p:ℝ))⁻¹ := by
  intro μ K
  exact ⟨centered_one hp h3 W hW hM hb d,(center_swap hp W hb d).trans_le
    (centered_one hp h3 W hW hM (refl_inj hb) d)⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
