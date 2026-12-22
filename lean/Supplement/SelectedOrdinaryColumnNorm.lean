module

public import Supplement.SelectedOrdinaryColumnFixed
public import Supplement.SelectedOrdinaryColumnOrdered
public import Supplement.SelectedOrdinaryMarginalRatios

/-! Concentration of one normalized hard column on the strict physical exterior. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.PartVLaws Marginal
variable {p : ℕ} [Fact p.Prime]

theorem hard_norm (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (d : Bool×I) :
    nrm (Base.law hp W hb) (fun x=>ratio b x (matrix d.1) d.2-1) ≤ 50*(√(p:ℝ))⁻¹ := by
  let μ:=Base.law hp W hb
  let z := normalizer b d.2
  let r := (√(p:ℝ))⁻¹
  let F := fun x=>∑i,strand d b x i
  let e := fun x=>ratio b x (matrix d.1) d.2-1-z*F x
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have z0 : 0≤z := by dsimp only [z,normalizer];positivity
  have z1 : |z|≤1001/1000 := by
    rw [abs_of_nonneg z0]
    have a := (abs_le.mp (normalizer_dev hp W hb d.2)).2
    change z-1≤30*r at a
    linarith only [r1,a]
  have unit : z*(16*((A b d.2).card:ℝ)/(p:ℝ))=1 := by
    have a : (0:ℝ)<(A b d.2).card := Nat.cast_pos.mpr (Base.positive hp W hb d.2).card_pos
    dsimp only [z,normalizer]
    field_simp
  have E : nrm μ e≤r/100 := by
    apply nrm_le_of_abs_le μ e (by positivity)
    intro x hx
    have good : x∈S b := by by_contra m;exact hx (ite_eq_right m)
    let U := hardColumn b x d.1 d.2
    let B := soft b x d.1 d.2
    let P := fixedPart d b
    let K := 16*((A b d.2).card:ℝ)/(p:ℝ)
    have n := soft_count hb good d.1 d.2
    have c := fixed_count h3 hb d
    have m := remainder h3 d hb good
    change |B-U|≤24576/p at n
    change |P-K|≤192/p at c
    change |B-P-F x|≤1024/p at m
    have a := abs_add_le (U-B) (B-P-F x)
    have t := abs_add_le ((U-B)+(B-P-F x)) (P-K)
    rw [abs_sub_comm U B] at a
    have eq : e x=z*(((U-B)+(B-P-F x))+(P-K)) := by
      unfold e
      rw [ratio_eq]
      change z*U-1-z*F x=_
      rw [←unit];change z*U-z*K-z*F x=_;ring
    rw [eq,abs_mul]
    have price : |((U-B)+(B-P-F x))+(P-K)|≤25800/(p:ℝ) := by
      rw [div_eq_mul_inv] at n c m ⊢
      linarith only [n,c,m,a,t,inv_nonneg.mpr pp.le]
    have total:=mul_le_mul z1 price (abs_nonneg _) (by norm_num)
    rw [div_eq_mul_inv (25800:ℝ) (p:ℝ),←rr] at total
    nlinarith only [total,mul_le_mul_of_nonneg_right r1 r0,r0]
  have eq : (fun x=>ratio b x (matrix d.1) d.2-1)=fun x=>z*F x+e x := by funext x;dsimp only [e];ring
  rw [eq]
  apply (Cuts.nrm_add_le μ (fun x=>z*F x) e).trans
  rw [Cuts.nrm_smul]
  have K : nrm μ F≤48*r := ordered hp h3 W hW hM hb d
  have t:=mul_le_mul z1 K (FiveType.nrm_nonneg μ F) (by norm_num)
  change |z| *nrm μ F+nrm μ e≤50*r
  linarith only [E,t,r0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
