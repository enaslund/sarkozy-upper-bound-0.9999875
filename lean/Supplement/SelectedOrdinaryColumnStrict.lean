module

public import Supplement.SelectedOrdinaryColumnComplement
public import Supplement.SelectedOrdinaryColumnRaw

/-! Restricting the twelve independent exterior sites to injective labels multiplies the secondary norm by at most 1.001. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.PartVLaws Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

theorem strict_change (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (g : Flat p→ℝ) :
    nrm (Base.law hp W hb) g≤(1001/1000)*nrm (blockLaw (Base.sites hp W hb)) g := by
  let μ:=Base.law hp W hb
  let ν:=blockLaw (Base.sites hp W hb)
  let q:=Peyre.prob ν Function.Injective
  have lo : 1-1/1000000 ≤ q := by exact (by norm_num : (1:ℝ)-1/1000000=1-1/10^6) ▸ Base.strict_mass hp W hb
  have q0 : 0<q := (by norm_num : (0:ℝ)<1-1/1000000).trans_le lo
  have eq : μ=Peyre.condLaw ν Function.Injective q0 := by
    apply FiniteLaw.ext;intro x
    rw [show (Peyre.condLaw ν Function.Injective q0).weight x=_ from Coll.strict_product_weight (A b) (Base.positive hp W hb) q0 x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]
  have wt (x : Flat p) : μ.weight x≤(1001/1000)*ν.weight x := by
    rw [eq];change ind Function.Injective x*ν.weight x/q≤_
    have small := mul_le_mul_of_nonneg_right lo (ν.nonneg x)
    apply (div_le_iff₀ q0).mpr
    have z:=mul_le_mul_of_nonneg_right (ind_le_one Function.Injective x) (ν.nonneg x)
    nlinarith only [z,small,ν.nonneg x]
  have E := sum_le_sum (s:=univ) fun x _=>mul_le_mul_of_nonneg_right (wt x) (mul_self_nonneg (g x))
  simp only [mul_assoc] at E;rw [←mul_sum] at E
  change ip μ g g ≤ (1001/1000)*ip ν g g at E
  rw [ip_self_eq,ip_self_eq] at E
  apply (sq_le_sq₀ (FiveType.nrm_nonneg ..) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg ..))).mp
  change nrm μ g^2≤((1001/1000)*nrm ν g)^2
  nlinarith only [E,sq_nonneg (nrm ν g)]

theorem strict_correction (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let ν:=Base.sites hp W hb
    let μ:=Base.law hp W hb
    nrm μ (fun x=>correction ν true x-correction ν false x)≤17300000/(p:ℝ) := by
  intro ν μ
  apply (strict_change hp W hb _).trans
  have n := (Cuts.nrm_sub_le (blockLaw ν) (correction ν true) (correction ν false)).trans
    (add_le_add (correction_norm hp h3 W hb true) (correction_norm hp h3 W hb false))
  change _ ≤12*64*(18000/(p:ℝ))+12*16*(18000/p) at n
  apply (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℝ)≤1001/1000)).trans
  rw [div_eq_mul_inv (18000:ℝ),div_eq_mul_inv (17300000:ℝ)]
  linarith only [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]

theorem regular (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let ν:=Base.sites hp W hb
    let μ:=Base.law hp W hb
    nrm μ (fun x=>(raw μ true x-raw μ false x)-emptyPart ν-Principal.principal ν x)≤34500000/(p:ℝ) := by
  intro ν μ
  have h:=hard_outer hp h3 W hW hM hb
  have c:=strict_correction hp h3 W hb
  have eq : (fun x=>(raw μ true x-raw μ false x)-emptyPart ν-Principal.principal ν x) =
      fun x=>((raw μ true x-raw μ false x)-outerDiff ν x)+(correction ν true x-correction ν false x) := by
    funext x;rw [outer_split];ring
  rw [eq]
  exact (Cuts.nrm_add_le μ _ _).trans ((add_le_add h c).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
