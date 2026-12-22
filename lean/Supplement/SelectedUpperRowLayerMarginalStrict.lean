module

public import Supplement.SelectedUpperRowLayerMarginalRemainder

/-! Centered difference of the two physical raw row masses on the strict
six-site pin law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
open LayerCycles (Y M)
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

private theorem weight (x : Flat p) :
    (flatRef hp h3 W b hb).weight x ≤ (1001/1000)*(blockLaw (sites hp h3 W b hb)).weight x := by
  let A := fun j=>LayerCycles.allowed b (order.symm j).1 (order.symm j).2
  let lam := blockLaw (sites hp h3 W b hb)
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith only [big]
  have lo (j : Fin 6) : (p:ℝ)/33≤(A j).card := by
    linarith only [big,(LayerCycles.allowed_card h3 W b hb (order.symm j).1 (order.symm j).2).1]
  have eq : S b=Coll.strictSet A := by ext z; simp only [S,mem_pinLab,Coll.strictSet,mem_filter,mem_univ,true_and,cell b hb];rfl
  rw [flat_weight hp h3 W b hb]
  change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)≤(1001/1000)*lam.weight x
  rw [eq]
  by_cases mem : x∈Coll.strictSet A
  · rw [ite_eq_left mem]
    have h : ∀j,x j∈A j := (show Function.Injective x ∧ ∀j,x j∈A j by simpa only [Coll.strictSet,mem_filter,mem_univ,true_and] using mem).2
    rw [show lam.weight x=_ from Coll.product_allowed_weight A
      (fun j=>LayerCycles.allowed_pos hp h3 W b hb (order.symm j).1 (order.symm j).2) x,ite_eq_left h]
    have v : 0<volume A := prod_pos fun j _=>(div_pos p0 (by norm_num)).trans_le (lo j)
    have f : 495/(p:ℝ)≤1/10000 := (div_le_iff₀ p0).mpr (by linarith only [big])
    have lc := (fraction_bounds A lo).1
    have n : 0<((Coll.strictSet A).card:ℝ) := (mul_pos (by linarith : 0<1-495/(p:ℝ)) v).trans_le lc
    rw [prod_inv_distrib]
    change ((Coll.strictSet A).card:ℝ)⁻¹≤(1001/1000)*(volume A)⁻¹
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ n v,one_mul]
    have z := mul_le_mul_of_nonneg_right (show (9999:ℝ)/10000≤1-495/(p:ℝ) by linarith only [f]) v.le
    linarith only [lc,z]
  · rw [ite_eq_right mem]
    exact mul_nonneg (by norm_num) (lam.nonneg _)

theorem center_bound :
    let μ := flatRef hp h3 W b hb
    nrm μ (cen μ (fun x=>kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x)) ≤ 45*(√(p:ℝ))⁻¹ := by
  intro μ
  let ν := sites hp h3 W b hb
  let lam := blockLaw ν
  let r := (√(p:ℝ))⁻¹
  let D := fun x=>kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x
  have r0 : 0≤r := by positivity
  obtain ⟨c,F⟩ := product_bound hp h3 W b hb
  let f := fun x=>diff ν x-c
  change nrm lam f≤42*r at F
  have norm : nrm μ f ≤ 43*r := by
    have H := sum_le_sum (s:=univ) fun x _=>mul_le_mul_of_nonneg_right (weight hp h3 W b hb x) (mul_self_nonneg (f x))
    simp_rw [mul_assoc] at H
    rw [←mul_sum] at H
    change ip μ f f≤(1001/1000)*ip lam f f at H
    rw [ip_self_eq,ip_self_eq] at H
    have sq := pow_le_pow_left₀ (FiveType.nrm_nonneg lam f) F 2
    nlinarith only [H,sq,sq_nonneg r,FiveType.nrm_nonneg μ f,r0]
  let err := fun x=>D x-diff ν x
  have resid : nrm μ err≤2*r := by
    apply nrm_le_of_abs_le μ err (by positivity)
    intro x hx
    have mem : x∈S b := by by_contra e; exact hx (by rw [flat_weight hp h3 W b hb];exact ite_eq_right e)
    have ff := remainder hp h3 W b hb x mem sign (by decide +kernel) (k:=3)
      (by decide) (by decide +kernel) (by decide +kernel)
    have ee := remainder hp h3 W b hb x mem matchSign (by decide +kernel) (k:=2)
      (by decide) (by decide +kernel) (by decide +kernel)
    let L := fun s=>∑j,(column ν s x j-1)
    have eq : diff ν x=L sign-L matchSign := by simp only [diff,L,←sum_sub_distrib,sub_sub_sub_cancel_right]
    change |D x-diff ν x|≤_
    rw [eq]
    have z : D x-(L sign-L matchSign)=(kone μ (Coll.rawKer sign) x-1-L sign)-(kone μ (Coll.rawKer matchSign) x-1-L matchSign) := by unfold D;ring
    rw [z]
    exact (abs_sub ..).trans (by linarith only [ff,ee])
  have e : cen μ D=cen μ (fun x=>f x+err x) := by
    have eq : (fun x=>f x+err x)=(fun x=>D x-c) := funext fun x=>by unfold f err;ring
    rw [eq]
    funext x
    simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]
    ring
  rw [show (fun x=>kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x)=D from rfl,e]
  apply (RowsA.nrm_cen_le ..).trans
  apply (Cuts.nrm_add_le μ f err).trans
  change nrm μ f+nrm μ err≤45*r
  linarith only [norm,resid]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
