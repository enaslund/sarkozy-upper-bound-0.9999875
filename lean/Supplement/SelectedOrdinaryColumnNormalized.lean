module

public import Supplement.SelectedOrdinaryColumnStrict
public import Supplement.SelectedOrdinaryLayerBaseChart

/-! Physical normalization of the signed marginal once its principal exact-support energy is available. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev leading : ℝ := 1634381/10000

theorem raw_center_of_principal (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b)
    (core : ∃c : ℝ,nrm (Base.law hp W hb) (fun x=>Principal.principal (Base.sites hp W hb) x-c)≤
      (leading+10000000*(√(p:ℝ))⁻¹)*(√(p:ℝ))⁻¹) :
    let μ:=Base.law hp W hb
    let r:=(√(p:ℝ))⁻¹
    nrm μ (cen μ (fun x=>raw μ true x-raw μ false x))≤(leading+44500000*r)*r := by
  intro μ r
  let ν:=Base.sites hp W hb
  obtain ⟨c,hc⟩:=core
  let f:=fun x=>Principal.principal ν x-c
  let e:=fun x=>(raw μ true x-raw μ false x)-emptyPart ν-Principal.principal ν x
  let D:=fun x=>raw μ true x-raw μ false x
  have eq : (fun x=>f x+e x)=fun x=>D x-(emptyPart ν+c) := by funext x;dsimp only [D,f,e];ring
  have ce : cen μ D = cen μ (fun x=>f x+e x) := by
    rw [eq];funext x;simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const];ring
  change nrm μ (cen μ D)≤_
  rw [ce]
  apply (RowsA.nrm_cen_le μ _).trans
  apply (Cuts.nrm_add_le μ f e).trans
  have R : nrm μ e≤34500000/(p:ℝ) := regular hp h3 W hW hM hb
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  change nrm μ f≤(leading+10000000*r)*r at hc
  rw [div_eq_mul_inv,←rr] at R
  exact (add_le_add hc R).trans_eq (by ring)

private theorem densities {X : Type*} [Fintype X] (μ : FiniteLaw X) (f e : X→ℝ) {r : ℝ}
    (r0 : 0≤r) (r1 : r≤1/10^7)
    (hf : |μ.expect f-1|≤602*r) (he : |μ.expect e-1|≤602*r) (cf : nrm μ (cen μ f)≤850*r)
    (df : nrm μ (cen μ (fun x=>f x-e x))≤(leading+44500000*r)*r) :
    nrm μ (fun x=>f x/(μ.expect f)-e x/(μ.expect e))≤(leading+45700000*r)*r := by
  let F:=μ.expect f
  let E:=μ.expect e
  have f0 : 9999/10000≤F := by linarith only [(abs_le.mp hf).1,r1]
  have e0 : 9999/10000≤E := by linarith only [(abs_le.mp he).1,r1]
  have fp : 0<F := (by norm_num : (0:ℝ)<9999/10000).trans_le f0
  have ep : 0<E := (by norm_num : (0:ℝ)<9999/10000).trans_le e0
  have invE : |E⁻¹| ≤1+603*r := by
    rw [abs_of_pos (inv_pos.mpr ep),←one_div,div_le_iff₀ ep]
    have a : 1-602*r≤E := by linarith only [(abs_le.mp he).1]
    have v:=mul_le_mul_of_nonneg_left a (show 0≤1+603*r by positivity)
    nlinarith only [v,mul_le_mul_of_nonneg_right r1 r0]
  have dif : |F⁻¹-E⁻¹|≤1210*r := by
    rw [show F⁻¹-E⁻¹=(E-F)/(F*E) by field_simp,abs_div,abs_of_pos (mul_pos fp ep),div_le_iff₀ (mul_pos fp ep)]
    have ae : |E-F|≤1204*r := by
      have s:=abs_sub (E-1) (F-1)
      rw [sub_sub_sub_cancel_right] at s
      exact s.trans ((add_le_add he hf).trans_eq (by ring))
    have c:=mul_le_mul f0 e0 (by norm_num) fp.le
    have h:=mul_le_mul_of_nonneg_left c (show 0≤1210*r by positivity)
    linarith only [ae,h,r0]
  have eq : (fun x=>f x/(μ.expect f)-e x/(μ.expect e))=
      (fun x=>E⁻¹*cen μ (fun x=>f x-e x) x+(F⁻¹-E⁻¹)*cen μ f x) := by
    funext x;simp only [cen,FiniteLaw.expect_sub]
    change f x/F-e x/E=E⁻¹*((f x-e x)-(F-E))+(F⁻¹-E⁻¹)*(f x-F)
    field_simp;ring
  rw [eq]
  apply (Cuts.nrm_add_le ..).trans
  rw [Cuts.nrm_smul,Cuts.nrm_smul]
  have p0 : 0≤1+603*r := by positivity
  have a := mul_le_mul invE df (FiveType.nrm_nonneg ..) p0
  have c := mul_le_mul dif cf (FiveType.nrm_nonneg ..) (by positivity)
  apply (add_le_add a c).trans
  have small : leading+44500000*r≤168 := by dsimp only [leading];linarith only [r1]
  have second := mul_le_mul_of_nonneg_right small (sq_nonneg r)
  nlinarith only [second,sq_nonneg r]

theorem form_of_principal (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b)
    (core : ∃c : ℝ,nrm (Base.law hp W hb) (fun x=>Principal.principal (Base.sites hp W hb) x-c)≤
      (leading+10000000*(√(p:ℝ))⁻¹)*(√(p:ℝ))⁻¹)
    (P Q : FiniteLaw (Flat p×Flat p)) (E : FlatPair P b matchSign) (F : FlatPair Q b sign) (g : Flat p→ℝ) :
    let r:=(√(p:ℝ))⁻¹
    |Q.expect (fun z=>g z.1)-P.expect (fun z=>g z.1)|≤((leading+52000000*r)*r)*nrm (Thin.left P) g := by
  intro r
  let μ:=Base.law hp W hb
  let R:=fun s=>kone μ (Coll.rawKer s)
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^7 := Base.rate hp
  have fc : nrm μ (cen μ (R sign))≤850*r := by
    have eq : cen μ (R sign)=cen μ (fun x=>R sign x-1) := by
      funext x;simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const];ring
    rw [eq]
    apply (RowsA.nrm_cen_le μ _).trans
    exact (norm_size hp h3 W hW hM hb true).trans (by linarith only [r0])
  have D := densities μ (R sign) (R matchSign) r0 r1 (mean_size hp h3 W hW hM hb true)
    (mean_size hp h3 W hW hM hb false) fc (raw_center_of_principal hp h3 W hW hM hb core)
  have eq (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
      (L : FiniteLaw (Flat p×Flat p)) (hL : FlatPair L b s) :
      L.expect (fun z=>g z.1)=ip μ g (fun x=>R s x/μ.expect (R s)) := by
    obtain ⟨q,q0,H⟩:=Base.scaled hp W hb s hs L hL
    have a:=(PinnedSites.expectation q0 H).2 g (fun _=>1)
    rw [RowsA.mass,kf_one_one,kf_one_right] at a
    simp only [mul_one] at a
    rw [←a]
    change ip μ g (R s)/(μ.expect (R s))=_
    unfold ip
    rw [div_eq_mul_inv,←FiniteLaw.expect_mul_const]
    exact μ.expect_congr fun x=>by ring
  rw [eq sign (signs true) Q F,eq matchSign (signs false) P E]
  let d:=fun x=>R sign x/μ.expect (R sign)-R matchSign x/μ.expect (R matchSign)
  have id : ip μ g (fun x=>R sign x/μ.expect (R sign))-
      ip μ g (fun x=>R matchSign x/μ.expect (R matchSign))=ip μ g d := by
    unfold ip d;rw [←FiniteLaw.expect_sub];exact μ.expect_congr fun x=>by ring
  rw [id]
  apply (abs_ip_le μ g d).trans
  have g1 : 1≤1+34100*r := by linarith only [r0]
  have gate : 1+17000*r≤(1+34100*r)*(1-17000*r) := by
    nlinarith only [mul_le_mul_of_nonneg_right r1 r0,r0]
  have change := Base.matching_norm_of_ratio hp W hb (17000*r) (1+34100*r) (by positivity) g1
    (fun _ hx=>Base.match_point hp W hb hx) gate P E g
  have mul := mul_le_mul change D (FiveType.nrm_nonneg ..) (mul_nonneg (by positivity) (FiveType.nrm_nonneg ..))
  have small : leading+45700000*r≤169 := by dsimp only [leading];linarith only [r1]
  have price : (1+34100*r)*((leading+45700000*r)*r)≤(leading+52000000*r)*r := by
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg r),sq_nonneg r]
  apply mul.trans
  change ((1+34100*r)*nrm (Thin.left P) g)*((leading+45700000*r)*r)≤_
  calc _ = ((1+34100*r)*((leading+45700000*r)*r))*nrm (Thin.left P) g := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right price (FiveType.nrm_nonneg ..)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
