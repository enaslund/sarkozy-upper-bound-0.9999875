module

public import Supplement.SelectedOrdinaryMarginalCenter
public import Supplement.SelectedOrdinaryLayerBaseChart

public import Supplement.SelectedOrdinaryMarginalPrime

/-! Each physical row uses its own mass and the test function norm is on the matching law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
  Sarkozy.UpperRecords Sarkozy.PartV Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

private theorem densities {X : Type*} [Fintype X] (μ : FiniteLaw X) (f e : X→ℝ) {r : ℝ}
    (r0 : 0≤r) (r1 : r≤1/10^12) (hf : |μ.expect f - 1|≤100000*r)
    (he : |μ.expect e - 1|≤100000*r) (cf : nrm μ (cen μ f)≤100000*r)
    (delta_mean : |μ.expect f-μ.expect e|≤164*r)
    (df : nrm μ (cen μ (fun x=>f x-e x))≤(163448/1000)*r) :
    nrm μ (fun x=>f x/(μ.expect f) - e x/(μ.expect e)) ≤ (163449/1000)*r := by
  let F := μ.expect f
  let E := μ.expect e
  have f0 : 999999/1000000≤F := by linarith only [(abs_le.mp hf).1,r1]
  have e0 : 999999/1000000≤E := by linarith only [(abs_le.mp he).1,r1]
  have fp : 0<F := (by norm_num : (0:ℝ)<999999/1000000).trans_le f0
  have ep : 0<E := (by norm_num : (0:ℝ)<999999/1000000).trans_le e0
  have z : |E⁻¹| ≤ 1000002/1000000 := by rw [abs_of_pos (inv_pos.mpr ep),←one_div,div_le_iff₀ ep];linarith only [e0]
  have w : |F⁻¹-E⁻¹|≤165*r := by
    rw [show F⁻¹-E⁻¹=(E-F)/(F*E) by field_simp,abs_div,abs_of_pos (mul_pos fp ep),div_le_iff₀ (mul_pos fp ep)]
    have a : |E-F|≤164*r := (abs_sub_comm ..).trans_le delta_mean
    have c := mul_le_mul f0 e0 (by norm_num) fp.le
    have h := mul_le_mul_of_nonneg_left c (show 0≤165*r by positivity)
    linarith only [a,h,r0]
  have eq : (fun x=>f x/(μ.expect f)-e x/(μ.expect e))=
      (fun x=>E⁻¹*cen μ (fun x=>f x-e x) x+(F⁻¹-E⁻¹)*cen μ f x) := by
    funext x
    simp only [cen,FiniteLaw.expect_sub]
    change f x/F-e x/E=E⁻¹*((f x-e x)-(F-E))+(F⁻¹-E⁻¹)*(f x-F)
    field_simp
    ring
  rw [eq]
  apply (Cuts.nrm_add_le ..).trans
  rw [Cuts.nrm_smul,Cuts.nrm_smul]
  have h := mul_le_mul z df (FiveType.nrm_nonneg ..) (by norm_num)
  have g := mul_le_mul w cf (FiveType.nrm_nonneg ..) (by positivity)
  change |E⁻¹| * nrm μ (cen μ (fun x=>f x-e x))+|F⁻¹-E⁻¹| * nrm μ (cen μ f)≤(163449/1000)*r
  nlinarith only [h,g,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem form (hp : floor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (hM : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) (P Q : FiniteLaw (Flat p×Flat p))
    (E : FlatPair P b matchSign) (F : FlatPair Q b sign) (g : Flat p→ℝ) :
    |Q.expect (fun z=>g z.1)-P.expect (fun z=>g z.1)| ≤
      ((16345/100)*(√(p:ℝ))⁻¹)*nrm (Thin.left P) g := by
  let μ := Base.law (floor_low hp) W hb
  let R := fun s=>kone μ (Coll.rawKer s)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 : r≤1/10^12 := floor_rate hp
  obtain ⟨fm,fc,_⟩ := Base.first_moments_matrix (floor_low hp) W hb true
  obtain ⟨em,_,_⟩ := Base.first_moments_matrix (floor_low hp) W hb false
  rw [RowsA.mass,kf_one_one] at fm em
  have dmean : |μ.expect (R sign)-μ.expect (R matchSign)|≤164*r := by
    rw [←FiniteLaw.expect_sub]
    apply (Cuts.abs_expect_le_nrm μ _).trans
    apply (raw_norm hp h3 W hW hM hb).trans
    linarith only [r0]
  have D := densities μ (R sign) (R matchSign) r0 r1 fm em fc dmean (center_bound hp h3 W hW hM hb)
  have eq (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
      (L : FiniteLaw (Flat p×Flat p)) (hL : FlatPair L b s) :
      L.expect (fun z=>g z.1)=ip μ g (fun x=>R s x/μ.expect (R s)) := by
    obtain ⟨q,q0,H⟩ := Base.scaled (floor_low hp) W hb s hs L hL
    have e := (PinnedSites.expectation q0 H).2 g (fun _=>1)
    rw [RowsA.mass,kf_one_one,kf_one_right] at e
    simp only [mul_one] at e
    rw [←e]
    change ip μ g (R s)/(μ.expect (R s))=_
    unfold ip
    rw [div_eq_mul_inv,←FiniteLaw.expect_mul_const]
    exact μ.expect_congr fun x=>by ring
  rw [eq sign (signs true) Q F,eq matchSign (signs false) P E]
  let d := fun x=>R sign x/μ.expect (R sign)-R matchSign x/μ.expect (R matchSign)
  have id : ip μ g (fun x=>R sign x/μ.expect (R sign))-
      ip μ g (fun x=>R matchSign x/μ.expect (R matchSign))=ip μ g d := by
    unfold ip d
    rw [←FiniteLaw.expect_sub]
    exact μ.expect_congr fun x=>by ring
  rw [id]
  apply (abs_ip_le μ g d).trans
  have change := Base.matching_norm_of_ratio (floor_low hp) W hb (100000*r) (1000001/1000000) (by positivity) (by norm_num)
    (fun _ hx=>Base.point (floor_low hp) W hb hx false) (by linarith only [r1]) P E g
  have h := mul_le_mul change D (FiveType.nrm_nonneg ..)
    (mul_nonneg (by norm_num) (FiveType.nrm_nonneg ..))
  change _ ≤(16345/100)*r*nrm (Thin.left P) g
  linarith only [h,mul_nonneg r0 (FiveType.nrm_nonneg (Thin.left P) g)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
