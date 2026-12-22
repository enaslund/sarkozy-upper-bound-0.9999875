module

public import Supplement.SelectedUpperRowLayerMarginalStrict

/-! The folded and matching row masses are divided by their own normalizing
constants. Their difference is paired against the actual matching marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.Labellings
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

private theorem densities {X : Type*} [Fintype X] (μ : FiniteLaw X) (f e : X→ℝ) {r : ℝ}
    (r0 : 0≤r) (r1 : r≤1/10000000) (hf : |μ.expect f - 1|≤1500*r)
    (he : |μ.expect e - 1|≤1500*r) (cf : nrm μ (cen μ f)≤1500*r)
    (df : nrm μ (cen μ (fun x=>f x-e x))≤45*r) :
    nrm μ (fun x=>f x/(μ.expect f) - e x/(μ.expect e)) ≤ 47*r := by
  let F := μ.expect f
  let E := μ.expect e
  have f0 : 99/100≤F := by linarith only [(abs_le.mp hf).1,r1]
  have e0 : 99/100≤E := by linarith only [(abs_le.mp he).1,r1]
  have fp : 0<F := (by norm_num : (0:ℝ)<99/100).trans_le f0
  have ep : 0<E := (by norm_num : (0:ℝ)<99/100).trans_le e0
  have z : |E⁻¹| ≤ 102/100 := by rw [abs_of_pos (inv_pos.mpr ep),←one_div,div_le_iff₀ ep];linarith only [e0]
  have w : |F⁻¹-E⁻¹|≤4000*r := by
    rw [show F⁻¹-E⁻¹=(E-F)/(F*E) by field_simp,abs_div,abs_of_pos (mul_pos fp ep),div_le_iff₀ (mul_pos fp ep)]
    have a := abs_sub (E-1) (F-1)
    have c := mul_le_mul f0 e0 (by norm_num) fp.le
    have h := mul_le_mul_of_nonneg_left c (show 0≤4000*r by positivity)
    rw [sub_sub_sub_cancel_right] at a
    change |E-1|≤1500*r at he
    change |F-1|≤1500*r at hf
    linarith only [a,he,hf,h,r0]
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
  change |E⁻¹| * nrm μ (cen μ (fun x=>f x-e x))+|F⁻¹-E⁻¹| * nrm μ (cen μ f)≤47*r
  nlinarith only [h,g,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem form (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (P Q : FiniteLaw (Flat p×Flat p))
    (E : FlatPair P b matchSign) (F : FlatPair Q b sign) (g : Flat p→ℝ) :
    |Q.expect (fun z=>g z.1)-P.expect (fun z=>g z.1)| ≤
      (48*(√(p:ℝ))⁻¹)*nrm (Thin.left P) g := by
  let μ := flatRef hp h3 W b hb
  let R := fun s=>kone μ (Coll.rawKer s)
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have m := first_moments hp h3 W b hb
  obtain ⟨mf,cf,_⟩ := m
  rw [RowsA.mass,kf_one_one] at mf
  have em : |μ.expect (R matchSign)-1|≤1500*r := by
    rw [←μ.expect_const 1,←FiniteLaw.expect_sub]
    apply (Cuts.abs_expect_le_nrm μ _).trans
    apply nrm_le_of_abs_le _ _ (by positivity)
    exact row_mass hp h3 W b hb matchSign (by decide +kernel) (k:=2) (by decide) (by decide +kernel) (by decide +kernel)
  have D := densities μ (R sign) (R matchSign) r0 (RowFoldE.inv_sqrt_le hp) mf em cf (center_bound hp h3 W b hb)
  have eq (s : Exterior.Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
      (L : FiniteLaw (Flat p×Flat p)) (hL : FlatPair L b s) :
      L.expect (fun z=>g z.1)=ip μ g (fun x=>R s x/μ.expect (R s)) := by
    obtain ⟨q,q0,H⟩ := scaled hp h3 W b hb s hs L hL
    have e := (expectation q0 H).2 g (fun _=>1)
    rw [RowsA.mass,kf_one_one,kf_one_right] at e
    simp only [mul_one] at e
    rw [←e]
    change ip μ g (R s)/(μ.expect (R s))=_
    unfold ip
    rw [div_eq_mul_inv,←FiniteLaw.expect_mul_const]
    exact μ.expect_congr fun x=>by ring
  rw [eq sign (by decide +kernel) Q F,eq matchSign (by decide +kernel) P E]
  let d := fun x=>R sign x/μ.expect (R sign)-R matchSign x/μ.expect (R matchSign)
  have id : ip μ g (fun x=>R sign x/μ.expect (R sign))-
      ip μ g (fun x=>R matchSign x/μ.expect (R matchSign))=ip μ g d := by
    unfold ip d
    rw [←FiniteLaw.expect_sub]
    exact μ.expect_congr fun x=>by ring
  rw [id]
  apply (abs_ip_le μ g d).trans
  have h := mul_le_mul (matching_norm hp h3 W b hb P E g) D (FiveType.nrm_nonneg ..)
    (mul_nonneg (by norm_num) (FiveType.nrm_nonneg ..))
  change _ ≤48*r*nrm (Thin.left P) g
  linarith only [h,mul_nonneg r0 (FiveType.nrm_nonneg (Thin.left P) g)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
