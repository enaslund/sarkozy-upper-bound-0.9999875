module

public import Supplement.SelectedUpperELObservedStar
public import Supplement.SelectedUpperELVerified

/-! The two physical EL22 observation bounds at the upper prime thresholds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Observed

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped BigOperators InnerProductSpace

def cap (b : Bool) : ℚ := if b then 223/100 else 1/25
def centered (b : Bool) : ℚ := cap b - EL.loss false
variable {p : ℕ} [Fact p.Prime] (b : Bool) (hp : 2^47 ≤ p) (hp3 : p%4=3)
  (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hne : (injLabellings (ZMod p) D.G).Nonempty)

include hp hp3 hW h4 in
theorem abs_centered (F : (Site → ZMod p) → ℝ) (hF : Observable (sites b) (fun x => (F x:ℂ)))
    (h0 : ⟪cutOne D hne,l2Map (D.halfLaw hne) F⟫_ℝ=0) :
    |⟪l2Map (D.halfLaw hne) F,cutOp D hne (l2Map (D.halfLaw hne) F)⟫_ℝ| ≤
      ((centered b:ℝ)*rp p)*‖l2Map (D.halfLaw hne) F‖^2 := by
  let v := l2Map (D.halfLaw hne) F
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hrate : rp p ≤ (1/11860000:ℝ) := by
    have h := Chamber.anchor_rate false hp
    norm_num [Chamber.scale,one_div] at h ⊢
    exact h
  have hz := EL.normalizer (by omega : 2^46 ≤ p) hW hne (fun v u => EL.err_form hW hne h4 v u (by omega))
  have hz0 : 0 < Cx.Z0 D hne := lt_of_lt_of_le (by norm_num) hz
  have hctr : 0 ≤ (centered b:ℝ) := Rat.cast_nonneg.mpr (by cases b <;> decide +kernel)
  have hrat : price b * (1001/1000:ℚ) + 387400/11860000 ≤ centered b*(9999/10000:ℚ) := by
    cases b <;> decide +kernel
  have hR := (Rat.cast_le (K:=ℝ)).mpr hrat
  push_cast at hR
  have hscalar : rp p*((price b:ℝ)*(1001/1000)+1400*rp p)+386000*(rp p)^2 ≤
      ((centered b:ℝ)*rp p)*Cx.Z0 D hne := by
    have hsum : (price b:ℝ)*(1001/1000)+387400*rp p ≤ (centered b:ℝ)*(9999/10000) := by
      apply le_trans _ hR
      linarith only [hrate]
    calc _ = rp p*((price b:ℝ)*(1001/1000)+387400*rp p) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hsum hr
         _ = ((centered b:ℝ)*rp p)*(9999/10000) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hz (mul_nonneg hctr hr)
  have hd := star_form b (by omega) hp3 hW hne F hF h0
  have he := EL.sharp_residual (by omega) hW h4 hne v v
  rw [←sq,div_eq_mul_inv,←rp_sq] at he
  change |⟪v,cutOp D hne v⟫_ℝ| ≤ (_*rp p)*‖v‖^2
  change ⟪cutOne D hne,v⟫_ℝ=0 at h0
  change |⟪v,starOp D hne v⟫_ℝ| ≤ _*‖v‖^2 at hd
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,abs_div,abs_of_pos hz0,div_le_iff₀ hz0,
    Cx.K0_expansion D hne (by omega),h0,zero_smul,zero_add,inner_sub_right,inner_add_right,
    add_sub_assoc,←inner_sub_right]
  have h := mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖v‖)
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hd).1,(abs_le.mp he).1,h]
  · linarith only [(abs_le.mp hd).2,(abs_le.mp he).2,h]

include hp hp3 hW h4 in
theorem lower_and_covariance (F : (Site → ZMod p) → ℝ) (hF : Observable (sites b) (fun x => (F x:ℂ))) :
    -((cap b:ℝ)*rp p)*Recentering.nrm (D.halfLaw hne) F^2 ≤ D.cutForm hne F F ∧
    |D.cutForm hne F F-(D.cutForm hne F (fun _ => 1))^2| ≤
      ((cap b:ℝ)*rp p)*Recentering.nrm (D.halfLaw hne) F^2 := by
  let μ := D.halfLaw hne
  let e := cutOne D hne
  let T := cutOp D hne
  let v := l2Map μ F
  let a := ⟪e,v⟫_ℝ
  let F₀ := fun x => F x-a
  let u := l2Map μ F₀
  have huEq : u=v-a • e := by
    change l2Map μ F₀ = l2Map μ F-a • l2Map μ (fun _ => 1)
    rw [←map_smul,←map_sub]
    congr 1
    funext x
    simp [F₀]
  have hobs : Observable (sites b) (fun x => (F₀ x:ℂ)) := by
    intro x y hxy
    simp only [F₀,Complex.ofReal_sub,hF x y hxy]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hrate : rp p ≤ 1/11860000 := by
    have h := Chamber.anchor_rate false hp
    norm_num [Chamber.scale,one_div] at h ⊢
    exact h
  have he : ‖e‖=1 := norm_cutOne D hne
  have h11 : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have h0 : ⟪e,u⟫_ℝ=0 := by rw [huEq,inner_sub_right,inner_smul_right,h11,mul_one]; exact sub_self _
  have hu : ⟪u,e⟫_ℝ=0 := (real_inner_comm _ _).trans h0
  have hv : v=a • e + u := by rw [huEq]; abel
  have hsplit : ‖v‖^2 = a^2 + ‖u‖^2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (a • e) u
      (by rw [real_inner_smul_left,h0,mul_zero])
    rw [←hv,norm_smul,he,mul_one,Real.norm_eq_abs] at hpy
    nlinarith only [hpy,sq_abs a]
  have hq : ⟪v,T v⟫_ℝ = a^2 + 2*a*⟪u,T e⟫_ℝ + ⟪u,T u⟫_ℝ := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have hmean : ⟪e,T e⟫_ℝ=1 := cutOp_mean D hne
    have hs : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((cutOp_isSymmetric D hne e u).symm).trans (real_inner_comm _ _)
    rw [hmean,hs]
    ring
  have hm : |⟪u,T e⟫_ℝ| ≤ (194*rp p)*‖u‖ := by
    apply (EL.mixed (by omega : 2^46 ≤ p) hW hne (fun t s => EL.err_form hW hne h4 t s (by omega)) u hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<9999/10000),div_eq_mul_inv (150014126:ℝ),←rp_sq]
    have h' := mul_le_mul_of_nonneg_right hrate hr
    nlinarith only [h',hr]
  have hm2 : ⟪u,T e⟫_ℝ^2 ≤ (194*rp p)^2*‖u‖^2 := by
    rw [←mul_pow,←sq_abs ⟪u,T e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hδ : (194*rp p)^2 ≤ (EL.loss false:ℝ)*rp p := by
    norm_num [EL.loss,EL.mixedPrice,Chamber.scale]
    nlinarith only [mul_le_mul_of_nonneg_right hrate hr]
  have hc := abs_le.mp (abs_centered b hp hp3 hW h4 hne F₀ hobs h0)
  change -(((centered b:ℝ)*rp p)*‖u‖^2) ≤ ⟪u,T u⟫_ℝ ∧
    ⟪u,T u⟫_ℝ ≤ ((centered b:ℝ)*rp p)*‖u‖^2 at hc
  have hn : Recentering.nrm μ F^2=‖v‖^2 := by
    dsimp only [v]
    rw [norm_l2Map_sq,Recentering.nrm,Real.sq_sqrt]
    · exact μ.expect_congr fun x => (sq (F x)).symm
    · exact μ.expect_nonneg fun x => mul_self_nonneg (F x)
  have hrow : D.cutForm hne F (fun _ => 1)=a+⟪u,T e⟫_ℝ := by
    rw [←(cutOp_form D hne F (fun _ => 1)).1]
    change ⟪v,T e⟫_ℝ=_
    rw [hv,inner_add_left,real_inner_smul_left,show ⟪e,T e⟫_ℝ=1 from cutOp_mean D hne,mul_one]
  rw [←(cutOp_form D hne F F).1,hrow]
  change -(_*rp p)*Recentering.nrm μ F^2 ≤ ⟪v,T v⟫_ℝ ∧
    |⟪v,T v⟫_ℝ-(a+⟪u,T e⟫_ℝ)^2| ≤ _*Recentering.nrm μ F^2
  rw [hn,hq,hsplit]
  have hcap : 0 ≤ (cap b:ℝ) := Rat.cast_nonneg.mpr (by cases b <;> decide +kernel)
  unfold centered at hc
  push_cast at hc
  have δ := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖u‖)
  have ha := mul_nonneg (mul_nonneg hcap hr) (sq_nonneg a)
  constructor
  · nlinarith only [hc.1,hm2,δ,sq_nonneg (a+⟪u,T e⟫_ℝ),ha]
  · apply abs_le.mpr
    constructor
    · nlinarith only [hc.1,hm2,δ,ha]
    · have hLoss : 0≤(EL.loss false:ℝ) := by norm_num [EL.loss,EL.mixedPrice,Chamber.scale]
      nlinarith only [hc.2,sq_nonneg ⟪u,T e⟫_ℝ,ha,mul_nonneg (mul_nonneg hLoss hr) (sq_nonneg ‖u‖)]

include hp hp3 hW h4 in
theorem lower (F : (Site → ZMod p) → ℝ) (hF : Observable (sites b) (fun x => (F x:ℂ))) :
    -((cap b:ℝ)*rp p)*Recentering.nrm (D.halfLaw hne) F^2 ≤ D.cutForm hne F F :=
  (lower_and_covariance b hp hp3 hW h4 hne F hF).1

private theorem selected {O : Type} [Fintype O] [DecidableEq O] (obs : O → Site)
    (hO : ∀ o, obs o ∈ sites b) (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3) (hp : PartV.P3 ≤ p)
    {g : ℚ} (hg : cap b ≤ g) : ObservedLower obs g p := by
  intro hne h
  let F := h ∘ fun x => x ∘ obs
  have hv : Observable (sites b) (fun x => (F x:ℂ)) := by
    intro x y hxy
    exact congrArg (fun z => (h z:ℂ)) (funext fun o => (hxy _ (hO o)).symm)
  have hp' := (show 2^47 ≤ PartV.P3 by decide +kernel).trans hp
  have bound := lower b hp' hp3 (weilBound_of_target w p (by omega)) (DLK.fourCycleBound f (by omega)) hne F hv
  apply le_trans _ bound
  have h' : (cap b:ℝ) ≤ (g:ℝ) := Rat.cast_le.mpr hg
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right h' (by unfold rp; positivity))) (sq_nonneg _)

theorem selectedG (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3) (hp : PartV.P3 ≤ p) :
    CommonPrimeEstimate p (decide (2^48 ≤ p)) .obsG := by
  apply selected true BlockInputs.obsRL (by decide +kernel) w f hp3 hp
  cases decide (2^48 ≤ p) <;> decide +kernel

theorem selectedC (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3) (hp : PartV.P3 ≤ p) :
    CommonPrimeEstimate p (decide (2^48 ≤ p)) .obsC := by
  apply selected false BlockInputs.obsCL (by decide +kernel) w f hp3 hp
  cases decide (2^48 ≤ p) <;> decide +kernel

end Sarkozy.RecordInduction.UpperPrime.EL.Observed
