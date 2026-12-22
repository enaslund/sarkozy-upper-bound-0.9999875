module

public import Supplement.SelectedUpperRowLayerFoldVerified

/-! Explicit matching row moments and the norm transport to the actual matching marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

private theorem shape : (Coll.pairSet matchSign).card=12 ∧ (Coll.pairSet (pinSwap matchSign)).card=12 ∧
    (∀ j,(pinNY matchSign j).card=2) ∧ ∀ j,(pinNY (pinSwap matchSign) j).card=2 := by decide +kernel

theorem matching_swap (x y : Flat p) : Coll.rawKer (pinSwap matchSign) y x = Coll.rawKer matchSign x y := by
  have s : ∀ i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := by decide +kernel
  rw [Coll.rawKer_indicator _ (pinSwap_signs s),Coll.rawKer_indicator _ s,shape.1,shape.2.1]
  by_cases h : Coll.Compatible matchSign x y
  · rw [ite_eq_left h,ite_eq_left ((compatible_swap _ _ _).mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hy=>h ((compatible_swap _ _ _).mp hy))]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : I=>b i.1 i.2))

theorem matching_moments :
    let μ := flatRef hp h3 W b hb
    let K := Coll.rawKer (F:=ZMod p) matchSign
    let d := 1500*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have signs : ∀ i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := by decide +kernel
  have L := nrm_le_of_abs_le μ (fun x=>kone μ K x-1) (show 0≤d by positivity)
    (row_mass hp h3 W b hb matchSign signs (by decide : 2≤3) shape.1 shape.2.2.1)
  have R := nrm_le_of_abs_le μ (fun x=>kone' μ K x-1) (show 0≤d by positivity) (fun x hx=>by
    have eq : kone' μ K x = kone μ (Coll.rawKer (pinSwap matchSign)) x :=
      sum_congr rfl fun y _=>congrArg (μ.weight y * ·) (matching_swap y x).symm
    rw [eq]
    exact row_mass hp h3 W b hb (pinSwap matchSign) (pinSwap_signs signs) (by decide : 2≤3)
      shape.2.1 shape.2.2.2 x hx)
  have center (f : Flat p→ℝ) : nrm μ (cen μ f) ≤ nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(center _).trans L,(center _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L


private theorem matching_weight_precise (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (x : Flat p) :
    (flatRef hp h3 W b hb).weight x ≤ (1+3005*(√(p:ℝ))⁻¹)*(Thin.left P).weight x := by
  let μ := flatRef hp h3 W b hb
  let K := Coll.rawKer (F:=ZMod p) matchSign
  let r := (√(p:ℝ))⁻¹
  have signs : ∀i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := by decide +kernel
  obtain ⟨q,q0,h⟩ := scaled hp h3 W b hb matchSign signs P H
  have mass := (expectation q0 h).1
  change RowsA.mass μ K=q at mass
  have point : ∀ x,μ.weight x≠0 → |kone μ K x-1|≤1500*r :=
    row_mass hp h3 W b hb matchSign signs (by decide : 2≤3) (by decide +kernel) (by decide +kernel)
  have d : q≤1+1500*r := by
    have n := nrm_le_of_abs_le μ _ (show 0≤1500*r by positivity) point
    have e := (Cuts.abs_expect_le_nrm μ _).trans n
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,←kf_one_one,←RowsA.mass,mass] at e
    linarith only [(abs_le.mp e).2]
  have left : q*(Thin.left P).weight x=μ.weight x*kone μ K x := by
    rw [Thin.left_weight,mul_sum,kone,mul_sum]
    exact sum_congr rfl fun y _=>by rw [←h];ring
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  by_cases z : μ.weight x=0
  · change μ.weight x≤_;rw [z];exact mul_nonneg (by positivity) ((Thin.left P).nonneg _)
  have low := (abs_le.mp (point x z)).1
  have r0 : 0≤r := by positivity
  have coef : 0≤1+3005*r := by positivity
  have step := mul_le_mul_of_nonneg_left (show 1-1500*r≤kone μ K x by linarith only [low]) coef
  have price : q≤(1+3005*r)*kone μ K x := by
    nlinarith only [d,step,mul_le_mul_of_nonneg_right hr r0]
  have t := mul_le_mul_of_nonneg_left price (μ.nonneg x)
  apply (le_of_mul_le_mul_left (a:=q) _ q0)
  change q*μ.weight x ≤ q*((1+3005*r)*(Thin.left P).weight x)
  nlinarith only [t,congrArg ((1+3005*r)*·) left]

theorem matching_norm_sq (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (flatRef hp h3 W b hb) f ^2 ≤ (1+3005*(√(p:ℝ))⁻¹)*nrm (Thin.left P) f ^2 := by
  let μ := flatRef hp h3 W b hb
  let ν := Thin.left P
  have h := sum_le_sum (s:=univ) (fun x _=>mul_le_mul_of_nonneg_right (matching_weight_precise hp h3 W b hb P H x) (sq_nonneg (f x)))
  simp_rw [mul_assoc] at h
  rw [←mul_sum] at h
  have t (ρ : FiniteLaw (Flat p)) : nrm ρ f ^2=∑ x,ρ.weight x*f x^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  rw [←t μ,←t ν] at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
