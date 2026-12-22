module

public import Supplement.SelectedUpperRowLayerFoldPairGraph
public import Supplement.SelectedUpperRowLayerFoldNormalized

/-! The folded covariance is normalized with its own conditional mass.
The norms on both sides use the matching pair's actual left marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
open ReservedFold (cov)
variable {p : ℕ} [Fact p.Prime]

open Classical in
def FlatPair (P : FiniteLaw (Flat p × Flat p)) (b : Y p) (s : Exterior.Sign) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ x y,P.weight (x,y)=if Pair b s x y then c else 0

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

theorem scaled (s : Exterior.Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (P : FiniteLaw (Flat p × Flat p)) (H : FlatPair P b s) :
    let μ := flatRef hp h3 W b hb
    let K := Coll.rawKer (F:=ZMod p) s
    ∃ q : ℝ, 0<q ∧ ∀ x y, μ.weight x*μ.weight y*K x y=q*P.weight (x,y) := by
  classical
  intro μ K
  obtain ⟨c,c0,wt⟩ := H
  have A0 : 0<((S b).card:ℝ) := by
    by_contra n
    have A : S b=∅ := card_eq_zero.mp (by exact_mod_cast (le_antisymm (not_lt.mp n) (Nat.cast_nonneg _)))
    have zero (x : Flat p) : μ.weight x=0 := by rw [flat_weight hp h3 W b hb]; change (if x∈S b then _ else 0)=_;simp [A]
    have := μ.total
    simp [zero] at this
  refine ⟨((S b).card:ℝ)⁻¹^2*2^(Coll.pairSet s).card/c,by positivity,?_⟩
  intro x y
  rw [wt,flat_weight hp h3 W b hb,flat_weight hp h3 W b hb]
  change (if x∈S b then _ else 0)*(if y∈S b then _ else 0)*Coll.rawKer s x y=_*_
  rw [Coll.rawKer_indicator s hs]
  by_cases a : x∈S b <;> by_cases d : y∈S b <;> by_cases t : Coll.Compatible s x y <;>
    simp [a,d,t,Pair,c0.ne',pow_two]

theorem expectation {μ : FiniteLaw (Flat p)} {K : Flat p→Flat p→ℝ} {q : ℝ}
    {P : FiniteLaw (Flat p × Flat p)} (q0 : 0<q)
    (h : ∀x y,μ.weight x*μ.weight y*K x y=q*P.weight (x,y)) :
    RowsA.mass μ K=q ∧ ∀ f g,kf μ K f g/RowsA.mass μ K=P.expect (fun z=>f z.1*g z.2) := by
  have form (f g : Flat p→ℝ) : kf μ K f g=q*P.expect (fun z=>f z.1*g z.2) := by
    unfold kf FiniteLaw.expect
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    calc
      _ = (μ.weight x*μ.weight y*K x y)*(f x*g y) := by ring
      _ = _ := by rw [h]; ring
  have mass : RowsA.mass μ K=q := by
    simpa only [RowsA.mass,FiniteLaw.expect_const,mul_one] using form (fun _=>1) (fun _=>1)
  exact ⟨mass,fun f g=>by rw [form,mass,mul_div_cancel_left₀ _ q0.ne']⟩

theorem fold_covariance (h4 : Sarkozy.Extraction.FourCycleBound p) (P : FiniteLaw (Flat p×Flat p))
    (H : FlatPair P b sign) (f g : Flat p→ℝ) :
    |cov P f g|≤(83/5*(√(p:ℝ))⁻¹)*nrm (flatRef hp h3 W b hb) f*nrm (flatRef hp h3 W b hb) g := by
  let μ := flatRef hp h3 W b hb
  let K := Coll.rawKer (F:=ZMod p) sign
  obtain ⟨q,q0,h⟩ := scaled hp h3 W b hb sign (by decide +kernel) P H
  obtain ⟨_,eq⟩ := expectation q0 h
  have form := normalized hp h3 W b hb h4 f g
  change |kf μ (RowsA.chartKernel μ K) f g|≤_ at form
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at form
  simpa only [ReservedFold.cov,mul_one,one_mul] using form

private theorem matching_weight (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (x : Flat p) :
    (flatRef hp h3 W b hb).weight x ≤ (1001/1000)*(Thin.left P).weight x := by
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
  · change μ.weight x≤_;rw [z];exact mul_nonneg (by norm_num) ((Thin.left P).nonneg _)
  have low := (abs_le.mp (point x z)).1
  have price : q ≤ (1001/1000)*kone μ K x := by linarith only [d,low,hr]
  have t := mul_le_mul_of_nonneg_left price (μ.nonneg x)
  apply (le_of_mul_le_mul_left (a:=q) _ q0)
  linarith only [t,congrArg ((1001/1000:ℝ)*·) left]

theorem matching_norm (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (flatRef hp h3 W b hb) f ≤ (1001/1000)*nrm (Thin.left P) f := by
  let μ := flatRef hp h3 W b hb
  let ν := Thin.left P
  have h := sum_le_sum (s:=univ) (fun x _=>mul_le_mul_of_nonneg_right (matching_weight hp h3 W b hb P H x) (sq_nonneg (f x)))
  simp_rw [mul_assoc] at h
  rw [←mul_sum] at h
  have t (ρ : FiniteLaw (Flat p)) : nrm ρ f ^2=∑ x,ρ.weight x*f x^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  rw [←t μ,←t ν] at h
  have z := sq_nonneg (nrm ν f)
  have y := FiveType.nrm_nonneg ν f
  nlinarith only [h,z,y,FiveType.nrm_nonneg μ f]

include hp h3 W hb in
theorem pair_form (h4 : Sarkozy.Extraction.FourCycleBound p) (E F : FiniteLaw (Flat p×Flat p))
    (hE : FlatPair E b matchSign) (hF : FlatPair F b sign) (f g : Flat p→ℝ) :
    |cov F f g| ≤ (167/10*(√(p:ℝ))⁻¹)*nrm (Thin.left E) f*nrm (Thin.left E) g := by
  apply (fold_covariance hp h3 W b hb h4 F hF f g).trans
  have H := mul_le_mul (mul_le_mul_of_nonneg_left (matching_norm hp h3 W b hb E hE f)
    (show 0≤83/5*(√(p:ℝ))⁻¹ by positivity)) (matching_norm hp h3 W b hb E hE g)
      (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _)))
  apply H.trans
  have pos := mul_nonneg (show 0≤(√(p:ℝ))⁻¹ by positivity)
    (mul_nonneg (FiveType.nrm_nonneg (Thin.left E) f) (FiveType.nrm_nonneg (Thin.left E) g))
  linarith only [pos]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
