module

public import Supplement.SelectedOrdinaryLayerBaseCounts
public import Supplement.SelectedUpperRowOrdinaryLayerChange

/-! Density transfer from the strict pinned law to the true two-layer matching marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK
open PinnedSites (expectation)
variable {p : ℕ} [Fact p.Prime]



variable (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)

theorem scaled (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (P : FiniteLaw (Flat p × Flat p)) (H : FlatPair P b s) :
    let μ := law hp W hb
    let K := Coll.rawKer (F:=ZMod p) s
    ∃ q : ℝ, 0<q ∧ ∀ x y, μ.weight x*μ.weight y*K x y=q*P.weight (x,y) := by
  classical
  intro μ K
  obtain ⟨c,c0,wt⟩ := H
  have A0 : 0<((S b).card:ℝ) := by exact_mod_cast (strict_pos hp W hb).card_pos
  refine ⟨((S b).card:ℝ)⁻¹^2*2^(Coll.pairSet s).card/c,by positivity,?_⟩
  intro x y
  rw [wt]
  change (if x∈S b then _ else 0)*(if y∈S b then _ else 0)*Coll.rawKer s x y=_*_
  rw [Coll.rawKer_indicator s hs]
  by_cases a : x∈S b <;> by_cases d : y∈S b <;> by_cases t : Coll.Compatible s x y <;>
    simp [a,d,t,Pair,c0.ne',pow_two]

private theorem matching_weight_of_ratio (d a : ℝ) (hd : 0≤d) (ha : 1≤a)
    (point : ∀ x∈S b,|kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤d)
    (gate : 1+d≤a*(1-d)) (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (x : Flat p) :
    (law hp W hb).weight x ≤ a*(Thin.left P).weight x := by
  let μ := law hp W hb
  let K := Coll.rawKer (F:=ZMod p) matchSign
  have signs : ∀i j,matchSign i j=0 ∨ matchSign i j=1 ∨ matchSign i j= -1 := OrdinaryLayer.signs false
  obtain ⟨q,q0,h⟩ := scaled hp W hb matchSign signs P H
  have mass := (expectation q0 h).1
  change RowsA.mass μ K=q at mass
  have dev : ∀ x,μ.weight x≠0 → |kone μ K x-1|≤d :=
    fun x hx=>point x (by by_contra e; exact hx (ite_eq_right e))
  have hi : q≤1+d := by
    have n := nrm_le_of_abs_le μ _ hd dev
    have e := (Cuts.abs_expect_le_nrm μ _).trans n
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,←kf_one_one,←RowsA.mass,mass] at e
    linarith only [(abs_le.mp e).2]
  have left : q*(Thin.left P).weight x=μ.weight x*kone μ K x := by
    rw [Thin.left_weight,mul_sum,kone,mul_sum]
    exact sum_congr rfl fun y _=>by rw [←h];ring
  by_cases z : μ.weight x=0
  · change μ.weight x≤_;rw [z];exact mul_nonneg (by linarith) ((Thin.left P).nonneg _)
  have low := (abs_le.mp (dev x z)).1
  have price : q ≤ a*kone μ K x := hi.trans (gate.trans (mul_le_mul_of_nonneg_left (by linarith only [low]) (by linarith)))
  have t := mul_le_mul_of_nonneg_left price (μ.nonneg x)
  apply (le_of_mul_le_mul_left (a:=q) _ q0)
  linarith only [t,congrArg (a*·) left]

theorem matching_norm_of_ratio (d a : ℝ) (hd : 0≤d) (ha : 1≤a)
    (point : ∀ x∈S b,|kone (law hp W hb) (Coll.rawKer matchSign) x-1|≤d)
    (gate : 1+d≤a*(1-d)) (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (law hp W hb) f ≤ a*nrm (Thin.left P) f := by
  let μ := law hp W hb
  let ν := Thin.left P
  have h := sum_le_sum (s:=univ) (fun x _=>mul_le_mul_of_nonneg_right (matching_weight_of_ratio hp W hb d a hd ha point gate P H x) (sq_nonneg (f x)))
  simp_rw [mul_assoc] at h
  rw [←mul_sum] at h
  have t (ρ : FiniteLaw (Flat p)) : nrm ρ f ^2=∑ x,ρ.weight x*f x^2 := by
    rw [←ip_self_eq];simp only [ip,FiniteLaw.expect];ring_nf
  rw [←t μ,←t ν] at h
  have aa : a≤a^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤a)]
  apply (sq_le_sq₀ (FiveType.nrm_nonneg μ f) (mul_nonneg (by linarith) (FiveType.nrm_nonneg ν f))).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right aa (sq_nonneg _))

theorem point {x : Flat p} (hx : x∈S b) (s : Bool) :
    |kone (law hp W hb) (Coll.rawKer (matrix s)) x-1|≤100000*(√(p:ℝ))⁻¹ := by
  apply point_of_degrees hp W hb hx (matrix s) (signs s)
  · intro j;rw [degrees];cases s <;> decide
  · cases s <;> decide +kernel

theorem matching_norm (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b matchSign) (f : Flat p→ℝ) :
    nrm (law hp W hb) f ≤ (103/100)*nrm (Thin.left P) f := by
  apply matching_norm_of_ratio hp W hb (100000*(√(p:ℝ))⁻¹) _ (by positivity) (by norm_num)
    (fun _ hx=>point hp W hb hx false) _ P H f
  linarith only [rate hp]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
