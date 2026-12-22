module

public import Supplement.SelectedReservedLowSiteTrace

/-! A uniform rational error controls the difference between the centered covariance and its three moving-root traces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y M allowed prev next)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective (unc b))

theorem weight_active (i : I) (t : ZMod p) :
    (coord hp h3 W b hb i).weight t≠0 ↔ t∈allowed b i.1 i.2 := by
  change (if t∈allowed b i.1 i.2 then ((allowed b i.1 i.2).card:ℝ)⁻¹ else 0)≠0 ↔ _
  have n : ((allowed b i.1 i.2).card:ℝ)≠0 := by exact_mod_cast (LayerCycles.allowed_pos hp h3 W b hb i.1 i.2).card_pos.ne'
  split <;> simp_all

theorem outside_of_charged (t : ZMod p) (h : t∈cellUnion (coord hp h3 W b hb)) : t∉M b := by
  obtain ⟨j,hj⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp ((weight_active hp h3 W b hb j t).mp hj)).2.1

theorem mean_charged (i : I) (t : ZMod p) (h : t∈cellUnion (coord hp h3 W b hb)) :
    |mchi (coord hp h3 W b hb i) t|≤10*(√(p:ℝ))⁻¹ := by
  obtain ⟨j,hj⟩ := (mem_filter.mp h).2
  exact coord_mean hp h3 W b hb j.1 i.1 j.2 i.2 t hj

theorem pair_expect (i : I) (t v : ZMod p) :
    (coord hp h3 W b hb i).expect (fun x=>chiR p (t-x)*chiR p (v-x))=
      ((∑x∈allowed b i.1 i.2,ch x t*ch x v:ℤ):ℝ)/(allowed b i.1 i.2).card := by
  rw [PinCoordinate.expect_unifOn];push_cast
  congr 1;apply sum_congr rfl;intro a _
  have rev (z : ZMod p) : chiR p (z-a)= -(ch a z:ℝ) := by
    change (quadraticChar (ZMod p) (z-a):ℝ)= -(quadraticChar (ZMod p) (a-z):ℝ)
    exact_mod_cast ReservedFold.chi_rev h3 a z
  rw [rev,rev];ring

theorem gamma_approx (i : I) (t v : ZMod p) (ht : t∈cellUnion (coord hp h3 W b hb))
    (hv : v∈cellUnion (coord hp h3 W b hb)) (diff : t≠v) :
    let Q := allowed b i.1 i.2
    let α := (p:ℝ)/(4*Q.card)
    |gam (coord hp h3 W b hb i) t v-α*traces (b i.1 (prev i.2)) (b i.1 (next i.2)) t v| ≤ 125/(p:ℝ) := by
  intro Q α
  let F := traces (b i.1 (prev i.2)) (b i.1 (next i.2)) t v
  let A : ℝ := ((∑x∈Q,ch x t*ch x v:ℤ):ℝ)
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have qc : (p:ℝ)/4-7≤(Q.card:ℝ) := (LayerCycles.allowed_card h3 W b hb i.1 i.2).1
  have pos : (0:ℝ)<Q.card := by linarith
  have q := site_trace_error h3 b hb i t v (outside_of_charged hp h3 W b hb t ht) diff
  change |4*A-(p:ℝ)*F|≤24 at q
  have h : |A/Q.card-α*F|≤25/(p:ℝ) := by
    rw [show A/Q.card-α*F=(4*A-(p:ℝ)*F)/(4*Q.card) by dsimp only [α];field_simp,
      abs_div,abs_of_pos (show (0:ℝ)<4*Q.card by positivity)]
    apply (div_le_div_of_nonneg_right q (by positivity)).trans
    rw [div_le_div_iff₀ (by positivity) pp]
    linarith only [qc,big]
  have m := mul_le_mul (mean_charged hp h3 W b hb i t ht) (mean_charged hp h3 W b hb i v hv) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at m
  have inv : (√(p:ℝ))⁻¹*(√(p:ℝ))⁻¹=(p:ℝ)⁻¹ := by rw [←mul_inv,Real.mul_self_sqrt pp.le]
  have bound : |mchi (coord hp h3 W b hb i) t*mchi (coord hp h3 W b hb i) v|≤100/(p:ℝ) :=
    m.trans_eq (by rw [show 10*(√(p:ℝ))⁻¹*(10*(√(p:ℝ))⁻¹)=100*((√(p:ℝ))⁻¹*(√(p:ℝ))⁻¹) by ring,inv];ring)
  rw [gam_center_field,pair_expect]
  change |A/Q.card-_-α*F|≤_
  rw [sub_right_comm]
  apply (abs_sub ..).trans ((add_le_add h bound).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
