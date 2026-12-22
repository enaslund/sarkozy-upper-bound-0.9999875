module

public import Supplement.SelectedReservedLowMaskedFrame
public import Supplement.SelectedReservedLowMaskMoment

/-! Schur's test on the actual support of each weighted arm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
open LayerCycles (Y)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    (b : Y p) (hb : Function.Injective (unc b))

include moving in
theorem quadratic_arm (d : Bool) (s : J) (two : s.val.card=2) (h : ZMod p→ℝ)
    (supp : ∀t,t∉region (coord hp h3 W b hb) d s → h t=0) :
    let ν := coord hp h3 W b hb
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h) ≤
      densityCap*(√(p:ℝ))⁻¹^2*setWeight s^2*ip (FiniteLaw.uniform (ZMod p)) h h := by
  classical
  intro ν
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp two
  let Ω := region ν d s
  let g := fun t v=>gam (ν i) t v*gam (ν j) t v
  let N := fun (t v : ZMod p)=>if t∈Ω then (if v∈Ω then |g t v| else 0) else 0
  let c : ℝ := 2514/1000
  have nn (t v : ZMod p) : 0≤N t v := by dsimp only [N];split <;> first | exact le_rfl | split <;> positivity
  have row (t : ZMod p) : ∑v,N t v≤c := by
    by_cases ht : t∈Ω
    · simp only [N,ite_eq_left ht,←sum_filter]
      simpa only [filter_mem_eq_inter,univ_inter] using region_row hp h3 W moving b hb i j d s t ht
    · simp only [N,ite_eq_right ht,sum_const_zero];norm_num [c]
  have sym (t v : ZMod p) : N t v=N v t := by
    have eq : g t v=g v t := by dsimp only [g];rw [gam_comm _ t v,gam_comm (ν j) t v]
    by_cases x : t∈Ω <;> by_cases y : v∈Ω <;> simp [N,x,y,eq]
  have col (v : ZMod p) : ∑t,N t v≤c := (sum_congr rfl (fun t _=>sym t v)).trans_le (row v)
  let z := fun t v=>h t*h v*g t v
  have point (t v : ZMod p) : |z t v|≤N t v * |h t| * |h v| := by
    by_cases ht : t∈Ω <;> by_cases hv : v∈Ω
    · simp only [z,N,ite_eq_left ht,ite_eq_left hv,abs_mul];exact le_of_eq (by ring)
    · simp [z,N,ht,hv,supp v hv]
    · simp [z,N,ht,supp t ht]
    · simp [z,N,ht,supp t ht]
  have q := Star.matrix_norms_schur (R:=univ) (C:=univ) z N (fun t=>|h t|) (fun t=>|h t|) nn point
    (show 0≤c by norm_num [c]) (show 0≤c by norm_num [c]) (fun t _=>row t) (fun v _=>col v)
  rw [Real.sqrt_mul_self (show 0≤c by norm_num [c])] at q
  simp only [Influence.vnorm,sq_abs] at q
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg (fun t _=>sq_nonneg (h t)))] at q
  have raw : (∑t,∑v,z t v)≤c*(∑t,h t^2) := (le_abs_self _).trans q
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have inv : (√(p:ℝ))⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have wt : c≤densityCap*setWeight s^2 := by norm_num [c,densityCap,setWeight,two,w2]
  have price := raw.trans (mul_le_mul_of_nonneg_right wt (sum_nonneg (fun t _=>sq_nonneg (h t))))
  have out := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right price pp.le) pp.le
  have mon (t v : ZMod p) : (∏l∈s.val,gam (ν l) t v)=g t v := by
    rw [e,Finset.prod_pair ij]
  rw [wOp_gram]
  simp only [FiniteLaw.expect_uniform,ZMod.card,ip,mon,inv,←pow_two,←Finset.sum_div]
  change (∑t,∑v,z t v)/(p:ℝ)/p≤densityCap*(p:ℝ)⁻¹*setWeight s^2*((∑t,h t^2)/p)
  exact out.trans_eq (by ring)

include moving in
theorem raw_verified (lo : 183618441838592≤p) : RawBound (coord hp h3 W b hb) := by
  classical
  let ν := coord hp h3 W b hb
  intro d s h supp
  by_cases two : s.val.card=2
  · exact quadratic_arm hp h3 W moving b hb d s two h supp
  by_cases three : s.val.card=3
  · have full : ∀t,t∉cellUnion ν → h t=0 := fun t ht=>supp t fun hr=>ht (region_subset ν _ _ hr)
    have ds := pinned_density hp ((by decide : 120000000000000≤183618441838592).trans lo) h3 W b hb
    have v := low_arm_bound lo ν ds (sharp_covariance hp h3 W b hb) s h full
    simpa only [setWeight,Certificate.setWeight,ite_eq_left three] using v
  · have size := mem_sets2.mp s.property
    have high := sites_high d s.val (by omega)
    have empty : region ν d s=∅ := by simp [region,high]
    have z : h=fun _=>0 := funext fun t=>supp t (by rw [show region (coord hp h3 W b hb) d s=∅ from empty];simp)
    rw [z]
    simp [wOp,ip,FiniteLaw.expect]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
