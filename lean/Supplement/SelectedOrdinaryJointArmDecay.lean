module

public import Supplement.SelectedOrdinaryBaseArms
public import Supplement.SelectedOrdinaryJointCellMoment
public import Supplement.SelectedOrdinaryJointScalar

/-! Quadratic synthesis on the union of the six physical cells. Larger arms
retain their previously proved global bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev wa (s : Finset I) : ℝ := c*(arm s:ℝ)
theorem wa_pos (s : Finset I) : 0<wa s := by unfold wa arm c;split <;> norm_num

theorem quadratic_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (s : Finset I) (two : s.card=2)
    (h : ZMod p→ℝ) (supp : ∀t,t∉Mask.region b→h t=0) :
    let ν := Base.sites hp W hb
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h)≤wa s^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h := by
  classical
  intro ν
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp two
  let Ω := Mask.region b
  let g := fun t v=>gam (ν i) t v*gam (ν j) t v
  let N := fun (t v : ZMod p)=>if t∈Ω then (if v∈Ω then |g t v| else 0) else 0
  let c : ℝ := 9
  have nn (t v : ZMod p) : 0≤N t v := by dsimp only [N];split <;> first | exact le_rfl | split <;> positivity
  have row (t : ZMod p) : ∑v,N t v≤c := by
    by_cases ht : t∈Ω
    · simp only [N,ite_eq_left ht,←sum_filter]
      simpa only [filter_mem_eq_inter,univ_inter] using Trace.region_row_base hp h3 W moving hb i j ht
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
  have wt : c≤(wa s)^2 := by norm_num [c,wa,arm,show s.card≤2 from two.le,OrdinaryLayer.c]
  have price := raw.trans (mul_le_mul_of_nonneg_right wt (sum_nonneg (fun t _=>sq_nonneg (h t))))
  have out := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right price pp.le) pp.le
  have mon (t v : ZMod p) : (∏l∈s,gam (ν l) t v)=g t v := by
    rw [e,Finset.prod_pair ij]
  rw [wOp_gram]
  simp only [FiniteLaw.expect_uniform,ZMod.card,ip,mon,←pow_two,←Finset.sum_div]
  change (∑t,∑v,z t v)/(p:ℝ)/p≤(wa s)^2*(p:ℝ)⁻¹*((∑t,h t^2)/p)
  exact out.trans_eq (by ring)

theorem quadratic (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (s : Finset I) (two : s.card=2)
    (h : ZMod p→ℝ) (supp : ∀t,t∉Mask.region b→h t=0) :
    let ν := sites hp W hb
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h)≤wa s^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h := by

  exact quadratic_base (small hp) h3 W moving hb s two h supp

theorem arm_bound_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (s : Finset I) (hs : s∈J)
    (h : ZMod p→ℝ) (supp : ∀t,t∉Mask.region b→h t=0) :
    let ν := Base.sites hp W hb
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h)≤wa s^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h := by
  by_cases two : s.card=2
  · exact quadratic_base hp h3 W moving hb s two h supp
  have gt : ¬s.card≤2 := by have h2:=mem_sets2.mp hs;omega
  simpa only [wa,arm,OrdinaryLayer.wa,OrdinaryLayer.arm,gt,ite_false] using Base.arm_energy hp h3 W hb s hs h

theorem arm_bound (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (s : Finset I) (hs : s∈J)
    (h : ZMod p→ℝ) (supp : ∀t,t∉Mask.region b→h t=0) :
    let ν := sites hp W hb
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h)≤wa s^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) h h := by

  exact arm_bound_base (small hp) h3 W moving hb s hs h supp

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
