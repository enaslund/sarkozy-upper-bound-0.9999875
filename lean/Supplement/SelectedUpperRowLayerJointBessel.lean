module

public import Supplement.SelectedUpperRowLayerJointArms
public import Sarkozy.JointRows.StarOpsBounds

/-! Orthogonality of the Hoeffding supports turns individual arm estimates
into the full norm bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open scoped BigOperators

theorem bessel {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] (μ : FiniteLaw Ω)
    (F : ι→Ω→ℝ) (f : Ω→ℝ) (z : ι→ℝ) (orth : ∀i j,i≠j → ip μ (F i) (F j)=0)
    (adj : ∀i,ip μ (F i) f=z i) (norm : ∀i,ip μ (F i) (F i)≤z i) :
    (∑i,z i) ≤ ip μ f f := by
  let v := fun x=>∑i,F i x
  have sum1 : ip μ v f=∑i,z i := by
    simp only [ip,v,sum_mul,expect_finset_sum] at adj ⊢
    exact sum_congr rfl fun i _=>adj i
  have vv : ip μ v v≤∑i,z i := by
    rw [show ip μ v v=_ from ip_sum_sum μ univ F univ F]
    rw [sum_sum_diag _ _ (fun i _ j _ n=>orth i j n)]
    exact sum_le_sum fun i _=>norm i
  have n : 0≤μ.expect (fun x=>(f x-v x)^2) := μ.expect_nonneg fun x=>sq_nonneg _
  have eq : μ.expect (fun x=>(f x-v x)^2) = ip μ f f-2*ip μ v f+ip μ v v := by
    unfold ip
    rw [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_sub,←FiniteLaw.expect_add]
    exact μ.expect_congr fun x=>by ring
  linarith only [n,eq,vv,sum1]

variable {p : ℕ} [Fact p.Prime]
noncomputable def cellUnion (ν : I→FiniteLaw (ZMod p)) : Finset (ZMod p) := by
  classical
  exact univ.filter fun t=>∃i,(ν i).weight t≠0

def CovarianceBound (ν : I→FiniteLaw (ZMod p)) (c : ℝ) : Prop :=
  ∀ (i : I) (t : ZMod p),t∈cellUnion ν → ∀ v ∈ cellUnion ν,t≠v → |gam (ν i) t v|≤c

theorem raw_arm_bound (hp : 10^24≤p) (ν : I→FiniteLaw (ZMod p)) (ds : ∀ i t,(ν i).weight t≤densityCap/p)
    (covariance : CovarianceBound ν (30*(√(p:ℝ))⁻¹)) (s : J) (h : ZMod p→ℝ)
    (supp : ∀t,t∉cellUnion ν → h t=0) :
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h) ≤
      densityCap*(√(p:ℝ))⁻¹^2*setWeight s^2*ip (FiniteLaw.uniform (ZMod p)) h h := by
  have hs := mem_sets2.mp s.property
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sq : (√(p:ℝ))⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt hp0.le]
  by_cases three : s.val.card=3
  · let r := (√(p:ℝ))⁻¹
    have hi : (10:ℝ)^24≤p := by exact_mod_cast hp
    have hsqrt : 1000000000000≤√(p:ℝ) := (Real.le_sqrt (by norm_num) hp0.le).mpr (by norm_num at hi ⊢;exact hi)
    have hr : 0≤r := by positivity
    have rs : r≤1/1000000000000 := by dsimp only [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) hsqrt
    have bound := wOp_decay ν s (cellUnion ν) (show 0≤30*r by positivity) (fun i _=>covariance i) h supp
    rw [three,←sq] at bound
    apply bound.trans
    apply mul_le_mul_of_nonneg_right _ (FiniteLaw.expect_nonneg _ (fun a=>mul_self_nonneg (h a)))
    change r^2+(30*r)^3≤densityCap*r^2*setWeight s^2
    rw [setWeight,ite_eq_left three]
    norm_num only [w,densityCap,Rat.cast_div,Rat.cast_ofNat] 
    have x := mul_le_mul_of_nonneg_right rs (sq_nonneg r)
    nlinarith only [x,sq_nonneg r]
  · rw [setWeight,ite_eq_right three,one_pow,mul_one,sq]
    exact wOp_norm_le_odd (by omega) ν s (card_pos.mp (by omega)) (fun i _=>ds i) h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
