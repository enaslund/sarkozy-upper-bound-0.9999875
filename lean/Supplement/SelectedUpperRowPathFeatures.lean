module

public import Supplement.SelectedUpperRowPathMatrices

/-! The point and arm feature lengths associated with the two sign matrices. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

theorem cap_pos (i : Fin 3) : (0:ℝ)<(cap i:ℝ) := by
  unfold cap; split <;> norm_num
theorem arm_pos : (0:ℝ)<(armCap:ℝ) := by norm_num [armCap]

noncomputable def values (ν : Fin 3→FiniteLaw (ZMod p)) (f : Y p→ℝ) : Key→ℝ
  | .inl i => nrm (unitLaw p) (featU ν ((cap i:ℝ)^2) f i)
  | .inr T => nrm (unitLaw p) (featW ν ((armCap:ℝ)^2) f T.val)

theorem unit_length (ν : Fin 3→FiniteLaw (ZMod p)) (f : Y p→ℝ) (i : Fin 3) :
    nrm (unitLaw p) (featU ν 1 f i)=(cap i:ℝ)*values ν f (.inl i) := by
  change _=(cap i:ℝ)*nrm (unitLaw p) (featU ν ((cap i:ℝ)^2) f i)
  nth_rw 1 [←abs_of_pos (cap_pos i)]
  rw [←FiveType.nrm_smul]
  congr 1; funext a
  simp only [featU,Real.sqrt_one,inv_one,one_mul,Real.sqrt_sq (cap_pos i).le]
  field_simp [(cap_pos i).ne']

theorem arm_length (ν : Fin 3→FiniteLaw (ZMod p)) (f : Y p→ℝ) (T : Arm) :
    nrm (unitLaw p) (featW ν 1 f T.val)=(armCap:ℝ)*values ν f (.inr T) := by
  change _=(armCap:ℝ)*nrm (unitLaw p) (featW ν ((armCap:ℝ)^2) f T.val)
  nth_rw 1 [←abs_of_pos arm_pos]
  rw [←FiveType.nrm_smul]
  congr 1; funext a
  simp only [featW,Real.sqrt_one,one_mul,Real.sqrt_sq arm_pos.le,mul_inv]
  field_simp [arm_pos.ne']

theorem length_nonneg (ν : Fin 3→FiniteLaw (ZMod p)) (f : Y p→ℝ) (v : Key) : 0≤values ν f v := by
  cases v <;> exact Real.sqrt_nonneg _

theorem energy (h3 : p%4=3) (ν : Fin 3→FiniteLaw (ZMod p))
    (hd : ∀ i t,(ν i).weight t≤(cap i:ℝ)^2/(p:ℝ)) (f : Y p→ℝ) (hf : (blockLaw ν).expect f=0) :
    (∑ v,values ν f v^2)≤nrm (blockLaw ν) f^2 := by
  have hmax (i : Fin 3) : (cap i:ℝ)≤(armCap:ℝ) := by unfold cap armCap; split <;> norm_num
  have h := PathFrame.coefficients h3 ν (sq_pos_of_pos arm_pos) (fun i=>(cap i:ℝ)^2)
    (fun i=>sq_pos_of_pos (cap_pos i)) hd
    (fun i t=>(hd i t).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (cap_pos i).le (hmax i) 2) (Nat.cast_nonneg _)))
    (sets2 (Fin 3)) (fun _ h=>mem_sets2.mp h) hf
  rw [Fintype.sum_sum_type]
  change (∑ i,nrm (unitLaw p) (featU ν ((cap i:ℝ)^2) f i)^2)+
    (∑ T : Arm,nrm (unitLaw p) (featW ν ((armCap:ℝ)^2) f T.val)^2)≤_
  simp only [StarOps.nrm_sq_eq_ip]
  rw [←sum_attach (sets2 (Fin 3)) (fun T=>ip (unitLaw p) (featW ν ((armCap:ℝ)^2) f T)
    (featW ν ((armCap:ℝ)^2) f T))] at h
  exact h

theorem pure_scalar (h3 : p%4=3) (ν : Fin 3→FiniteLaw (ZMod p)) (s : Bool)
    (f g : Y p→ℝ) (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) :
    let D := fun i j => (sign s i j:ℝ)
    let T := sets2 (Fin 3)
    |bform ν ν (pureKernel ν ν D T (rowParityCoef (p:=p) D) T (coefB D)) f g| ≤
      (√(p:ℝ))⁻¹*scalar s (values ν f) (values ν g) := by
  intro D T
  rw [pure_block_identity ν ν D T (rowParityCoef (p:=p) D) T (coefB D) (by norm_num : (0:ℝ)<1) f g hf hg,
    one_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let a := values ν f
  let b := values ν g
  let u := featU ν 1 f
  let v := featU ν 1 g
  let l := featW ν 1 f
  let r := featW ν 1 g
  let dot := fun i j => a i*((lift s i j:ℝ)*b j)
  have point1 (i j : Fin 3) :
      |D i j*ip (unitLaw p) (u i) (paley p (v j))|≤dot (.inl i) (.inl j) := by
    rw [abs_mul]
    have h := (abs_ip_le (unitLaw p) (u i) _).trans (mul_le_mul_of_nonneg_left
      (StarOps.nrm_paley_le_odd (by omega : p≠2) (v j)) (FiveType.nrm_nonneg _ _))
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,entryCoeff,scale,Sum.elim_inl,D,u,v]
    rw [unit_length,unit_length]
    push_cast; ring
  have point2 (i : Fin 3) (j : Arm) :
      |rowParityCoef (p:=p) D i j.val*ip (unitLaw p) (u i) (r j.val)|≤dot (.inl i) (.inr j) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_ip_le (unitLaw p) _ _) (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,entryCoeff,scale,Sum.elim_inl,Sum.elim_inr,D,u,r]
    rw [unit_length,arm_length ν g j]
    simp only [rowParityCoef,abs_mul,abs_pow,chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one,
      abs_neg,abs_one,one_pow,one_mul]
    push_cast; ring
  have point3 (i : Arm) (j : Fin 3) :
      |coefB D j i.val*ip (unitLaw p) (l i.val) (v j)|≤dot (.inr i) (.inl j) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_ip_le (unitLaw p) _ _) (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,entryCoeff,scale,Sum.elim_inl,Sum.elim_inr,D,l,v]
    rw [unit_length,arm_length ν f i]
    simp only [coefB]; push_cast; ring
  have sum_bound {I J : Type} [Fintype I] [Fintype J] (K U : I→J→ℝ) (h : ∀ i j,|K i j|≤U i j) :
      |∑ i,∑ j,K i j|≤∑ i,∑ j,U i j :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>(abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _=>h i j))
  have h1 := sum_bound _ _ point1
  have h2 := sum_bound _ _ point2
  have h3' := sum_bound _ _ point3
  rw [Finset.sum_comm (f:=fun (i:Arm) (j:Fin 3)=>coefB D j i.val*ip (unitLaw p) (l i.val) (v j))] at h3'
  unfold mForm
  have arms (v : Finset (Fin 3)→ℝ) : ∑ t∈T,v t = ∑ t : Arm,v t.val := by rw [←sum_attach T v]; rfl
  simp_rw [arms]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add h1 h2) h3').trans
  rw [scalar]
  simp only [Fintype.sum_sum_type,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  dsimp only [dot,a,b]
  have z (i j : Arm) : (lift s (.inr i) (.inr j):ℝ)=0 := by simp [lift,entryCoeff]
  simp only [z,zero_mul,mul_zero,sum_const_zero,add_zero]
  apply le_of_eq; ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
