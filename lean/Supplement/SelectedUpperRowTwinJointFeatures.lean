module

public import Supplement.SelectedUpperRowTwinJointMatrix
public import Supplement.SelectedUpperRowTwinFoldFeatures

/-! The point and arm feature lengths associated with the two sign matrices. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

open LayerFold (Flat)
open Sarkozy.Labellings Sarkozy.ExtractionK
noncomputable def values (ν : Fin 6→FiniteLaw (ZMod p)) (f : Flat p→ℝ) (v : Key) : ℝ :=
  Fold.c * match v with
  | .inl i => nrm (FiniteLaw.uniform (ZMod p)) (featU ν ((Fold.ws i)^2) f i)
  | .inr T => nrm (FiniteLaw.uniform (ZMod p)) (featW ν ((Fold.wa T.val)^2) f T.val)

theorem unit_length (ν : Fin 6→FiniteLaw (ZMod p)) (f : Flat p→ℝ) (i : Fin 6) :
    nrm (FiniteLaw.uniform (ZMod p)) (featU ν 1 f i)=(Fold.weight i:ℝ)*values ν f (.inl i) := by
  change _=(Fold.weight i:ℝ)*(Fold.c*nrm (FiniteLaw.uniform (ZMod p)) _)
  rw [←mul_assoc,mul_comm (Fold.weight i:ℝ) Fold.c]
  change _=Fold.ws i*nrm (FiniteLaw.uniform (ZMod p)) _
  nth_rw 1 [←abs_of_pos (Fold.ws_pos i)]
  rw [←FiveType.nrm_smul]
  congr 1; funext a
  simp only [featU,Real.sqrt_one,inv_one,one_mul,Real.sqrt_sq (Fold.ws_pos i).le]
  have cancel (a z : ℝ) (nz : a≠0) : z=a*(a⁻¹*z) := by field_simp
  exact cancel _ _ (Fold.ws_pos i).ne'

theorem arm_length (ν : Fin 6→FiniteLaw (ZMod p)) (f : Flat p→ℝ) (T : Arm) :
    nrm (FiniteLaw.uniform (ZMod p)) (featW ν 1 f T.val)=(Fold.arm T.val:ℝ)*values ν f (.inr T) := by
  change _=(Fold.arm T.val:ℝ)*(Fold.c*nrm (FiniteLaw.uniform (ZMod p)) _)
  rw [←mul_assoc,mul_comm (Fold.arm T.val:ℝ) Fold.c]
  change _=Fold.wa T.val*nrm (FiniteLaw.uniform (ZMod p)) _
  nth_rw 1 [←abs_of_pos (Fold.wa_pos T.val)]
  rw [←FiveType.nrm_smul]
  congr 1; funext a
  simp only [featW,Real.sqrt_one,one_mul,Real.sqrt_sq (Fold.wa_pos T.val).le,inv_inv]
  have cancel (a v z : ℝ) (nz : a≠0) : v*z=a*((a*v⁻¹)⁻¹*z) := by
    rw [mul_inv,inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
  exact cancel _ _ _ (Fold.wa_pos T.val).ne'

theorem energy (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (f : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) :
    (∑ v,values (sites hp W hb) f v^2)≤Fold.c^2*nrm (blockLaw (sites hp W hb)) f^2 := by
  let ν := sites hp W hb
  have h := Fold.features (by omega : p≠2) ν (fun i=>(Fold.ws i)^2) (fun S=>(Fold.wa S)^2)
    (fun i=>sq_pos_of_pos (Fold.ws_pos i)) (fun S=>sq_pos_of_pos (Fold.wa_pos S))
    (Fold.site_density hp W hb) Fold.J (fun _ h=>mem_sets2.mp h) (Fold.arm_density hp W hb) hf
  rw [Fintype.sum_sum_type]
  simp only [values,mul_pow,←mul_sum,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [StarOps.nrm_sq_eq_ip]
  rw [←sum_attach Fold.J (fun T=>ip (FiniteLaw.uniform (ZMod p)) (featW ν ((Fold.wa T)^2) f T)
    (featW ν ((Fold.wa T)^2) f T))] at h
  rw [Finset.attach_eq_univ] at h
  simpa only [ν,Fold.ws,Fold.wa,mul_pow] using h

theorem pure_scalar (h3 : p%4=3) (ν : Fin 6→FiniteLaw (ZMod p)) (s : Bool)
    (f g : Flat p→ℝ) (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) :
    let D := fun i j => (matrix s i j:ℝ)
    let T := sets2 (Fin 6)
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
  have point1 (i j : Fin 6) :
      |D i j*ip (FiniteLaw.uniform (ZMod p)) (u i) (paley p (v j))|≤dot (.inl i) (.inl j) := by
    rw [abs_mul]
    have h := (abs_ip_le (FiniteLaw.uniform (ZMod p)) (u i) _).trans (mul_le_mul_of_nonneg_left
      (StarOps.nrm_paley_le_odd (by omega : p≠2) (v j)) (FiveType.nrm_nonneg _ _))
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,coeff,scale,Sum.elim_inl,D,u,v]
    rw [unit_length,unit_length]
    push_cast; ring
  have point2 (i : Fin 6) (j : Arm) :
      |rowParityCoef (p:=p) D i j.val*ip (FiniteLaw.uniform (ZMod p)) (u i) (r j.val)|≤dot (.inl i) (.inr j) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_ip_le (FiniteLaw.uniform (ZMod p)) _ _) (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,coeff,scale,Sum.elim_inl,Sum.elim_inr,D,u,r]
    rw [unit_length,arm_length ν g j]
    simp only [rowParityCoef,abs_mul,abs_pow,chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one,
      abs_neg,abs_one,one_pow,one_mul]
    push_cast; ring
  have point3 (i : Arm) (j : Fin 6) :
      |coefB D j i.val*ip (FiniteLaw.uniform (ZMod p)) (l i.val) (v j)|≤dot (.inr i) (.inl j) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_ip_le (FiniteLaw.uniform (ZMod p)) _ _) (abs_nonneg _)).trans_eq
    dsimp only [dot,a,b,lift,coeff,scale,Sum.elim_inl,Sum.elim_inr,D,l,v]
    rw [unit_length,arm_length ν f i]
    simp only [coefB]; push_cast; ring
  have sum_bound {I J : Type} [Fintype I] [Fintype J] (K U : I→J→ℝ) (h : ∀ i j,|K i j|≤U i j) :
      |∑ i,∑ j,K i j|≤∑ i,∑ j,U i j :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _=>(abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _=>h i j))
  have h1 := sum_bound _ _ point1
  have h2 := sum_bound _ _ point2
  have h3' := sum_bound _ _ point3
  rw [Finset.sum_comm (f:=fun (i:Arm) (j:Fin 6)=>coefB D j i.val*ip (FiniteLaw.uniform (ZMod p)) (l i.val) (v j))] at h3'
  unfold mForm
  have arms (v : Finset (Fin 6)→ℝ) : ∑ t∈T,v t = ∑ t : Arm,v t.val := by rw [←sum_attach T v]; rfl
  simp_rw [arms]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add h1 h2) h3').trans
  rw [scalar]
  simp only [Fintype.sum_sum_type,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  dsimp only [dot,a,b]
  have z (i j : Arm) : (lift s (.inr i) (.inr j):ℝ)=0 := by simp [lift,coeff]
  simp only [z,zero_mul,mul_zero,sum_const_zero,add_zero]
  apply le_of_eq; ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
