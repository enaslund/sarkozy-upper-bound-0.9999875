module

public import Supplement.SelectedUpperRowLayerJointDoubleCharacter
public import Supplement.SelectedUpperRowLayerJointBessel

/-! The required off-diagonal covariance from four pinned Weil counts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y M Site edge prev next allowed)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem site_pair_sum (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective (unc b))
    (i : I) (u v : ZMod p) (hu : u∉M b) (hv : v∉M b) (diff : u≠v) :
    4*|((∑x∈allowed b i.1 i.2,ch x u*ch x v:ℤ):ℝ)|≤10*√(p:ℝ)+31 := by
  let a := b i.1 (prev i.2)
  let d := b i.1 (next i.2)
  have ha : a∈M b := mem_image_of_mem _ (mem_univ (i.1,prev i.2))
  have hd : d∈M b := mem_image_of_mem _ (mem_univ (i.1,next i.2))
  have ad : a≠d := fun e=>(by decide : ∀j : Fin 3,prev j≠next j) i.2 (congrArg Prod.snd (@hb (i.1,prev i.2) (i.1,next i.2) e))
  have ua : u≠a := fun e=>hu (e ▸ ha)
  have ud : u≠d := fun e=>hu (e ▸ hd)
  have va : v≠a := fun e=>hv (e ▸ ha)
  have vd : v≠d := fun e=>hv (e ▸ hd)
  let roots : Fin 4→ZMod p := ![a,d,u,v]
  have inj : Function.Injective roots := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [roots]
  let z := fun x=>(1+ch x a)*(1-ch x d)*ch x u*ch x v
  have soft := double_soft W roots inj
  change |((∑x,z x:ℤ):ℝ)|≤10*√(p:ℝ)+7 at soft
  have bind (x : ZMod p) (hx : x∉M b) : z x=if x∈allowed b i.1 i.2 then 4*(ch x u*ch x v) else 0 := by
    have qa : ch x a=1 ∨ ch x a= -1 := (quadraticChar_isQuadratic (ZMod p) (x-a)).resolve_left
      (fun e=>hx (((sub_eq_zero.mp (quadraticChar_eq_zero_iff.mp e))) ▸ ha))
    have qd : ch x d=1 ∨ ch x d= -1 := (quadraticChar_isQuadratic (ZMod p) (x-d)).resolve_left
      (fun e=>hx (((sub_eq_zero.mp (quadraticChar_eq_zero_iff.mp e))) ▸ hd))
    have eq : x∈allowed b i.1 i.2 ↔ ch x a=1 ∧ ch x d= -1 := by
      simp only [allowed,mem_filter,mem_univ,true_and,Site,hx,not_false_eq_true,edge]
      have rev := ReservedFold.chi_rev h3 x d
      change _ ∧ quadraticChar (ZMod p) (d-x)=1 ↔ _ ∧ ch x d= -1
      change quadraticChar (ZMod p) (d-x)= -ch x d at rev
      rw [rev]
      change ch x a=1 ∧ -ch x d=1 ↔ ch x a=1 ∧ ch x d= -1
      omega
    dsimp only [z]
    rcases qa with qa|qa <;> rcases qd with qd|qd <;> simp [eq,qa,qd]
    ring
  have Aout : ∀ x∈M b,x∉allowed b i.1 i.2 := fun x hx h=>(mem_filter.mp h).2.1 hx
  have split : (4*(∑x∈allowed b i.1 i.2,ch x u*ch x v):ℤ) =
      (∑x,z x)-(∑x∈M b,z x) := by
    have ss := sum_sdiff (subset_univ (M b)) (f:=z)
    have part : ∑x∈univ\M b,z x = ∑x∈allowed b i.1 i.2,4*(ch x u*ch x v) := by
      have incl : allowed b i.1 i.2⊆univ\M b := fun x h=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
      calc
        _ = ∑x∈univ\M b,if x∈allowed b i.1 i.2 then 4*(ch x u*ch x v) else 0 :=
          sum_congr rfl fun x h=>bind x (mem_sdiff.mp h).2
        _ = ∑x∈allowed b i.1 i.2,if x∈allowed b i.1 i.2 then 4*(ch x u*ch x v) else 0 :=
          (sum_subset incl (fun x _ hx=>ite_eq_right hx)).symm
        _ = _ := sum_congr rfl fun x h=>ite_eq_left h
    rw [mul_sum,←part]
    omega
  have small (x v : ZMod p) : |ch x v|≤1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (x-v) with q|q|q <;> simp [ch,q]
  have zsmall (x : ZMod p) : |z x|≤4 := by
    rw [show |z x|= |1+ch x a| * |1-ch x d| * |ch x u| * |ch x v| by simp [z,abs_mul]]
    have m : |1+ch x a|≤2 := (abs_add_le ..).trans (by rw [abs_one];have := small x a;omega)
    have n : |1-ch x d|≤2 := (abs_sub ..).trans (by rw [abs_one];have := small x d;omega)
    have t := mul_le_mul (mul_le_mul (mul_le_mul m n (abs_nonneg _) (by decide)) (small x u) (abs_nonneg _) (by decide))
      (small x v) (abs_nonneg _) (by decide)
    exact t
  have mc : (M b).card≤6 := middle_card b
  have err : |(∑x∈M b,z x:ℤ)|≤24 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s:=M b) (fun x _=>zsmall x)).trans
    rw [sum_const,nsmul_eq_mul]
    omega
  have realer : |((∑x∈M b,z x:ℤ):ℝ)|≤24 := by exact_mod_cast err
  have sr : 4*((∑x∈allowed b i.1 i.2,ch x u*ch x v:ℤ):ℝ) =
      ((∑x,z x:ℤ):ℝ)-((∑x∈M b,z x:ℤ):ℝ) := by exact_mod_cast split
  have t := (abs_sub ((∑x,z x:ℤ):ℝ) ((∑x∈M b,z x:ℤ):ℝ)).trans (add_le_add soft realer)
  rw [←sr,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at t
  linarith only [t]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
