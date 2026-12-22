module

public import Supplement.SelectedUpperRowOrdinaryLayerCharacters
public import Sarkozy.SecondOrder.Conditional

/-! A quadratic correlation in a four-pin cell expands into fifteen moving
root traces, one for each nonempty subset of the four fixed roots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]
abbrev Mask := Finset (Fin 4)
abbrev masks : Finset Mask := univ.erase ∅
abbrev Ind := ↥masks
abbrev χ (x a : ZMod p) : ℤ := quadraticChar (ZMod p) (x-a)
def R (y : Fin 4→ZMod p) (t : ZMod p) (s : Mask) := insert t (s.image y)
def sig (w : Fin 4→ℤ) (s : Mask) := ∏i∈s,w i
noncomputable def score (y : Fin 4→ZMod p) (w : Fin 4→ℤ) (t v : ZMod p) : ℝ :=
  ∑s : Ind, (sig w s:ℝ)*tau p (R y t s) v

theorem mask_card : Fintype.card Ind=15 := by decide
theorem mask_ne (s : Ind) : s.val≠∅ := (mem_erase.mp s.property).1

omit [Fact p.Prime] in
theorem R_card (y : Fin 4→ZMod p) (inj : Function.Injective y) {t : ZMod p} (outside : ∀i,t≠y i) (s : Mask) :
    (R y t s).card=s.card+1 := by
  have out : t∉s.image y := fun h=>by obtain ⟨i,_,e⟩ := mem_image.mp h;exact outside i e.symm
  rw [R,card_insert_of_notMem out,card_image_of_injective _ inj]

omit [Fact p.Prime] in
theorem R_inj (y : Fin 4→ZMod p) (inj : Function.Injective y) {t : ZMod p} (outside : ∀i,t≠y i) :
    Function.Injective (fun s : Ind=>R y t s.val) := by
  intro v w eq
  apply Subtype.ext
  ext i
  have own (s : Mask) : y i ∈ R y t s ↔ i∈s := by
    simp [R,(outside i).symm,inj.eq_iff]
  exact (own v).symm.trans ((congrArg (y i∈·) eq).to_iff.trans (own w))

theorem abs_sig (w : Fin 4→ℤ) (pm : ∀i,w i=1 ∨ w i= -1) (s : Mask) : |sig w s|=1 := by
  unfold sig
  rw [abs_prod]
  have z (i : Fin 4) : |w i|=1 := by rcases pm i with h|h <;> norm_num [h]
  simp only [z,prod_const_one]

theorem monomial (y : Fin 4→ZMod p) (inj : Function.Injective y) {t : ZMod p} (outside : ∀i,t≠y i)
    (v : ZMod p) (s : Mask) :
    ((∑x,(χ x t*χ x v)*(∏i∈s,χ x (y i)):ℤ):ℝ) =
      (p:ℝ)*tau p (R y t s) v-(if Odd (R y t s).card then 1 else 0) := by
  have pn : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have out : t∉s.image y := fun h=>by obtain ⟨i,_,e⟩ := mem_image.mp h;exact outside i e.symm
  unfold tau
  rw [←mul_assoc,mul_one_div_cancel pn,one_mul,add_sub_cancel_right]
  apply congrArg (Int.cast : ℤ→ℝ)
  apply sum_congr rfl;intro x _
  simp only [R,prod_insert out,prod_image (fun _ _ _ _ h=>inj h),map_mul,map_prod,χ]
  ring

theorem soft (y : Fin 4→ZMod p) (inj : Function.Injective y) (w : Fin 4→ℤ) (pm : ∀i,w i=1 ∨ w i= -1)
    {t v : ZMod p} (outside : ∀i,t≠y i) (tv : t≠v) (h3 : p%4=3) :
    |((∑x,(χ x t*χ x v)*(∏i, (1+w i*χ x (y i))):ℤ):ℝ)-(p:ℝ)*score y w t v| ≤ 16 := by
  classical
  let m (s : Mask) : ℤ := ∑x,(χ x t*χ x v)*(∏i∈s,χ x (y i))
  have expn : (∑x,(χ x t*χ x v)*(∏i, (1+w i*χ x (y i))):ℤ) =
      ∑s : Mask,sig w s*m s := by
    simp only [prod_one_add,powerset_univ,prod_mul_distrib,mul_sum,m,sig]
    rw [sum_comm]
    apply sum_congr rfl;intro s _
    exact sum_congr rfl fun x _=>by ring
  have base : m ∅ = -1 := by
    have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
    have e := two_root odd tv
    change rootSum {t,v} = -1 at e
    simp [rootSum,tv,map_mul] at e
    change (∑x,χ x t*χ x v:ℤ)= -1 at e
    simpa only [m,prod_empty,mul_one] using e
  have smallterm (s : Ind) : |(sig w s:ℝ)*(m s:ℝ)-(p:ℝ)*((sig w s:ℝ)*tau p (R y t s) v)|≤1 := by
    rw [show (m s:ℝ)=_ from monomial y inj outside v s]
    rw [show ∀a b k h : ℝ,a*(k*b-h)-k*(a*b)= -a*h by intros;ring,abs_mul,abs_neg]
    have hs : |(sig w s:ℝ)|=1 := by exact_mod_cast abs_sig w pm s
    rw [hs,one_mul];split <;> norm_num
  have rem : |∑s : Ind,((sig w s:ℝ)*(m s:ℝ)-(p:ℝ)*((sig w s:ℝ)*tau p (R y t s) v))|≤15 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s:=univ) fun s _=>smallterm s).trans
    simp only [sum_const,card_univ,mask_card,nsmul_eq_mul,Nat.cast_ofNat,mul_one,le_refl]
  have split := sum_erase_add (univ:Finset Mask) (fun s=>sig w s*m s) (mem_univ (∅:Mask))
  have er : (∑s∈masks,sig w s*m s)=∑s : Ind,sig w s*m s := (sum_coe_sort masks _).symm
  rw [er,base,show sig w ∅=1 by simp [sig],one_mul] at split
  rw [expn,←split,Int.cast_add,Int.cast_sum,Int.cast_neg,Int.cast_one]
  simp only [Int.cast_mul,score,mul_sum] at rem ⊢
  rw [show ∀a b : ℝ,a+ -1-b=(a-b)-1 by intros;ring,←sum_sub_distrib]
  exact (abs_sub _ _).trans (by linarith only [rem,abs_one (α:=ℝ)])

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
