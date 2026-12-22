module

public import Supplement.SelectedMiddleL20CoreStarOutput

/-! Resolve the 17 raw stars of the physical 3-by-2 rectangle into three
singleton outputs, four higher supports, and their constant component. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

abbrev Col := Fin 3⊕Higher
def subset : Col→Finset (Fin 3) := Sum.elim (fun k => {k}) Subtype.val
abbrev StarIndex := (Col×Fin 2)⊕Fin 3
def toMask : StarIndex→Mask
  | .inl (c,j) => if j=0 then (subset c,∅) else (∅,subset c)
  | .inr k => ({k},{k})

theorem mask_set : stars=univ.image toMask ∧ Function.Injective toMask := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

noncomputable def coeff (i : Fin 4) (S : Finset (Fin 3)) := ∏ k∈S,sgn (i.succAbove k)
theorem coeff_abs (i : Fin 4) (S : Finset (Fin 3)) : |coeff i S|=1 := by
  have h := sign_abs i (S,∅)
  simpa [coeff,sign] using h

private theorem raw_add (S : Finset (Fin 3)) (f g : ZMod p→ℝ) (x : Fin 3→ZMod p) :
    rawStarMap S f x+rawStarMap S g x=rawStarMap S (fun z => f z+g z) x := by
  unfold rawStarMap; simp only [mul_add,FiniteLaw.expect_add]

private theorem raw_single (j : Fin 3) (f : ZMod p→ℝ) (x : Fin 3→ZMod p) :
    rawStarMap {j} f x=one f (x j) := by
  simp only [rawStarMap,Sarkozy.SpectralD.StarMatrix.psi,prod_singleton,one]; rfl

private theorem column_left (S : Finset (Fin 3)) (x : Fin 3→ZMod p) (f : ZMod p×ZMod p→ℝ) :
    starProduct S ∅ (fun u v => f (u,v)) x=rawStarMap S (Input.row (fieldLaw p) f) x := by
  unfold starProduct rawStarMap Input.row Sarkozy.SpectralD.StarMatrix.psi
  simp only [prod_empty,mul_one,FiniteLaw.expect_const_mul]

private theorem column_right (S : Finset (Fin 3)) (x : Fin 3→ZMod p) (f : ZMod p×ZMod p→ℝ) :
    starProduct ∅ S (fun u v => f (u,v)) x=rawStarMap S (Input.col (fieldLaw p) f) x := by
  unfold starProduct rawStarMap Input.col Sarkozy.SpectralD.StarMatrix.psi
  rw [Cuts.expect_comm]
  simp only [prod_empty,one_mul,FiniteLaw.expect_const_mul]

private theorem cross_pair (i : Fin 3) (x : Fin 3→ZMod p) (f : ZMod p×ZMod p→ℝ) :
    starProduct {i} {i} (fun u v => f (u,v)) x=two f (x i) := by
  unfold starProduct two recAdj pairChar
  rw [FiniteLaw.expect_product]; simp only [prod_singleton]; rfl

noncomputable def merged (f : ZMod p×ZMod p→ℝ) (s : ZMod p) := Input.left (fieldLaw p) f s+Input.right (fieldLaw p) f s
noncomputable def shifted (f : ZMod p×ZMod p→ℝ) (s : ZMod p) := Input.row (fieldLaw p) f s+Input.col (fieldLaw p) f s
noncomputable def meanTwo (f : ZMod p×ZMod p→ℝ) := (fieldLaw p).expect (two f)
noncomputable def centeredTwo (f : ZMod p×ZMod p→ℝ) := center (fieldLaw p) (two f)
noncomputable def singleton (i : Fin 4) (k : Fin 3) (f : ZMod p×ZMod p→ℝ) (z : ZMod p) :=
  sgn (i.succAbove k)*one (merged f) z+centeredTwo f z
noncomputable def starAction (i : Fin 4) (f : ZMod p×ZMod p→ℝ) (x : Fin 3→ZMod p) :=
  ∑ M∈stars,sign i M*starProduct M.1 M.2 (fun u v => f (u,v)) x

theorem shifted_eq (f : ZMod p×ZMod p→ℝ) : shifted f=fun z => merged f z+2*Input.avg (fieldLaw p) f := by
  funext z; unfold shifted merged Input.left Input.right; ring

theorem expansion (h3 : p%4=3) (i : Fin 4) (f : ZMod p×ZMod p→ℝ) (x : Fin 3→ZMod p) :
    starAction i f x=3*meanTwo f+(∑ k,singleton i k f (x k))+
      ∑ S : Higher,coeff i S.val*rawStarMap S.val (shifted f) x := by
  let G (M : Mask) := sign i M*starProduct M.1 M.2 (fun u v => f (u,v)) x
  have hcol (c : Col) : (∑ j : Fin 2,G (toMask (.inl (c,j))))= coeff i (subset c)*rawStarMap (subset c) (shifted f) x := by
    simp only [Fin.sum_univ_two,toMask,↓reduceIte,Fin.isValue,G]
    change sign i (subset c,∅)*starProduct (subset c) ∅ _ x+sign i (∅,subset c)*starProduct ∅ (subset c) _ x=_
    simp only [sign,prod_empty,mul_one,one_mul,column_left,column_right,coeff,←mul_add,raw_add]
    rfl
  have hrow (k : Fin 3) : G (toMask (.inr k))=two f (x k) := by
    have hs : sgn (i.succAbove k)*sgn (i.succAbove k)=1 := by
      have h (j : Fin 4) : sgn j*sgn j=1 := by fin_cases j <;> norm_num [sgn]
      exact h _
    simp only [G,toMask,sign,prod_singleton,hs,one_mul,cross_pair]
  unfold starAction
  rw [mask_set.1,sum_image (fun a _ b _ => mask_set.2 (a₁:=a) (a₂:=b))]
  change (∑ c : StarIndex,G (toMask c))=_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [hcol,hrow]
  rw [Fintype.sum_sum_type]
  simp only [subset,Sum.elim_inl,Sum.elim_inr,raw_single]
  have h1 (k : Fin 3) : coeff i {k}*one (shifted f) (x k)=sgn (i.succAbove k)*one (merged f) (x k) := by
    rw [coeff,prod_singleton,shifted_eq,one_remove_const h3]
  simp_rw [h1]
  simp only [singleton,centeredTwo,center,meanTwo,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
