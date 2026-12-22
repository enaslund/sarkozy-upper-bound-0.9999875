module

public import Supplement.SelectedMiddleL20RectangleDensity
public import Sarkozy.PositiveRoots.CoherentDiagonalRemainder

/-! Exchange the two private pairs before imposing the twelve-label disjointness
condition. The full unnormalized mass then factors into two rectangle masses. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots.CoherentFrame
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]

private def mix (x y : Full p) : Full p := (x.1,y.2)
private def swapPrivate : Full p×Full p ≃ Full p×Full p where
  toFun xy := (mix xy.1 xy.2,mix xy.2 xy.1)
  invFun xy := (mix xy.1 xy.2,mix xy.2 xy.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def coreSlot (i : Fin 6) : Bool := ![true,true,false,false,true,true] i

private theorem mix_labels (x y : Full p) (i : Fin 6) :
    labels (mix x y) i = if coreSlot i then labels x i else labels y i := by
  fin_cases i <;> rfl

private theorem mix_avoid {x y : Full p} (h : Disj x y) : Avoid (mix x y) := by
  let c : Fin 4→Fin 6 := ![0,1,4,5]
  have e (k : Fin 4) : labels x (c k)=x.1.val k := by fin_cases k <;> rfl
  exact ⟨fun k h' => h (c k) 2 ((e k).trans h'.symm),
    fun k h' => h (c k) 3 ((e k).trans h'.symm)⟩

private theorem active_injective {x : Full p} (h3 : p%4=3) (h : rectangleWeight x ≠ 0) :
    Function.Injective (labels x) := by
  apply half_avoid_injective x
  exact ⟨fun k e => h (Rk_zero_core_private h3 x.1 x.2 k 0 e.symm),
    fun k e => h (Rk_zero_core_private h3 x.1 x.2 k 1 e.symm)⟩

private theorem mix_disj {x y : Full p} (h : Disj x y)
    (hx : Function.Injective (labels x)) (hy : Function.Injective (labels y)) :
    Disj (mix x y) (mix y x) := by
  intro i j
  rw [mix_labels,mix_labels]
  by_cases hi : coreSlot i <;> by_cases hj : coreSlot j <;> simp only [hi,hj,ite_true]
  · exact h i j
  · exact fun e => hj ((hx e) ▸ hi)
  · exact fun e => hi ((hy e) ▸ hj)
  · exact fun e => h j i e.symm

private noncomputable def admitted (xy : Full p×Full p) : ℝ :=
  (if Avoid xy.1 then 1 else 0) * (K0 xy.1 xy.2 * (if Avoid xy.2 then 1 else 0))

private theorem mix_weight (h3 : p%4=3) (x y : Full p) :
    (if Disj x y then rectangleWeight x*rectangleWeight y else 0) ≤ admitted (swapPrivate (x,y)) := by
  have hK : 0≤K0 (mix x y) (mix y x) := by
    unfold K0; split
    · exact mul_nonneg (Rk_nonneg_actual h3 _ _) (Rk_nonneg_actual h3 _ _)
    · exact le_rfl
  have hpos : 0≤admitted (swapPrivate (x,y)) := by unfold admitted; positivity
  by_cases hd : Disj x y
  · rw [ite_eq_left hd]
    by_cases hx : rectangleWeight x=0
    · simpa only [hx,zero_mul] using hpos
    by_cases hy : rectangleWeight y=0
    · simpa only [hy,mul_zero] using hpos
    have h := mix_disj hd (active_injective h3 hx) (active_injective h3 hy)
    change _ ≤ (if Avoid (mix x y) then 1 else 0) *
      ((if Disj (mix x y) (mix y x) then Ksoft (mix x y) (mix y x) else 0) *
        if Avoid (mix y x) then 1 else 0)
    rw [ite_eq_left (mix_avoid hd),ite_eq_left (mix_avoid (Disj_symm hd)),ite_eq_left h,mul_one,one_mul]
    rfl
  · simpa only [ite_eq_right hd] using hpos

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem Z0_rectangle_lower (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) :
    (1-36/(p:ℝ))*rectangleMass p^2 / (prob (fullLaw p) Avoid)^2 ≤ Z0 h6 := by
  let ν := fullLaw p
  have he : (ν.product ν).expect (fun xy => admitted (swapPrivate xy)) =
      (ν.product ν).expect admitted := by
    dsimp only [ν]
    simp only [fullLaw_uniform,FiniteLaw.uniform_product]
    exact PartV.uniform_expect_equiv (swapPrivate (p:=p)) (admitted (p:=p))
  have hm := (disjoint_rectangle_mass h3).trans ((ν.product ν).expect_mono
    (fun xy => mix_weight h3 xy.1 xy.2))
  rw [he] at hm
  have hp : 0<prob ν Avoid := hP_pos h6
  change _≤kernelForm (condLaw ν Avoid hp) (condLaw ν Avoid hp) K0 (fun _ => 1) (fun _ => 1)
  rw [kernelForm_condLaw,kernelForm_apply]
  simp only [mul_one]
  have expForm : ν.expect (fun x => (if Avoid x then (1:ℝ) else 0) *
      ν.expect (fun y => K0 x y * if Avoid y then 1 else 0)) = (ν.product ν).expect admitted := by
    rw [FiniteLaw.expect_product]
    apply ν.expect_congr
    intro x
    exact (FiniteLaw.expect_const_mul ν _ _).symm
  rw [expForm]
  change (1-36/(p:ℝ))*rectangleMass p^2/(prob ν Avoid)^2 ≤ (prob ν Avoid)⁻¹*(prob ν Avoid)⁻¹*(ν.product ν).expect admitted
  exact (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans_eq (by field_simp)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
