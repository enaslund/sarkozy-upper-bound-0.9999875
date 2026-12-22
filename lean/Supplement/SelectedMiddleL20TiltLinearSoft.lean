module

public import Supplement.SelectedMiddleL20TiltLinearMap
public import Sarkozy.PositiveRoots.CoherentOffdiagActual

/-! The unconditioned linear pair-score operator on the physical chamber.
Both core orientations and the private pair have the same bilinear bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem scaled {A B : Type*} [Fintype A] [Fintype B] (α : FiniteLaw A)
    (hα : ∀ x,0<α.weight x) (β : FiniteLaw B) (R : A→B→ℝ) (l t : A→PairT (ZMod p))
    {D : ℝ} (hD : 0≤D) (row : ∀ a,β.expect (fun b => R a b^2)≤D)
    (left : ∀ F,α.expect (fun a => ip (fieldLaw p) (kernel (l a)) F^2)≤(p:ℝ)⁻¹*nrm (fieldLaw p) F^2)
    (right : ∀ F,α.expect (fun a => ip (fieldLaw p) (kernel (t a)) F^2)≤(p:ℝ)⁻¹*nrm (fieldLaw p) F^2)
    (f g : A×B→ℝ) :
    |kernelForm (α.product β) (α.product β)
      (fun x y => R x.1 y.2*R y.1 x.2*pairScore (l x.1).val (t y.1).val) f g| ≤
      D*(Real.sqrt p)⁻¹*nrm (α.product β) f*nrm (α.product β) g := by
  classical
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r0 := Real.sqrt_pos.mpr hp
  have q0 := (inv_pos.mpr hp).le
  let K (x y : A×B) := R x.1 y.2*R y.1 x.2*ip (fieldLaw p) (kernel (l x.1)) (kernel (t y.1))
  have e (x y : A×B) : R x.1 y.2*R y.1 x.2*pairScore (l x.1).val (t y.1).val=Real.sqrt p*K x y := by
    rw [score_ip]; unfold K; ring
  simp only [e,kernelForm_smul,abs_mul,abs_of_nonneg r0.le]
  have h := swap_gram_bound α hα β (fieldLaw p) R (fun a => kernel (l a)) (fun a => kernel (t a))
    row q0 q0 (gram_le_of_map α _ _ q0 left) (gram_le_of_map α _ _ q0 right) f g
  rw [←sq,Real.sq_sqrt (mul_nonneg hD q0)] at h
  apply (mul_le_mul_of_nonneg_left h r0.le).trans_eq
  field_simp
  linear_combination D * nrm (α.product β) f * nrm (α.product β) g * Real.sq_sqrt hp.le

theorem linear_core (hp : 3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*
      pairScore (CoreFibre.corePair side x.1).val (CoreFibre.corePair (!side) y.1).val) f g| ≤
      (256*CoherentFrame.rectangleMassUpper p)*(Real.sqrt p)⁻¹*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  exact scaled coreLaw coreLaw_pos pairLaw Rk _ _ (mul_nonneg (by norm_num) CoherentFrame.rectangleMassUpper_nonneg)
    (CoherentFrame.rectangle_square_rows w h3).1 (core_map hp h3 side) (core_map hp h3 (!side)) f g

theorem linear_private (hp : 3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*pairScore x.2.val y.2.val) f g| ≤
      (256*CoherentFrame.rectangleMassUpper p)*(Real.sqrt p)⁻¹*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  have hpos (b : PairT (ZMod p)) : 0<pairLaw.weight b := by
    change 0<(Fintype.card (PairT (ZMod p)):ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h := scaled pairLaw hpos coreLaw (fun b C => Rk C b) id id
    (mul_nonneg (by norm_num) CoherentFrame.rectangleMassUpper_nonneg) (CoherentFrame.rectangle_square_rows w h3).2
    (kernel_map hp) (kernel_map hp) (fun x => f (x.2,x.1)) (fun x => g (x.2,x.1))
  rw [nrm_prodComm,nrm_prodComm] at h
  unfold fullLaw
  rw [kernelForm_prodComm]
  let K (x y : PairT (ZMod p)×CoreT (ZMod p)) := Rk y.2 x.1*Rk x.2 y.1*pairScore x.1.val y.1.val
  have e (x y : PairT (ZMod p)×CoreT (ZMod p)) :
      Ksoft (x.2,x.1) (y.2,y.1)*pairScore x.1.val y.1.val=K x y := by unfold Ksoft K; ring
  simp only [e]
  exact h

theorem linear_soft (hp : 3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*etaBar score x y) f g| ≤
      (256*CoherentFrame.rectangleMassUpper p)*(Real.sqrt p)⁻¹*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let W (j : Fin 3) (x y : Full p) := Ksoft x y*score j x y
  have e : (fun x y : Full p => Ksoft x y*etaBar score x y) = fun x y => (1/3:ℝ)*∑ j,W j x y := by
    funext x y; unfold etaBar W; rw [←mul_sum]; ring
  rw [e]
  apply average
  intro j
  fin_cases j
  · exact linear_core hp h3 w false f g
  · exact linear_private hp h3 w f g
  · exact linear_core hp h3 w true f g

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
