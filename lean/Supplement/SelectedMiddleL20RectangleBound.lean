module

public import Supplement.SelectedMiddleL20RectangleLedger

/-! Bound the complete centered rectangle by the explicit extraction ledger and its physical first moment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def meanPlus (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  max 0 (coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val-1))

noncomputable def rectPrice (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  Real.sqrt (twoBlock (tauG (ZMod p) (meanPlus p)^2)
    ((2*(Real.sqrt p)⁻¹+nonstarPrice p)^2) (xG (ZMod p) (meanPlus p) (nonstarPrice p)))

theorem rectangle_bound (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle) :
    RectangleBound p (rectPrice p) := by
  let μ := coreLaw (F:=ZMod p)
  let β := pairLaw (F:=ZMod p)
  let m := meanPlus p
  let N := nonstarPrice p
  let τ := tauG (ZMod p) m
  let l := 2*(Real.sqrt p)⁻¹+N
  let x := xG (ZMod p) m N
  let W := twoBlock (τ^2) (l^2) x
  have hW0 : 0≤W := by unfold W twoBlock; positivity
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hW := weilBound_of_target w p (by omega)
  have hm1 := JointRows.PaleyGauss.chi_neg_one h3
  have h5 : 5≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hm : μ.expect (fun C => Kbar C.val-1) ≤ m := le_max_right _ _
  have hτ : 0≤τ := Real.sqrt_nonneg _
  have hA (h : ZMod p→ℝ) (h0 : ∑ z,h z=0) : nrm μ (recOp β Rc (vOp h))≤τ*nrm β (vOp h) :=
    hA_proved hm1 h5 (fun C => Kbar_dev hF hW C.property.1) hm h h0
  have hN (g : PairT (ZMod p)→ℝ) (_ : β.expect g=0)
      (_ : ∀ h : ZMod p→ℝ, ∑ z,h z=0 → ip β (vOp h) g=0) :
      nrm μ (fun C => β.expect (fun b => Nrect C b*g b))≤N*nrm β g := rectangle_nonstar h3 hp w four g
  intro f
  let f₀ := center β f
  let h := hProj f₀
  let g := fun b => f₀ b-vOp h b
  have hh : ∑ z,h z=0 := hProj_mean f₀
  have orth (h' : ZMod p→ℝ) (hh' : ∑ z,h' z=0) : ip β (vOp h') g=0 := pair_split h5 f₀ h' hh'
  have hg0 : β.expect g=0 := by
    simp only [g,FiniteLaw.expect_sub,show β.expect f₀=0 from expect_center _ _,expect_vOp h hh,sub_self,β]
  have B := hB_of_nonstar hm1 hF h5 hN g hg0 orth
  rw [ZMod.card] at B
  change nrm μ (recOp β Rc g)≤l*nrm β g at B
  have C := hC_of_nonstar hm1 hF h5 hτ hA hN h g hh hg0 orth
  have C' := C.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (xExact_le_xG hm1 hF hW m N) (nrm_nonneg _ _)) (nrm_nonneg _ _))
  change abs (ip μ (recOp β Rc (vOp h)) (recOp β Rc g))≤x*nrm β (vOp h)*nrm β g at C'
  have e : f₀=(fun b => vOp h b+g b) := by funext b; dsimp only [g]; ring
  have hsq : nrm μ (recOp β Rc f₀)^2≤W*nrm β f₀^2 := by
    rw [e,recOp_add,nrm_sq_add,nrm_sq_add,orth h hh]
    have rA := pow_le_pow_left₀ (nrm_nonneg _ _) (hA h hh) 2
    have rB := pow_le_pow_left₀ (nrm_nonneg _ _) B 2
    have eW := two_block (τ^2) (l^2) x (nrm β (vOp h)) (nrm β g)
    change _≤W*_ at eW
    nlinarith only [rA,rB,(le_abs_self _).trans C',eW]
  have he := nrm_le_of_sq_le μ β (Real.sqrt_nonneg W) (by rw [Real.sq_sqrt hW0]; exact hsq)
  have er (C : CoreT (ZMod p)) : recOp β Rc f₀ C=recOp β Rc f C := congrFun (Rc_sub_const f (β.expect f)) C
  rw [funext er] at he
  exact he.trans (mul_le_mul_of_nonneg_left (nrm_center_le β f) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
