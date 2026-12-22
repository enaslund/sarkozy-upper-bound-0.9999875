module

public import Supplement.SelectedMiddleL20Invariant
public import Sarkozy.MiddleCertificates.L20Bridge

/-! Deduct the established balanced collision price on the exact physical
six-label chamber. Only the nonstar form remains in the centered upper bound
for uniform two-layer chambers. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.L20Cap
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime]

theorem collision_entry (h3 : p%4=3) (x y : Completions.Space p) :
    Cx.collKer cut (physical x) (physical y)=collK x y := by
  change Cx.collKer cut (carry (labels x)) (carry (labels y))=_
  unfold Cx.collKer collK
  by_cases h : Disj x y
  · rw [ite_eq_left ((disjoint_iff x y).2 h),ite_eq_left h]
  · rw [ite_eq_right (fun he => h ((disjoint_iff x y).1 he)),ite_eq_right h,soft h3,
      Ksoft_eq_softKernel (JointRows.PaleyGauss.chi_neg_one h3)]

noncomputable def collisionPrice (p : ℕ) : ℝ := Dbal (Real.sqrt p)⁻¹ (p:ℝ)⁻¹

theorem collision_bound (hp : 64≤p) (h3 : p%4=3) (w : Target.Weil)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p)) :
    |⟪v,Cx.collOp cut hn v⟫_ℝ|≤collisionPrice p*‖v‖^2 := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have bal (f : Completions.Space p→ℝ) :
      |kernelForm (halfLaw h6) (halfLaw h6) collK f f|≤collisionPrice p*nrm (halfLaw h6) f^2 := by
    have H := hD_balanced (weilBound_of_target w p (by omega)) (JointRows.PaleyGauss.chi_neg_one h3)
      (by simpa only [ZMod.card] using hp) f
    simpa only [collisionPrice,ZMod.card] using H
  have hD : 0≤collisionPrice p := by
    have H := (abs_nonneg _).trans (bal (fun _ => 1))
    simpa only [nrm_sq_expect,one_pow,FiniteLaw.expect_const,mul_one] using H
  apply abs_le.mpr
  rw [neg_mul_eq_neg_mul]
  apply MiddleCertificates.kernelOp_bounds_of_form _ _ hD hD _ v
  intro f
  have eq : kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (Cx.collKer cut) f f =
      kernelForm (halfLaw h6) (halfLaw h6) collK (f ∘ physical) (f ∘ physical) := by
    rw [kernelForm_apply,kernelForm_apply,expect hn h6]
    apply FiniteLaw.expect_congr; intro x
    dsimp only [Function.comp_apply]
    rw [expect hn h6]
    apply congrArg (fun t : ℝ => f (physical x)*t)
    apply FiniteLaw.expect_congr; intro y
    simp only [Function.comp_apply,collision_entry h3]
  have H := bal (f ∘ physical)
  rw [←eq,←norm hn h6 f,nrm_sq_expect] at H
  exact ⟨(neg_mul _ _).trans_le (abs_le.mp H).1,(abs_le.mp H).2⟩

/-- A one-sided bound on the raw nonstar kernel alone, restricted to
translation-invariant functions orthogonal to the constant vector. -/
def NonstarBound (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p)),
    UpperPrime.Layer.Invariant cut v → ⟪Spectral.cutOne cut hn,v⟫_ℝ=0 →
    ⟪v,Cx.nsOp cut hn v⟫_ℝ ≤ (threshold i p*Cx.Z0 cut hn-collisionPrice p)*‖v‖^2

theorem invariantBound_of_nonstar (i : Fin 33) (hp : 64≤p) (h3 : p%4=3) (w : Target.Weil)
    (h : NonstarBound i p) : InvariantBound i p := by
  intro hn v hv hc
  rw [inner_sub_right]
  nlinarith only [h hn v hv hc,(abs_le.mp (collision_bound hp h3 w hn v)).1]

end Sarkozy.RecordInduction.MiddleRoot.L20

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

structure ChamberNonstarEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val<26 → p%4=3 → pieceStart i≤p → p<pieceStop i →
    L20.Lower i p ∧ L20.NonstarBound i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p%4=3 → pieceStart i≤p → p<pieceStop i →
    AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem chamberCoherentEstimates_of_nonstar (w : Target.Weil) (ao : Target.AhlgrenOno)
    (h : ChamberNonstarEstimates) : ChamberCoherentEstimates := by
  apply chamberCoherentEstimates_of_invariant w ao
  refine ⟨?_,h.tilted,h.coherent⟩
  intro i p _ hi h3 hp hs
  have h' := h.uniform i p hi h3 hp hs
  have hp' := (MiddlePrimeInputs.pieceStart_ge i).trans hp
  exact ⟨h'.1,L20.invariantBound_of_nonstar i (by omega) h3 w h'.2⟩

end Sarkozy.RecordInduction.MiddleRoot
