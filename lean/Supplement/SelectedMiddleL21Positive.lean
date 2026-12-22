module

public import Supplement.SelectedMiddleL21Normalization
public import Supplement.SelectedMiddleL10TrianglePhysical

/-! The published positive L21 caps for the twenty-six selected uniform
two-layer records, on their actual prime, cut, and half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue Sarkozy.MiddlePrimeInputs Sarkozy.PartV
open Sarkozy.Cuts Sarkozy.RecordInduction.Selected Sarkozy.BlockInputs Sarkozy.FiveType
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem centered_compression (hp : 2^24 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (u : EuclideanSpace ℝ (Half → ZMod p)) (hu : ⟪Spectral.cutOne cut hne,u⟫_ℝ=0) :
    |⟪u,Spectral.cutOp cut hne u⟫_ℝ| ≤ (1/10)*‖u‖^2 := by
  let Z := Cx.Z0 cut hne
  let r := SpectralC.rp p
  have hP : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith only [hP]
  have hr : r ≤ (4096:ℝ)⁻¹ := inv_anti₀ (by norm_num)
    ((Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith only [hP]))
  have hZ := normalization hp w hne
  have h767 : 767/(p:ℝ) ≤ 1/1000 := by rw [div_le_iff₀ hpos]; linarith only [hP]
  have h515 : 515/(p:ℝ) ≤ 1/1000 := by rw [div_le_iff₀ hpos]; linarith only [hP]
  have h240 : 240/(p:ℝ) ≤ 1/1000 := by rw [div_le_iff₀ hpos]; linarith only [hP]
  have hZ0 : 0 < Z := by dsimp only [Z]; linarith only [hZ,h767]
  have hprice : 48*r+515/(p:ℝ)+240/p ≤ (1/10)*Z := by
    dsimp only [Z]; linarith only [hr,hZ,h767,h515,h240]
  have hK : ‖Cx.K0op cut hne u‖ ≤ (48*r+515/(p:ℝ)+240/p)*‖u‖ := by
    rw [Cx.K0_expansion cut hne (by omega) u,hu,zero_smul,zero_add]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have h := add_le_add (add_le_add (physical_stars w h3 hne u) (nonstar_op hp w hne u)) (physical_collision hp w hne u)
    exact h.trans_eq (by dsimp only [r]; ring)
  have hT : ‖Spectral.cutOp cut hne u‖ ≤ (1/10)*‖u‖ := by
    rw [Cx.cutOp_eq_K0,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hZ0)]
    change Z⁻¹ * ‖Cx.K0op cut hne u‖ ≤ _
    rw [← div_eq_inv_mul,div_le_iff₀ hZ0]
    exact (hK.trans (mul_le_mul_of_nonneg_right hprice (norm_nonneg _))).trans_eq (by ring)
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))).trans_eq (by ring)

private theorem positive_gate (i : Fin 33) (hp : pieceStart i ≤ p) :
    (760/(p:ℝ))^2/(1-1/10) ≤ ((params i .layer).B:ℝ)/p := by
  have ht : ∀ j : Fin 33, (642000:ℚ) ≤ (params j .layer).B * pieceStart j := by decide +kernel
  have hg : (642000:ℝ) ≤ ((params i .layer).B:ℝ)*pieceStart i := by exact_mod_cast ht i
  have hb := hg.trans (mul_le_mul_of_nonneg_left (show (pieceStart i:ℝ) ≤ p by exact_mod_cast hp) (inflation i .layer).2.1)
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp
  linarith only [hb]

theorem selected_cutUpper (i : Fin 33) (hp : pieceStart i ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    MiddleCertificates.CutUpper (p:=p) cut (params i .layer).B :=
  MiddleCertificates.cutUpper_of_compression cut (by norm_num) (positive_gate i hp)
    (coupling ((pieceStart_ge i).trans hp) w) (centered_compression ((pieceStart_ge i).trans hp) h3 w)

/-- Positive and negative Rayleigh inequalities in the fixed physical chart of
the selected law, including each of the seven tilted records. -/
def Lower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : (Half → ZMod p) → ℝ),
    -((params i .layer).g*(Real.sqrt p)⁻¹)*Recentering.nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (wKer cut hn (weight p (root i))) f f

def Upper (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : (Half → ZMod p) → ℝ),
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (wKer cut hn (weight p (root i))) f f ≤
      (1+((params i .layer).B:ℝ)/p)*Recentering.nrm (cut.halfLaw hn) f^2

theorem uniform_selected (i : Fin 33) (hi : i.val<26) (hp : pieceStart i ≤ p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) : Upper i p := by
  intro hn f
  have hroot : root i = .uniform := by
    have hc : ∀ j : Fin 26, pieceRoot (⟨j.val,j.isLt.trans (by decide : 26<33)⟩ : Fin 33) = .uniform := by decide +kernel
    unfold root; rw [hc ⟨i.val,hi⟩]
  have h := selected_cutUpper i hp h3 w hn (l2Map (cut.halfLaw hn) f)
  rw [(Spectral.cutOp_form cut hn f f).1,norm_l2Map_sq] at h
  rw [hroot]
  have hk : wKer (F:=ZMod p) cut hn (weight p .uniform) = fun x y => cut.cutK x y / cut.cutZ hn := by
    funext x y
    simp only [wKer,weight,one_mul]
    change _ / (cut.cutZ hn * (graphLaw BlockAdapter.recordLayer.G hn).expect (fun _ => (1:ℝ))) = _
    rw [(graphLaw BlockAdapter.recordLayer.G hn).expect_const (1:ℝ),mul_one]
  rw [hk,Cuts.nrm_sq_expect]
  exact h

end Sarkozy.RecordInduction.MiddleRoot.L21

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV Sarkozy.Labellings

/-- The remaining two-layer root inequalities. Every layer needs a negative
bound. The positive layer bound remains only for the seven tilted records. -/
def RemainingTwoLayerEstimates : Prop :=
  ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart i ≤ p → p < pieceStop i →
    AtPrime i .chamber p ∧ L21.Lower i p ∧ (26 ≤ i.val → L21.Upper i p)

theorem remainingTwoLayerEstimates_iff (w : Target.Weil) : RemainingTwoLayerEstimates ↔ TwoLayerPrimeEstimates := by
  constructor
  · intro h i p _ h3 hp hstop
    obtain ⟨hc,hl,hu⟩ := h i p h3 hp hstop
    refine ⟨hc,fun hn f => ⟨hl hn f,?_⟩⟩
    by_cases hi : i.val<26
    · exact L21.uniform_selected i hi hp h3 (weilBound_of_target w p (by omega)) hn f
    · exact hu (by omega) hn f
  · intro h i p _ h3 hp hstop
    obtain ⟨hc,hl⟩ := h i p h3 hp hstop
    exact ⟨hc,fun hn f => (hl hn f).1,fun _ hn f => (hl hn f).2⟩

end Sarkozy.RecordInduction.MiddleRoot
