module

public import Supplement.SelectedMiddleL21PhaseGates
public import Supplement.SelectedMiddleL21GramRows
public import Supplement.SelectedMiddleL21Positive

/-! Closing the physical L21 lower bound with the graded pivot estimates
and the signed finite matrix tests on all uniform selected records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings
open Sarkozy.MiddlePrimeInputs Sarkozy.MiddleCertificates Sarkozy.Cuts Sarkozy.PartV Sarkozy.InfluenceGlue
open Sarkozy.RecordInduction.Selected Sarkozy.BlockInputs
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem lower_operator (i : Fin 33) (hi : i.val<26) (hp : pieceStart i≤p) (h3 : p%4=3)
    (w : Target.Weil) (m : Target.MovingRoot)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)) :
    -((params i .layer).g*rp p)*‖u‖^2 ≤ ⟪u,Spectral.cutOp cut hn u⟫_ℝ := by
  let D := Phase.D
  let a := FiniteModel.Adj MidCut.l21.edge D.cut
  let _ : DecidableRel a := inferInstanceAs (DecidableRel (FiniteModel.Adj MidCut.l21.edge D.cut))
  have h24 := (pieceStart_ge i).trans hp
  have hp2 : p≠2 := by omega
  have w' := weilBound_of_target w p hp2
  have heps : 767/(p:ℝ)<1 := (Phase.eps_small h24).trans_lt (by norm_num)
  let L := SecondOrder.graphPinned w' D.halfGraph (D.half_nonempty hn)
    (errors_of_S1 D (mid_card .l21) (mid_hdeg .l21) (mid_S1 h24)).2.2.1
  have hZ : 2*Spectral.starZstar L D.Nset (Spectral.starCoef (p:=p) D)+515/(p:ℝ)+240/p ≤ 767/p := by
    have hb := starZstar_mid .l21 L
    rw [one_div,show ((Real.sqrt (p:ℝ))⁻¹)^2=(p:ℝ)⁻¹ from (Phase.radius h24).2.2.1] at hb
    change Spectral.starZstar L D.Nset (Spectral.starCoef (p:=p) D) ≤ (p:ℝ)⁻¹*6 at hb
    simp only [div_eq_mul_inv]; linarith only [hb]
  have hM : Spectral.starMstar L D.Nset (Spectral.starCoef (p := p) D) = 0 := starMstar_mid .l21 L
  have hperp : (515/(p:ℝ)+240/p)/(1-767/p) +
      ((Spectral.starMstar L D.Nset (Spectral.starCoef (p:=p) D)+515/p+240/p)/(1-767/p))^2 ≤ Phase.adjustedC i *rp p := by
    rw [hM,zero_add]; exact Phase.perp_gate i hi hp
  obtain ⟨hΛ,hD,hrS,hηQ⟩ := etaQ_input .l21 i h3 hp
  obtain ⟨hrV,hεV⟩ := epsV_input .l21 i hp
  obtain ⟨_,hτ,_,_,_,_,_⟩ := scalars .l21 i
  obtain ⟨_,hv0,hv1,_⟩ := g_le_allpG .l21 i
  have hτ' : 0<(tau .l21 i:ℝ) := by exact_mod_cast hτ
  have hh : (152*rp p+816*rp p) ≤ 968*rp p := by linarith
  have heB := Phase.etaB_gate i hi h3 hp ((PaleyB.ncSets a).card*Fintype.card Half)
  have hc0 : 0 ≤ (Phase.adjustedC i:ℝ) := by
    by_contra! h
    have hn : 0≤(515/(p:ℝ)+240/p)/(1-767/p) := div_nonneg (by positivity) (by linarith only [heps])
    rw [hM,zero_add] at hperp
    linarith only [hperp,hn,sq_nonneg ((515/(p:ℝ)+240/p)/(1-767/p)),mul_neg_of_neg_of_pos h (Phase.radius h24).1]
  have htest (ξ : ZMod p) : Spectral.FiniteTest (fun x => (qform (azero (sgnZ (p:=p) D) ξ) x).re)
      (qXcx a D.Nset (sgnZ (p:=p) D) ξ) (Phase.adjustedC i) (tau .l21 i) (etaQ .l21 i) (Phase.adjustedB i) := by
    intro x
    have h := finiteTest_three .l21 i h3 ξ x
    have he : (Phase.adjustedC i:ℝ)+tau .l21 i-etaQ .l21 i-(Phase.adjustedB i:ℝ)/tau .l21 i =
        (cbar .l21 i:ℝ)+tau .l21 i-etaQ .l21 i-(etaB .l21 i:ℝ)/tau .l21 i := by
      unfold Phase.adjustedC Phase.adjustedB
      push_cast
      field_simp [hτ'.ne']
      ring
    rw [he]; exact h
  have hcoeff := Phase.selected_g i hi
  have hcard : Fintype.card D.cut.Half = 6 := by decide +kernel
  have hhalf : Fintype.card Half = 6 := by decide +kernel
  have hcrit := spectral_criterion_cut_expRplus D w m a hp2 h3 (mid_card .l21) hn
    (hL_mid .l21 (ordMid .l21) h24 (le_refl 12)) (mid_hdeg .l21) (mid_S1 h24) Phase.order
    Phase.valid_order.1 Phase.valid_order.2.1 Phase.valid_order.2.2 heps
    (nonstar_op h24 w' hn) (physical_collision h24 w' hn) hZ
    (ΓE:=(300*rp p)^2) (lamH:=4)
    (by simpa only [hcard,hhalf,Phase.err] using Phase.gamma h24)
    (by simpa only [hcard,hhalf,Phase.err] using Phase.beta_rows h24)
    (by simpa only [hcard,hhalf,Phase.err] using Phase.x_rows h24)
    hh (by unfold rp; positivity) (θ:=3) (by norm_num)
    (by simpa only [ZMod.card,hcard,Phase.err,Phase.fullRatio,D] using Phase.pivot_theta h24)
    (mid_rho .l21) (mid_lam .l21 h3) hΛ (by exact_mod_cast etaQ_nonneg .l21 i) hD hrS hηQ hrV hεV hv0
    hc0 hperp le_rfl (by simpa only [ZMod.card,D,Phase.fullRatio,lamD2,Nat.cast_ofNat] using heB) le_rfl hv0 hv1 hτ' hτ'
    (fun ξ _ => htest ξ) (fun ξ _ => htest ξ) hcoeff hcoeff u
  exact hcrit

theorem lower_selected (i : Fin 33) (hi : i.val<26) (hp : pieceStart i≤p) (h3 : p%4=3)
    (w : Target.Weil) (m : Target.MovingRoot) : Lower i p := by
  intro hn f
  have hroot : root i = .uniform := by unfold root pieceRoot; simp only [hi, ↓reduceIte]
  have h := lower_operator i hi hp h3 w m hn (l2Map (cut.halfLaw hn) f)
  rw [(Spectral.cutOp_form cut hn f f).1,norm_l2Map_sq] at h
  rw [hroot]
  have hk : wKer (F:=ZMod p) cut hn (weight p .uniform) = fun x y => cut.cutK x y / cut.cutZ hn := by
    funext x y
    simp only [wKer,weight,one_mul]
    change _ / (cut.cutZ hn * (graphLaw BlockAdapter.recordLayer.G hn).expect (fun _ => (1:ℝ))) = _
    rw [(graphLaw BlockAdapter.recordLayer.G hn).expect_const (1:ℝ),mul_one]
  rw [hk,Cuts.nrm_sq_expect]
  exact h

theorem uniform_cap (i : Fin 33) (hi : i.val<26) (hp : pieceStart i≤p) (h3 : p%4=3)
    (w : Target.Weil) (m : Target.MovingRoot) : AtPrime i .layer p := fun hn f =>
  ⟨lower_selected i hi hp h3 w m hn f,uniform_selected i hi hp h3 (weilBound_of_target w p (by omega)) hn f⟩

end Sarkozy.RecordInduction.MiddleRoot.L21

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

/-- The chamber cut of every selected two-layer law and the layer cut of
the seven nonuniform laws are all the prime root inputs left. -/
def ChamberAndTiltedLayerEstimates : Prop :=
  ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    AtPrime i .chamber p ∧ (26 ≤ i.val → AtPrime i .layer p)

theorem chamberAndTiltedLayerEstimates_iff (w : Target.Weil) (m : Target.MovingRoot) :
    ChamberAndTiltedLayerEstimates ↔ TwoLayerPrimeEstimates := by
  constructor
  · intro h i p _ h3 hp hstop
    obtain ⟨hc,ht⟩ := h i p h3 hp hstop
    refine ⟨hc,?_⟩
    by_cases hi : i.val<26
    · exact L21.uniform_cap i hi hp h3 w m
    · exact ht (by omega)
  · intro h i p _ h3 hp hstop
    exact ⟨(h i p h3 hp hstop).1,fun _ => (h i p h3 hp hstop).2⟩

end Sarkozy.RecordInduction.MiddleRoot
