module

public import Supplement.SelectedMiddleL20TiltInterpolation
public import Supplement.SelectedMiddleRootTiltGates

/-! A concrete sufficient estimate for the negative side of the six
individual-square chamber rows. The only test-function bound here is on
independent core and private halves, before conditioning or deleting collisions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
open Tilt.Resummed (piece coefficient)

def anchor : Fin 33 := 25

def oldCoefficient : ℚ := (params anchor .chamber).g

def weightFloor (j : Fin 6) : ℚ := (1+(coefficient j)^2)*(1-800*Tilt.Resummed.Q j)

private theorem checks : ∀ j : Fin 6,
    pieceStart anchor≤pieceStart (piece j) ∧ 0≤oldCoefficient ∧ 0<(params (piece j) .chamber).g ∧
    oldCoefficient ≤ (params (piece j) .chamber).g * weightFloor j := by decide +kernel

noncomputable def allowance (j : Fin 6) (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))]
    [Nonempty (PairT (ZMod p))] (τ : ℝ) :=
  let r := (Real.sqrt p)⁻¹
  let u : ℝ := coefficient j
  let a : ℝ := (params (piece j) .chamber).g
  prob (fullLaw p) Avoid * ((1-70/(p:ℝ))*(a*r*weightFloor j-(1-τ)*(oldCoefficient*r))-
    deletionPrice p (ordinary p τ u) (excess p u))

def IndependentLower (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ τ : ℝ, 0≤τ ∧ τ≤1 ∧ ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (f : Full p→ℝ),
    -(allowance j p τ)*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p)
      (fun x y => Ksoft x y * residualWeight τ (coefficient j) x y) f f

variable {p : ℕ} [Fact p.Prime]

theorem selected_weightFloor (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    (weightFloor j:ℝ) ≤ (graphLaw cut.G hn).expect (individualWeight p (coefficient j)) := by
  obtain ⟨hu0,hu1,h30⟩ := Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)
  have hp30 := h30.trans hp
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30)
  have H := Tilt.Resummed.weight_floor (by exact_mod_cast hu0 : 0≤(coefficient j:ℝ)) (by exact_mod_cast hu1 : (coefficient j:ℝ)≤1)
    hq0 hq hr0 hr
  have Q := (Tilt.Resummed.ranges j hp).1
  calc (weightFloor j:ℝ) = (1+(coefficient j:ℝ)^2)*(1-800*(Tilt.Resummed.Q j:ℝ)) := by
         unfold weightFloor; push_cast; rfl
       _ ≤ _ := (mul_le_mul_of_nonneg_left (show 1-800*(Tilt.Resummed.Q j:ℝ) ≤ 1-800*(1/(p:ℝ)) by linarith only [Q]) (by positivity)).trans
         (H.trans (Tilt.individual_mass (by omega) h3 w hn _ hu0))

theorem selected_lower (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) (soft : IndependentLower j p) :
    Lower (piece j) p := by
  obtain ⟨τ,ht,ht1,S⟩ := soft
  obtain ⟨hold,hg0,hg,hgain⟩ := checks j
  obtain ⟨hu,_,h30⟩ := Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)
  have hX := hold.trans hp
  have hp30 := h30.trans hp
  have hp24 : 2^24≤p := by omega
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have H := Protected.Features.Schur.Uniform.uniform_schur_row anchor (by decide) hX h3 w ao
  have old := lower_of_corePins anchor (by decide) hX h3 (corePinLower_of_constantPins anchor hX h3 four
    (constantPinLower_of_schurRow anchor hX h3 w ao four H))
  have oldRoot : Selected.root anchor = .uniform := rfl
  intro hn f
  have U := old hn
  simp only [oldRoot] at U
  let g : ℝ := (params (piece j) .chamber).g
  let r := (Real.sqrt p)⁻¹
  let u : ℝ := coefficient j
  let o : ℝ := oldCoefficient
  let z : ℝ := weightFloor j
  let Z := Z0 (F:=ZMod p) h6
  let m := (graphLaw cut.G hn).expect (individualWeight p (coefficient j))
  let P := prob (fullLaw p) Avoid
  let D := deletionPrice p (ordinary p τ u) (excess p u)
  let d := g*r*z-(1-τ)*(o*r)
  have hr : 0≤r := by unfold r; positivity
  have hg' : 0≤g := by dsimp only [g]; exact_mod_cast hg.le
  have ho : 0≤o := by dsimp only [o]; exact_mod_cast hg0
  have hz : z ≤ m := selected_weightFloor _ hp h3 (weilBound_of_target w p (by omega)) hn
  have hm : 0 < m := expect_pos_of_pos _ (individualWeight_pos p _)
  have hP : 0<P := hP_pos h6
  have hZ : 0<Z := by dsimp only [Z]; rw [←normalizer h3 hn h6]; positivity [cut.cutZ_pos hn]
  have hd : 0≤d := by
    have h1 := mul_le_mul_of_nonneg_right (by dsimp only [o,g,z]; exact_mod_cast hgain : o≤g*z) hr
    have h2 := mul_nonneg ht (mul_nonneg ho hr)
    unfold d; linarith only [h1,h2]
  have hA : allowance j p τ/P+D = (1-70/(p:ℝ))*d := by
    change (P*((1-70/(p:ℝ))*d-D))/P+D=_
    field_simp; ring
  have hnum := mul_le_mul_of_nonneg_right (uniform_floor hp24 h3 ao h6) hd
  change (1-70/(p:ℝ))*d≤Z*d at hnum
  have he : ((1-τ)*(o*r)+(allowance j p τ/P+D)/Z)/m ≤ g*r := by
    rw [div_le_iff₀ hm,hA]
    have hdiv := (div_le_iff₀ hZ).mpr (hnum.trans_eq (mul_comm _ _))
    have hzm := mul_le_mul_of_nonneg_left hz (mul_nonneg hg' hr)
    unfold d at hdiv; linarith only [hdiv,hzm]
  rw [Tilt.Resummed.selected_root]
  exact (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg _)).trans (interpolated_lower (coefficient j) τ
    (allowance j p τ) (o*r) (by exact_mod_cast hu) ht ht1 hp24 h3 w hn h6 U S f)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
