module

public import Supplement.SelectedMiddleL20TiltChart
public import Supplement.SelectedMiddleL20UniformMass
public import Supplement.SelectedMiddleRootTiltNormalization

/-! Raw normalizing mass for the six selected individual-square chamber rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots
open Protected.Features.Schur
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime]

theorem uniform_floor [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (hp : 2^24 ≤ p) (h3 : p%4=3) (ao : Target.AhlgrenOno) (h6 : 6≤Fintype.card (ZMod p)) :
    1-70/(p:ℝ) ≤ Z0 h6 := by
  let P := prob (fullLaw p) Avoid
  let q := (p:ℝ)⁻¹
  have d := Uniform.primeRange hp
  have hq : q≤1/4096^2 := by dsimp only [q]; rw [d.square]; exact d.sq_small
  have hq0 : 0≤q := by unfold q; positivity
  have h36 : 0≤1-36*q := by linarith only [hq]
  have h17 : 0≤1-17*q := by linarith only [hq]
  have hP1 : P≤1 := (fullLaw p).expect_le_const (fun x => by split <;> norm_num :
    ∀ x, (if Avoid x then (1:ℝ) else 0) ≤ 1)
  have hP : 0<P := hP_pos h6
  have hm : 1-17*q ≤ rectangleMass p := by dsimp only [q]; rw [d.square]; exact d.mass h3 ao
  have hZ := Z0_rectangle_lower h3 h6
  change (1-36/(p:ℝ))*rectangleMass p^2/P^2 ≤ Z0 h6 at hZ
  have hZ' := (div_le_iff₀ (sq_pos_of_pos hP)).mp hZ
  have he : 1-70*q ≤ (1-36*q)*(1-17*q)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg q) (show 0≤1513-10404*q by linarith only [hq])]
  have hfloor : 1-70*q ≤ Z0 h6*P^2 := he.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h17 hm 2) h36).trans (by simpa only [div_eq_mul_inv,q] using hZ'))
  have hz : 0≤Z0 h6 := by by_contra! h; linarith only [hq,hfloor,mul_neg_of_neg_of_pos h (sq_pos_of_pos hP)]
  have hs : P^2≤1 := by simpa using pow_le_pow_left₀ hP.le hP1 2
  exact hfloor.trans ((mul_le_mul_of_nonneg_left hs hz).trans_eq (mul_one _))

theorem selected_normalizer (i : Fin 33) {u : ℚ} (hu : Selected.root i = .individual u)
    (hp : pieceStart i ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    Layer.zI u (1/(p:ℝ)) (1/Real.sqrt (p:ℝ)) * (1-70/(p:ℝ)) ≤
      2^cut.crossPairs.card * (cut.cutZ hn * (graphLaw cut.G hn).expect (individualWeight p u)) := by
  obtain ⟨hu0,hu1,hstart⟩ := Tilt.individual_parameters i hu
  have hp30 := hstart.trans hp
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hW := weilBound_of_target w p (by omega)
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30)
  have hz := Layer.zI_pos (by exact_mod_cast hu1 : (u:ℝ)≤1) hq0 hq hr0 hr
  have hm := Tilt.individual_mass (p:=p) (by omega) h3 hW hn u hu0
  have hq' : 1-70/(p:ℝ) ≥ 0 := by rw [div_eq_mul_inv]; rw [one_div] at hq; linarith only [hq]
  rw [cross_size,←mul_assoc,normalizer h3 hn h6,mul_comm (Z0 h6)]
  exact mul_le_mul hm (uniform_floor (by omega) h3 ao h6) hq' (hz.le.trans hm)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
