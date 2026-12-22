module

public import Supplement.SelectedMiddleRootTiltStarFrame
public import Supplement.SelectedMiddleRootTiltProjectedMasks
public import Supplement.SelectedMiddleRootTiltTriangleTheorem

/-! The complete selected individual-square layer estimate, with only the
literature Weil inequality. The fifteen two-coordinate masks pay for using
a common uniform, degree-two bound on the six physical Gram entries. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Resummed.Prices Passive
variable {p : ℕ} [Fact p.Prime]

/-- At these primes, charging the fifteen masks at their two-coordinate
density saves enough to cover the extra `30 κ q` in the Gram bound. -/
theorem component_norm (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    ComponentNormBound p := by
  intro hn f g
  let μ := graphLaw triangle hn
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  have hq : 0≤q := by dsimp only [q]; positivity
  have hq1 : q≤1/4 := by
    dsimp only [q]
    have h : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    exact one_div_le_one_div_of_le (by norm_num) h
  have dr : r^2=q := by dsimp only [r,q]; rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
  have hd2 : Layer.d2 q ≤ 3 := by
    unfold Layer.d2; rw [div_le_iff₀ (by linarith : 0<1-q)]; linarith
  have hdm : 8≤Layer.dMu q := by
    unfold Layer.dMu
    rw [le_div_iff₀ (by nlinarith only [mul_nonneg hq (by linarith : 0≤1/4-q),hq1] : 0<1-q^2)]
    nlinarith only [sq_nonneg q]
  have hk : Layer.kappa ≤ 5/2 := Layer.kappa_le.trans (by norm_num)
  have budget : 30*Layer.kappa+15*Layer.d2 q+36*Layer.dMu q ≤ 51*Layer.dMu q := by
    linarith only [hd2,hdm,hk]
  have hc : |kernelForm μ μ (fun _ _ => 6*q*(1:ℝ)) f g|≤6*q*nrm μ f*nrm μ g := by
    rw [kernelForm_smul,Layer.kernelForm_const_one,abs_mul,abs_of_nonneg (by positivity : 0≤6*q),abs_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (abs_expect_le_nrm μ f) (abs_expect_le_nrm μ g)
      (abs_nonneg _) (nrm_nonneg _ _)) (by positivity)).trans_eq; ring
  have he : (fun x y : T p => phi x y-1) = fun x y =>
      (Masks.leading x y-6*q)+6*q*(1:ℝ)+Masks.nonstar x y := by
    funext x y; rw [Masks.phi_decomposition h3]; ring
  have hs := Star.leading_form hp h3 w hn f g
  change |kernelForm μ μ (fun x y => Masks.leading x y-6*q) f g|≤
    Layer.kappa*(1+35*(Real.sqrt (p:ℝ))⁻¹)*(Real.sqrt (p:ℝ))⁻¹*nrm μ f*nrm μ g at hs
  rw [←one_div] at hs
  have hm := Masks.nonstar_projected h3 hn f g
  dsimp only
  rw [he,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hs hc)) hm).trans
  change Layer.kappa*(1+35*r)*r*nrm μ f*nrm μ g+6*q*nrm μ f*nrm μ g+
    (15*Layer.d2 q+36*Layer.dMu q)*q*nrm μ f*nrm μ g ≤
    lead Layer.kappa (Layer.dMu q) r*r*nrm μ f*nrm μ g
  have hb := mul_le_mul_of_nonneg_right budget (mul_nonneg hq (mul_nonneg (nrm_nonneg μ f) (nrm_nonneg μ g)))
  rw [←dr] at hb ⊢
  unfold lead b
  nlinarith only [hb]

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV Sarkozy.Labellings Tilt.Resummed

/-- The middle two-layer roots left after all six selected individual-square
layer upper bounds have been proved from Weil. -/
structure ChamberCoherentEstimates : Prop where
  chamber : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart i≤p → p<pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem componentTwoLayerEstimates_of_chamberCoherent (w : Target.Weil) (h : ChamberCoherentEstimates) :
    ComponentTwoLayerEstimates where
  chamber := h.chamber
  coherent := h.coherent
  individual j p _ h3 hp _ := by
    have hsize := ((Tilt.individual_parameters _ (selected_root j)).2.2).trans hp
    have hW := weilBound_of_target w p (by omega)
    exact componentEstimates_of_form j hp h3 hW (Tilt.Triangles.component_norm (by omega) h3 hW)

end Sarkozy.RecordInduction.MiddleRoot
