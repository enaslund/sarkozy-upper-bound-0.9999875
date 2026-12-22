module

public import Supplement.SelectedMiddleCoherentLayerMeanParameters

/-! Simultaneous raw synthesis for all six singleton/pair maps on a cyclic
triangle. This takes unrestricted real parameters; the three constant
pair parameters are included explicitly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star (Index pairs)

variable {p : ℕ} [Fact p.Prime]

noncomputable def rawPrice (p : ℕ) := 2*(1+35*rp p)+12*(p:ℝ)⁻¹

theorem triangle_raw_synthesis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (h : Index→ZMod p→ℝ) :
    (graphLaw triangle hn).expect (fun x=>(∑ a,rawStarMap (roots a) (h a) x)^2) ≤
      (rawPrice p*(p:ℝ)⁻¹)*(∑ a,(fieldLaw p).expect (fun z=>h a z^2)) := by
  let μ := graphLaw triangle hn
  let H := fun a z=>(parameter a (h a) z:ℂ)
  let K := fun x=>∑ a,kerMap (StarMatrix.featKer pairs a) (H a) x
  let c := ∑ a,offset a (h a)
  let E := ∑ a,(fieldLaw p).expect (fun z=>h a z^2)
  have se : ∑ a,l2sq (H a)≤ (p:ℝ)⁻¹*E := by dsimp only [E];rw [mul_sum];exact sum_le_sum (fun a _=>parameter_energy (by omega) a (h a))
  have co := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun a=>offset a (h a))
  have off : c^2≤6*((p:ℝ)⁻¹^2*E) := by
    rw [card_univ,size_six,Nat.cast_ofNat] at co
    apply co.trans (mul_le_mul_of_nonneg_left _ (by norm_num))
    dsimp only [E];rw [mul_sum]
    exact sum_le_sum (fun a _=>offset_sq a (h a))
  have k := Star.synthesis hp h3 w hn H (fun a=>parameter_zero (by omega) a (h a))
  have synth : μ.expect (fun x=>‖K x‖^2)≤(1+35*rp p)*((p:ℝ)⁻¹*E) :=
    k.trans (mul_le_mul_of_nonneg_left se (by have := rp_nonneg (p:=p);positivity))
  have split : μ.expect (fun x=>(∑ a,rawStarMap (roots a) (h a) x)^2) ≤
      μ.expect (fun x=>2*‖K x‖^2+2*c^2) := by
    apply Peyre.expect_mono_ae;intro x hx
    have hinj : Function.Injective x := fun i j he=>by
      by_contra ne;exact graphWeight_inj triangle hn x i j hx ne he
    have key : ((∑ a,rawStarMap (roots a) (h a) x:ℝ):ℂ)=K x+(c:ℂ) := by
      simp only [K,c,Complex.ofReal_sum,real_analysis (by omega : p≠2) _ _ _ hinj,sum_add_distrib,H]
    have norm := (congrArg norm key).le.trans (norm_add_le _ _)
    simp only [Complex.norm_real,Real.norm_eq_abs] at norm
    have sq := pow_le_pow_left₀ (abs_nonneg _) norm 2
    rw [sq_abs] at sq
    nlinarith only [sq,sq_nonneg (‖K x‖-|c|),sq_abs c]
  change μ.expect _ ≤ _*E
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const] at split
  unfold rawPrice
  nlinarith only [split,synth,off]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
