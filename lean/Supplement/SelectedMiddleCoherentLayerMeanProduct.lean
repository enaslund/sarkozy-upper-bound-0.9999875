module

public import Supplement.SelectedMiddleCoherentLayerMeanSynthesis
public import Supplement.SelectedMiddleCoherentLayerMeanCharacters

/-! Condition on one triangle, apply the raw six-arm synthesis on the
other and then compare the six scalar characters on its auxiliary label.
This bounds all 36 mixed means together, before selecting the 15 in the
layer coefficient matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star (Index)

variable {p : ℕ} [Fact p.Prime]

noncomputable def meanPair (ij : Index × Index) (xy : (Fin 3→ZMod p) × (Fin 3→ZMod p)) :=
  (fieldLaw p).expect (fun t=>StarMatrix.psi (roots ij.1) t xy.1*StarMatrix.psi (roots ij.2) t xy.2)

theorem rawPrice_nonnegative (p : ℕ) : 0≤rawPrice p := by unfold rawPrice rp;positivity

theorem fixed_synthesis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (u : Index×Index→ℝ) (y : Fin 3→ZMod p) (hy : Function.Injective y) :
    (graphLaw triangle hn).expect (fun x=>(∑ b,u b*meanPair b (x,y))^2) ≤
      ((rawPrice p*charPrice p)*(p:ℝ)⁻¹)*(∑ b,u b^2) := by
  let H := fun (a : Index) t=>∑ b,u (a,b)*StarMatrix.psi (roots b) t y
  have e (x) : (∑ b,u b*meanPair b (x,y))=∑ a,rawStarMap (roots a) (H a) x := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro a _
    unfold rawStarMap H meanPair
    simp only [mul_sum,←Peyre.expect_sum,←FiniteLaw.expect_const_mul]
    apply (fieldLaw p).expect_congr;intro t
    exact sum_congr rfl (fun b _=>by ring)
  simp_rw [e]
  apply (triangle_raw_synthesis hp h3 w hn H).trans
  have b := sum_le_sum (s:=univ) (fun (a : Index) _=>opposite_character_frame w y hy (fun b=>u (a,b)))
  rw [←mul_sum] at b
  have z0 := mul_nonneg (rawPrice_nonnegative p) (show 0≤(p:ℝ)⁻¹ by positivity)
  rw [Fintype.sum_prod_type]
  apply (mul_le_mul_of_nonneg_left b z0).trans_eq
  ring

theorem independent_synthesis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (u : Index×Index→ℝ) :
    let ν := graphLaw triangle hn
    (ν.product ν).expect (fun xy=>(∑ b,u b*meanPair b xy)^2) ≤ ((rawPrice p*charPrice p)*(p:ℝ)⁻¹)*(∑ b,u b^2) := by
  intro ν
  rw [FiniteLaw.expect_product,Cuts.expect_comm]
  apply LE.le.trans _ (le_of_eq (ν.expect_const _))
  apply Peyre.expect_mono_ae;intro y hy
  have inj : Function.Injective y := fun i j he=>by by_contra ne;exact graphWeight_inj triangle hn y i j hy ne he
  exact fixed_synthesis hp h3 w hn u y inj

omit [Fact p.Prime] in
theorem product_price (hp : 2^24≤p) :
    rawPrice p*charPrice p ≤ (5/2:ℝ)*(1-9*(1/(p:ℝ))) := by
  have pp : (2^24:ℝ)≤p := by exact_mod_cast hp
  have q : (p:ℝ)⁻¹≤1/16777216 := by rw [←one_div,div_le_div_iff₀ (by positivity) (by norm_num)];norm_num at pp ⊢;linarith only [pp]
  have sq : (4096:ℝ)≤Real.sqrt p := (Real.le_sqrt' (by norm_num)).mpr (by norm_num at pp ⊢;exact pp)
  have r : rp p≤1/4096 := by rw [rp,←one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)];linarith only [sq]
  have nc : 0≤charPrice p := by unfold charPrice rp;positivity
  have a : rawPrice p≤21/10 := by unfold rawPrice;linarith only [q,r]
  have b : charPrice p≤11/10 := by unfold charPrice;linarith only [q,r]
  have bnd := mul_le_mul a b nc (by norm_num)
  rw [one_div]
  linarith only [bnd,q]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
