module

public import Supplement.SelectedMiddleRootTiltStarFrame
public import Supplement.SelectedMiddleCoherentLayerMatchTriangleMean
public import Sarkozy.PositiveRoots.CoherentRawStarReal
public import Sarkozy.PositiveRoots.CoherentProductInputs
public import Sarkozy.TraceMixing.PaleyFeatures

/-! A singleton character transform is evaluated at the corresponding
coordinate. A pair character transform uses the normalized pair-star
feature and its one scalar mean. Both transformed parameters have the
same Paley energy price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star (Index pairs pairEquiv)

def roots : Index→Finset (Fin 3) := Sum.elim singleton Subtype.val
theorem roots_inj : Function.Injective roots := by decide +kernel
theorem size_six : Fintype.card Index=6 := by decide +kernel
theorem pair_two : ∀ S : ↥pairs,S.val.card=2 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

noncomputable def parameter (a : Index) (h : ZMod p→ℝ) : ZMod p→ℝ :=
  match a with
  | .inl _ => characterMap h
  | .inr _ => fun z=>rp p*center (fieldLaw p) h z

noncomputable def offset (a : Index) (h : ZMod p→ℝ) : ℝ :=
  match a with
  | .inl _ => 0
  | .inr _ => -(p:ℝ)⁻¹*(fieldLaw p).expect h

theorem parameter_zero (hp : p≠2) (a : Index) (h : ZMod p→ℝ) :
    meanC (fun z=>(parameter a h z:ℂ))=0 := by
  rw [field_meanC_real]
  apply Complex.ofReal_eq_zero.mpr
  cases a with
  | inr S => simp only [parameter,FiniteLaw.expect_const_mul,expect_center,mul_zero]
  | inl i =>
    unfold parameter characterMap
    rw [Cuts.expect_comm]
    have e (t : ZMod p) : (fieldLaw p).expect (fun a=>chiRe (t-a))=0 := by
      rw [fieldLaw,FiniteLaw.expect_uniform]
      have hF : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
      rw [show (∑ a,chiRe (t-a))=0 from TraceMixing.sum_chi_sub hF t,zero_div]
    simp only [FiniteLaw.expect_mul_const,e,zero_mul,FiniteLaw.expect_const]

theorem parameter_energy (hp : p≠2) (a : Index) (h : ZMod p→ℝ) :
    l2sq (fun z=>(parameter a h z:ℂ))≤(p:ℝ)⁻¹*(fieldLaw p).expect (fun z=>h z^2) := by
  rw [field_l2sq_real]
  cases a with
  | inl i => exact characterMap_sq hp h
  | inr S =>
    simp only [parameter,mul_pow,FiniteLaw.expect_const_mul,rp_sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [←nrm_sq_expect]
    exact pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_center_le _ _) 2

theorem offset_sq (a : Index) (h : ZMod p→ℝ) :
    offset a h ^2≤(p:ℝ)⁻¹^2*(fieldLaw p).expect (fun z=>h z^2) := by
  cases a with
  | inl _ =>
    norm_num only [offset,zero_pow,OfNat.ofNat_ne_zero]
    exact mul_nonneg (sq_nonneg _) ((fieldLaw p).second_moment_nonneg _)
  | inr _ =>
    simp only [offset,mul_pow,neg_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs,nrm_sq_expect] using pow_le_pow_left₀ (abs_nonneg _) (abs_expect_le_nrm (fieldLaw p) h) 2

theorem real_analysis (hp : p≠2) (a : Index) (h : ZMod p→ℝ) (x : Fin 3→ZMod p) (hx : Function.Injective x) :
    (rawStarMap (roots a) h x:ℂ) =
      kerMap (StarMatrix.featKer pairs a) (fun z=>(parameter a h z:ℂ)) x+(offset a h:ℂ) := by
  cases a with
  | inl i => simp [roots,rawStarMap,StarMatrix.psi,StarMatrix.featKer,kerMap_vertKer,offset,parameter,characterMap]
  | inr S =>
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (pair_two S)
    have v := starMean_pair hp x (hx.ne hij)
    rw [←he] at v
    have e : rawStarMap S.val h x=rawStarMap S.val (center (fieldLaw p) h) x+offset (.inr S) h := by
      unfold rawStarMap center offset
      simp only [mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,starMean_expect_psi,v]
      ring
    have r : (rp p:ℂ)≠0 := rp_ne_zero
    change (rawStarMap S.val h x:ℂ)=_
    rw [e,Complex.ofReal_add]
    congr 1
    simp only [StarMatrix.featKer,kerMap_const_mul,parameter,Complex.ofReal_mul,Complex.ofReal_inv]
    unfold kerMap
    have pull (a b : ℂ) : a*((rp p:ℂ)*b)=(rp p:ℂ)*(a*b) := by ring
    simp_rw [pull]
    rw [←mul_sum]
    rw [inv_mul_cancel_left₀ r]
    exact (rawStarMap_ofReal _ _ _).symm

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
