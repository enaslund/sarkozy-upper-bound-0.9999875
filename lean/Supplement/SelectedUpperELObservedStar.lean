module

public import Supplement.SelectedUpperELObservedMatrix
public import Supplement.SelectedUpperELStarKernel
public import Supplement.SelectedUpperChamberSchur

/-! Star-form bounds for the two observations of the physical EL22 law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Observed

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators ComplexConjugate InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem star_bilinear (b : Bool) (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (g : (Site → ZMod p) → ℂ) (hg : Observable (sites b) g) :
    ‖bil (D.halfLaw hne).weight (cent (D.halfLaw hne).weight g) (Spectral.starKer D)
      (cent (D.halfLaw hne).weight g)‖ ≤ rp p * ((price b:ℝ)*(1001/1000)+1400*rp p) *
       (∑ x, (D.halfLaw hne).weight x*‖g x‖^2) := by
  let μ := (D.halfLaw hne).weight
  let A := featAdj μ Frame.pairs g
  let G := ∑ x, μ x*‖g x‖^2
  let E := ∑ i,l2sq (A i)
  let H := ∑ i,l2sq (ObservedBlocks.drop (Visible (sites b)) A i)
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hG : 0 ≤ G := sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hΓ : 1+(Frame.featurePrice:ℝ)*rp p ≤ 1001/1000 := by
    have h : rp p ≤ 1/8388608 := FE.rate hp
    norm_num [Frame.featurePrice]
    linarith only [h]
  have hE : E ≤ (1001/1000)*G := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hΓ hG)
    apply sum_l2sq_adj_le μ h0 (StarMatrix.featKer Frame.pairs) A g (by positivity)
      (meanC_featAdj μ Frame.pairs g) (featKer_adjoint μ Frame.pairs g)
    intro h hh
    simp only [featKer_eq_features]
    exact Frame.synthesis hp hp3 hW hne h hh
  have hH : H ≤ (3060/(p:ℝ))*G := by
    have hcard : Fintype.card Frame.Index=180 := by
      change Fintype.card (Site ⊕ Frame.pairs)=180
      rw [Fintype.card_sum,half_card,Fintype.card_coe,Frame.pairs_card]
      rfl
    calc H ≤ ∑ _i : Frame.Index, (17/(p:ℝ))*G := by
           apply sum_le_sum
           intro i _
           by_cases hi : Visible (sites b) i
           · simp only [ObservedBlocks.drop,ite_eq_left hi,l2sq,Pi.zero_apply,norm_zero,ne_eq,
               OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,mul_zero]
             positivity
           · simpa only [ObservedBlocks.drop,ite_eq_right hi] using hidden_adjoint hp hp3 hW hne _ g hg i hi
         _ = _ := by rw [sum_const,card_univ,hcard,nsmul_eq_mul]; push_cast; ring
  have hsE : √E ≤ 2*√G := (Real.sqrt_le_iff).mpr ⟨by positivity,by
    rw [mul_pow,Real.sq_sqrt hG]
    exact hE.trans (mul_le_mul_of_nonneg_right (by norm_num) hG)⟩
  have hsH : √H ≤ 56*rp p*√G := (Real.sqrt_le_iff).mpr ⟨by positivity,by
    rw [mul_pow,mul_pow,Real.sq_sqrt hG,rp_sq]
    exact hH.trans (mul_le_mul_of_nonneg_right (by rw [div_eq_mul_inv]; gcongr; norm_num) hG)⟩
  have hprice : 0 ≤ (price b:ℝ) := by cases b <;> norm_num [price]
  have raw0 := (Rat.cast_nonneg (K:=ℝ)).mpr Frame.rawPrice_nonneg
  have raw6 : (Frame.rawPrice:ℝ) ≤ 6 := by norm_num [Frame.rawPrice]
  have hcross := mul_le_mul (mul_le_mul (by linarith only [raw6] : 2*(Frame.rawPrice:ℝ) ≤ 2*6) hsE
    (Real.sqrt_nonneg _) (by norm_num)) hsH (Real.sqrt_nonneg _) (by positivity)
  have h := ObservedBlocks.block_bound (Visible (sites b)) (by omega) hp3 (M0 p) (M1 p)
    hprice raw0 (visible_norm b hp3) (Frame.matrix_norm p hp3) A (meanC_featAdj μ Frame.pairs g)
  have bound : ‖blockForm (M0 p) (M1 p) A A‖ ≤ ((price b:ℝ)*(1001/1000)+1400*rp p)*G := by
    apply h.trans
    change (price b:ℝ)*E + 2*(Frame.rawPrice:ℝ)*√E*√H ≤ _
    apply (add_le_add (mul_le_mul_of_nonneg_left hE hprice) hcross).trans
    calc _ = (price b:ℝ)*(1001/1000)*G+1344*rp p*(√G*√G) := by ring
         _ ≤ _ := by rw [Real.mul_self_sqrt hG]; nlinarith only [mul_nonneg hr hG]
  have hker : Spectral.starKer (p:=p) D = starPart (Frame.sign p) (Frame.left p) (Frame.right p) Frame.pairs :=
    funext fun x => funext fun y => Frame.star_kernel x y
  rw [hker,starPart_factor (by omega) hp3 (D.halfLaw hne).weight h1 hinv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound hr

theorem star_form (b : Bool) (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (F : (Site → ZMod p) → ℝ)
    (hF : Observable (sites b) (fun x => (F x:ℂ)))
    (hcenter : ⟪Spectral.cutOne D hne,InfluenceGlue.l2Map (D.halfLaw hne) F⟫_ℝ=0) :
    |⟪InfluenceGlue.l2Map (D.halfLaw hne) F,Spectral.starOp D hne (InfluenceGlue.l2Map (D.halfLaw hne) F)⟫_ℝ| ≤
      rp p*((price b:ℝ)*(1001/1000)+1400*rp p)*‖InfluenceGlue.l2Map (D.halfLaw hne) F‖^2 := by
  let μ := D.halfLaw hne
  let g := fun x => (F x:ℂ)
  have hzero : muE μ.weight g=0 := by
    change ⟪InfluenceGlue.l2Map μ (fun _ => 1),InfluenceGlue.l2Map μ F⟫_ℝ=0 at hcenter
    rw [InfluenceGlue.inner_l2Map] at hcenter
    simp only [one_mul,FiniteLaw.expect] at hcenter
    unfold muE
    dsimp only [g]
    exact_mod_cast hcenter
  have hc : cent μ.weight g = g := by funext x; simp [cent,hzero]
  have hid : bil μ.weight g (Spectral.starKer D) g = (⟪InfluenceGlue.l2Map μ F,
      Spectral.starOp D hne (InfluenceGlue.l2Map μ F)⟫_ℝ:ℂ) := by
    change _ = (⟪_,Spectral.kernelOp μ _ (InfluenceGlue.l2Map μ F)⟫_ℝ:ℂ)
    rw [Spectral.inner_l2Map_kernelOp,Cuts.kernelForm_apply]
    unfold bil FiniteLaw.expect
    simp only [g,Complex.conj_ofReal,mul_sum]
    push_cast
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  have h := star_bilinear b hp hp3 hW hne g hF
  change ‖bil μ.weight (cent μ.weight g) (Spectral.starKer D) (cent μ.weight g)‖ ≤ _ at h
  rw [hc,hid,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [g,Complex.norm_real,Real.norm_eq_abs,sq_abs,InfluenceGlue.norm_l2Map_sq,FiniteLaw.expect] using h

end Sarkozy.RecordInduction.UpperPrime.EL.Observed
