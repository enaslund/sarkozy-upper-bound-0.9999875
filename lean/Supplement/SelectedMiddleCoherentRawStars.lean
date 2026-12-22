module

public import Supplement.SelectedMiddleCoherentModulation
public import Sarkozy.PositiveRoots.CoherentProductActual
public import Sarkozy.Cuts.Envelope

/-! On the independent chamber the raw core character synthesis splits
orthogonally in its field input. Weil controls the invariant part pointwise,
and the translation-invariant core gives unit price on the centered part. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]
noncomputable def coreFeature (S : Finset (Fin 4)) (C : CoreT (ZMod p)) (z : ZMod p) := StarMatrix.psi S z C.val
noncomputable def pairFeature (S : Finset (Fin 2)) (b : PairT (ZMod p)) (z : ZMod p) := StarMatrix.psi S z ![b.val.1,b.val.2]

theorem core_raw (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) [Nonempty (CoreT (ZMod p))]
    (S : Finset (Fin 4)) (hs : S.Nonempty) (F : ZMod p→ℝ) :
    nrm coreLaw (recOp (fieldLaw p) (coreFeature S) F) ≤ ((9/4)*rad p)*nrm (fieldLaw p) F := by
  let π := fieldLaw p
  let f := center π F
  let m := fun C : CoreT (ZMod p) => starMean S C.val
  have e : recOp π (coreFeature S) F=fun C => rawStarMap S f C.val+π.expect F*m C := by
    funext C
    simp only [recOp,coreFeature,rawStarMap,f,center,m,mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,π,starMean_expect_psi]
    ring
  have h₁ := core_rawStar_mean_zero_norm h3 S hs f (expect_center π F)
  have h₂ : nrm coreLaw m≤(201/100)*rad p :=
    Cuts.nrm_le_of_abs_le coreLaw (coreMeanCap_nonneg (p:=p)) (core_starMean_le_cap w (by omega) hs)
  rw [e]; apply (nrm_add_le _ _ _).trans; rw [nrm_smul]
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans
  change rad p*nrm π f+|π.expect F| *((201/100)*rad p)≤_
  have py := nrm_sq_decomp π F
  have cs : (nrm π f + (201/100)*|π.expect F|)^2 ≤ ((9/4)*nrm π F)^2 := by
    change nrm π F^2=π.expect F^2+nrm π f^2 at py
    nlinarith only [sq_nonneg ((201/100)*nrm π f-|π.expect F|),sq_abs (π.expect F),py,sq_nonneg (nrm π F)]
  have H := le_of_sq_le_sq cs (mul_nonneg (by norm_num : (0:ℝ)≤9/4) (nrm_nonneg _ _))
  calc _ = rad p*(nrm π f+(201/100)*|π.expect F|) := by ring
       _ ≤ rad p*((9/4)*nrm π F) := mul_le_mul_of_nonneg_left H (rad_pos (p:=p)).le
       _ = _ := by ring

theorem pair_raw (hp : 2^45≤p) (h3 : p%4=3) [Nonempty (PairT (ZMod p))]
    (S : Finset (Fin 2)) (hs : S.Nonempty) (F : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) (pairFeature S) F) ≤ ((1001/1000)*rad p)*nrm (fieldLaw p) F := by
  have h := private_rawStar_map_sq h3 S hs F
  have h₁ : nrm pairLaw (recOp (fieldLaw p) (pairFeature S) F) ≤ privateStarPrice p*nrm (fieldLaw p) F := by
    apply le_of_sq_le_sq _ (mul_nonneg privateStarPrice_nonneg (nrm_nonneg _ _))
    rw [nrm_sq_expect,mul_pow]; exact h
  apply h₁.trans; apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  rw [privateStarPrice,rad_sq,Real.sqrt_sq (rad_pos (p:=p)).le]
  apply mul_le_mul_of_nonneg_right _ (rad_pos (p:=p)).le
  apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num,?_⟩
  have n : (2^45:ℝ)≤p := by exact_mod_cast hp
  rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith only [n])]
  linarith only [n]

/-- All twelve queried core/private labels retain their prescribed placements. -/
theorem support_classes : ∀ sc∈Sarkozy.PartV.CoherentDictionary.dictionary39,
    (coreSupport true sc.1).Nonempty ∧ (coreSupport false sc.1).Nonempty ∧
    (if pureCore sc.1 then privateSupport true sc.1=∅ ∧ privateSupport false sc.1=∅ ∧
      2≤(coreSupport true sc.1).card ∧ 2≤(coreSupport false sc.1).card
    else (privateSupport true sc.1).Nonempty ∧ (privateSupport false sc.1).Nonempty) := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
