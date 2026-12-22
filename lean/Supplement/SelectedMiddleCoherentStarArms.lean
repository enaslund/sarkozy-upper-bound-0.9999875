module

public import Supplement.SelectedMiddleCoherentPhysicalSlices
public import Supplement.SelectedMiddleCoherentPureRankStar

/-! Sharp and residual triple-arm estimates on each physical support of the
coherent chamber dictionary. Aligned Z–V and W–E arms can have a literal
diagonal. The crossed W–V arm always contains a free marked coordinate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV.CoherentDictionary
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime]
noncomputable def arm (s : Bool) (S : Support) (L : CoreT (ZMod p)→ZMod p→ℝ) (P : PairT (ZMod p)→ZMod p→ℝ) :=
  triple (coreFeature (coreSupport s S)) (pairFeature (privateSupport s S)) L P
/-- The E coordinate is placed second so that both aligned W–E exceptions
are expressed using the same diagonal convention as the Z–V arms. -/
noncomputable def rotatedWE (s : Bool) (S : Support) (x : Full p) (q : Triple (ZMod p)) :=
  triple (pairFeature (privateSupport s S)) (coreFeature (coreSupport s S)) pairEKernel coreWKernel (x.2,x.1) q

theorem rotatedWE_eq (s : Bool) (S : Support) (x : Full p) (q : Triple (ZMod p)) :
    rotatedWE s S x q=arm s S coreWKernel pairEKernel x (flip q) := by
  unfold rotatedWE arm triple withArm flip; ring

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def zv_approx (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (sc) (hs : sc∈dictionary39) (s : Bool) :
    DiagonalApprox (fullLaw p) (arm s sc.1 zCore pairVKernel) (26/100) (28*rad p) := by
  let π := fieldLaw p
  let C := coreSupport s sc.1
  let B := privateSupport s sc.1
  let v := pairFeature (p:=p) B
  have hV (F : ZMod p→ℝ) : nrm pairLaw (recOp π pairVKernel F)≤1*nrm π F := by rw [one_mul]; exact pairV_norm F
  have hZ := coreZKernel_norm_full w h3 (show 2^40≤p by omega)
  have r := (rad_pos (p:=p)).le
  apply Classical.choice
  rcases (marked_cases sc hs s).1 with P|⟨hC,P⟩
  · refine ⟨?_⟩
    have hB : 2≤B.card := by dsimp [B]; rw [P]; decide
    apply DiagonalApprox.ofSmall _ _ (by norm_num)
    intro F
    have h := triple_right_norm coreLaw pairLaw π (coreFeature C) v zCore pairVKernel (feature_abs_core C)
      (show 0≤3*rad p by positivity) (by norm_num : (0:ℝ)≤1001/1000) (pair_free hp B hB) hZ F
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [r]) (nrm_nonneg _ _))
  · refine ⟨?_⟩
    have R : SliceApprox pairLaw v pairVKernel 1 (5*rad p) := by
      apply Classical.choice
      rcases P with e|⟨j,e⟩
      · refine ⟨?_⟩
        have h : v=fun _ _ => 1 := by funext b z; simp only [v,B,e,pairFeature,Sarkozy.SpectralD.StarMatrix.psi,prod_empty]
        rw [h]; exact (SliceApprox.pure pairLaw pairVKernel hV).mono le_rfl (by positivity)
      · refine ⟨?_⟩
        dsimp only [v,B]; rw [e]; exact pair_slice hp h3 j
    have H := arm_approx coreLaw pairLaw (fun c q => coreFeature C c q.1*zCore c q.2) v pairVKernel
      zero_le_one (show 0≤25*rad p by positivity) (show 0≤5*rad p by positivity)
      (rawZ_residual hp h3 w four C hC) (feature_abs_pair B) hV R
    apply H.mono
    · exact (le_of_eq (mul_one _)).trans (zCoefficient_abs hp C)
    · have m := mul_le_mul_of_nonneg_right (zCoefficient_abs hp C) (show 0≤5*rad p by positivity)
      linarith only [m,r]

noncomputable def we_approx (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (sc) (hs : sc∈dictionary39) (s : Bool) :
    DiagonalApprox (fullLaw p) (rotatedWE s sc.1) 1 (17*rad p) := by
  let π := fieldLaw p
  let C := coreSupport s sc.1
  let B := privateSupport s sc.1
  let U := pairFeature (p:=p) B
  let V := coreFeature (p:=p) C
  let T := triple U V pairEKernel coreWKernel
  have r := (rad_pos (p:=p)).le
  have hW (F : ZMod p→ℝ) : nrm coreLaw (recOp π coreWKernel F)≤1*nrm π F := by rw [one_mul]; exact coreW_norm h3 F
  have hE (F : ZMod p→ℝ) : nrm pairLaw (recOp π pairEKernel F)≤1*nrm π F := by rw [one_mul]; exact pairE_norm (by omega) F
  apply DiagonalApprox.prodComm coreLaw pairLaw T
  apply Classical.choice
  rcases (marked_cases sc hs s).2 with hC|⟨hB,j,hC⟩
  · refine ⟨?_⟩
    apply DiagonalApprox.ofSmall _ _ zero_le_one; intro F
    have h := triple_right_norm pairLaw coreLaw π U V pairEKernel coreWKernel (feature_abs_pair B)
      (show 0≤9*rad p by positivity) zero_le_one (rawW_bound hp h3 C hC) hE F
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [r]) (nrm_nonneg _ _))
  · refine ⟨?_⟩
    have A (F : ZMod p×ZMod p→ℝ) : nrm pairLaw (fun y => recOp (π.product π) (fun y q => U y q.1*pairEKernel y q.2) F y-1*literalMean F)≤(4*rad p)*nrm (π.product π) F := by
      dsimp only [U,B]; rw [hB,one_mul]; exact rawE_residual hp h3 four F
    have R : SliceApprox coreLaw V coreWKernel 1 (13*rad p) := by dsimp only [V,C]; rw [hC]; exact core_slice hp h3 w j
    have H := arm_approx pairLaw coreLaw (fun y q => U y q.1*pairEKernel y q.2) V coreWKernel
      zero_le_one (show 0≤4*rad p by positivity) (show 0≤13*rad p by positivity) A (feature_abs_core C) hW R
    apply H.mono <;> norm_num; linarith

theorem ze_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (S : Support) (s : Bool) (F : Triple (ZMod p)→ℝ) :
    nrm (fullLaw p) (recOp (tripleLaw (fieldLaw p)) (arm s S zCore pairEKernel) F) ≤ (1001/1000)*nrm (tripleLaw (fieldLaw p)) F := by
  have h := triple_fixed coreLaw pairLaw (fieldLaw p) (coreFeature (coreSupport s S)) (pairFeature (privateSupport s S))
    zCore pairEKernel (feature_abs_core _) (feature_abs_pair _) (by norm_num : (0:ℝ)≤1001/1000) zero_le_one
    (coreZKernel_norm_full w h3 (by omega)) (fun F => by rw [one_mul]; exact pairE_norm (by omega) F) F
  rw [mul_one] at h; exact h

theorem wv_bound (hp : 2^45≤p) (h3 : p%4=3) (sc) (hs : sc∈dictionary39) (s : Bool) (F : Triple (ZMod p)→ℝ) :
    nrm (fullLaw p) (recOp (tripleLaw (fieldLaw p)) (arm s sc.1 coreWKernel pairVKernel) F) ≤ (9*rad p)*nrm (tripleLaw (fieldLaw p)) F := by
  let π := fieldLaw p
  let C := coreSupport s sc.1
  let B := privateSupport s sc.1
  have r := (rad_pos (p:=p)).le
  rcases (marked_cases sc hs s).2 with hC|⟨e,_⟩
  · have h := withArm_norm coreLaw pairLaw π (fun c q => coreFeature C c q.1*coreWKernel c q.2)
      (pairFeature B) pairVKernel (feature_abs_pair B) (show 0≤9*rad p by positivity) zero_le_one
      (rawW_bound hp h3 C hC) (fun F => by rw [one_mul]; exact pairV_norm F) F
    rw [mul_one] at h; exact h
  · have b : 2≤B.card := by dsimp only [B]; rw [e]; decide
    have h := triple_right_norm coreLaw pairLaw π (coreFeature C) (pairFeature B) coreWKernel pairVKernel (feature_abs_core C)
      (show 0≤3*rad p by positivity) zero_le_one (pair_free hp B b) (fun F => by rw [one_mul]; exact coreW_norm h3 F) F
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [r]) (nrm_nonneg _ _))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
