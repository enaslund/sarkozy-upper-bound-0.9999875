module

public import Supplement.SelectedMiddleCoherentMarkedSlice

/-! The actual six half-labels, two private singleton insertions and four
core singleton insertions realize the generic slice estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV.CoherentDictionary
open Sarkozy.JointRows.StarOps (expect_finset_sum)
variable {p : ℕ} [Fact p.Prime]
noncomputable def pairCoords (b : PairT (ZMod p)) : Fin 2→ZMod p := ![b.val.1,b.val.2]
noncomputable def coreCoords (C : CoreT (ZMod p)) : Fin 4→ZMod p := C.val

theorem pairV_aggregate : (pairVKernel (p:=p))=aggregate pairCoords (1/Real.sqrt 2) := by
  funext b z; simp only [pairVKernel,aggregate,Fin.sum_univ_two,pairCoords,Matrix.cons_val_zero,Matrix.cons_val_one]; ring
theorem coreW_aggregate : (coreWKernel (p:=p))=aggregate coreCoords (1/2) := by
  funext C z; simp only [coreWKernel,aggregate,coreCoords]; ring

theorem single_pair (j : Fin 2) : (pairFeature {j} : PairT (ZMod p)→ZMod p→ℝ)=marked pairCoords j := by
  funext b z; simp only [pairFeature,marked,pairCoords,Sarkozy.SpectralD.StarMatrix.psi,prod_singleton]
theorem single_core (j : Fin 4) : (coreFeature {j} : CoreT (ZMod p)→ZMod p→ℝ)=marked coreCoords j := by
  funext C z; simp only [coreFeature,marked,coreCoords,Sarkozy.SpectralD.StarMatrix.psi,prod_singleton]

theorem feature_abs_core (S : Finset (Fin 4)) (C : CoreT (ZMod p)) (z : ZMod p) : |coreFeature S C z|≤1 :=
  Sarkozy.SpectralD.abs_prod_chiRe_le S C.val z
theorem feature_abs_pair (S : Finset (Fin 2)) (b : PairT (ZMod p)) (z : ZMod p) : |pairFeature S b z|≤1 :=
  Sarkozy.SpectralD.abs_prod_chiRe_le S ![b.val.1,b.val.2] z

theorem pair_free (hp : 2^45≤p) [Nonempty (PairT (ZMod p))] (S : Finset (Fin 2)) (hs : 2≤S.card)
    (F : ZMod p×ZMod p→ℝ) :
    nrm pairLaw (twoMap (pairFeature S) pairVKernel F) ≤ (3*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let A := fun i (b : PairT (ZMod p)) => evalStar S i (centerRight π F) (pairCoords b)
  have eq (b : PairT (ZMod p)) : twoMap (pairFeature S) pairVKernel F b=(Real.sqrt 2)⁻¹*(A 0 b+A 1 b) := by
    change (π.product π).expect (fun q => pairFeature S b q.1*pairVKernel b q.2*F q)=_
    rw [FiniteLaw.expect_product]
    have e (z : ZMod p) : π.expect (fun t => pairFeature S b z*pairVKernel b t*F (z,t))=
        (Real.sqrt 2)⁻¹*(pairFeature S b z*centerRight π F (z,b.val.1)+pairFeature S b z*centerRight π F (z,b.val.2)) := by
      simp only [mul_assoc,FiniteLaw.expect_const_mul]
      change pairFeature S b z*recOp π pairVKernel (fun t => F (z,t)) b=_
      rw [pairV_action]; dsimp only [centerRight,meanRight]; ring
    simp only [e,FiniteLaw.expect_const_mul,FiniteLaw.expect_add]; rfl
  have H (i : Fin 2) : nrm pairLaw (A i) ≤ ((1001/1000)*rad p)*nrm (π.product π) F := by
    obtain ⟨j,hj,hji⟩ := S.exists_mem_ne hs i
    apply (evalStar_pair hp S i j hj hji _).trans
    exact mul_le_mul_of_nonneg_left (centerRight_norm π π F) (by positivity [rad_pos (p:=p)])
  have ci : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
  rw [funext eq,nrm_smul,abs_of_nonneg (by positivity : (0:ℝ)≤(Real.sqrt 2)⁻¹)]
  apply (mul_le_mul (le_refl _) ((nrm_add_le _ _ _).trans (add_le_add (H 0) (H 1))) (nrm_nonneg _ _) (by positivity)).trans
  apply (mul_le_of_le_one_left (by positivity [rad_pos (p:=p),nrm_nonneg (π.product π) F]) ci).trans
  change _ ≤ _*nrm (π.product π) F
  nlinarith only [mul_nonneg (rad_pos (p:=p)).le (nrm_nonneg (π.product π) F)]

noncomputable def pair_slice (hp : 2^45≤p) (h3 : p%4=3) [Nonempty (PairT (ZMod p))] (j : Fin 2) :
    SliceApprox (p:=p) pairLaw (pairFeature {j}) pairVKernel 1 (5*rad p) := by
  have ci : |(1:ℝ)/Real.sqrt 2|≤1 := by rw [abs_of_nonneg (by positivity),one_div]; exact inv_le_one_of_one_le₀ (by norm_num)
  have base := markedApprox pairLaw (pairCoords (p:=p)) (1/Real.sqrt 2) j
    (show 0≤(1001/1000)*rad p by positivity [rad_pos (p:=p)])
    (show 0≤(1001/1000)*rad p by positivity [rad_pos (p:=p)])
    (fun g => by
      apply le_of_eq; apply congrArg Real.sqrt
      fin_cases j
      · exact pair_fst_expect (fun z => g z*g z)
      · exact pair_snd_expect (fun z => g z*g z))
    (fun i hi F => evalStar_pair hp {j} i j (mem_singleton_self _) hi.symm F)
    (fun F => by rw [←single_pair]; exact pair_raw hp h3 _ (singleton_nonempty _) F)
  rw [single_pair,pairV_aggregate]
  apply base.mono ci
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  apply (mul_le_of_le_one_left (by positivity [rad_pos (p:=p)]) ci).trans
  linarith only [(rad_pos (p:=p)).le]

noncomputable def core_slice (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) [Nonempty (CoreT (ZMod p))] (j : Fin 4) :
    SliceApprox (p:=p) coreLaw (coreFeature {j}) coreWKernel 1 (13*rad p) := by
  have base := markedApprox coreLaw (coreCoords (p:=p)) (1/2) j
    (show 0≤(41/10)*rad p by positivity [rad_pos (p:=p)]) (show 0≤(9/4)*rad p by positivity [rad_pos (p:=p)])
    (fun g => le_of_eq (core_coordinate_norm h3 j g))
    (fun i hi F => evalStar_core hp h3 {j} i j (mem_singleton_self _) hi.symm F)
    (fun F => by rw [←single_core]; exact core_raw hp h3 w _ (singleton_nonempty _) F)
  rw [single_core,coreW_aggregate]
  apply base.mono (by norm_num)
  simp only [Fintype.card_fin,Nat.cast_ofNat,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  linarith only [(rad_pos (p:=p)).le]

theorem marked_cases : ∀ sc∈dictionary39, ∀ s : Bool,
    ((privateSupport s sc.1)=univ ∨
      (2≤(coreSupport s sc.1).card ∧ ((privateSupport s sc.1)=∅ ∨ ∃ i : Fin 2, privateSupport s sc.1={i}))) ∧
    (2≤(coreSupport s sc.1).card ∨ ((privateSupport s sc.1)=univ ∧ ∃ i : Fin 4,coreSupport s sc.1={i})) := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
