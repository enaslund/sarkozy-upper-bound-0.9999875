module

public import Supplement.SelectedMiddleL20PhysicalRange
public import Supplement.SelectedUpperLayerTranslation
public import Supplement.SelectedMiddleRootTiltPhysicalIndividual

/-! Uniform positive chamber bounds reduce to the nonstar and collision
forms on translation-invariant, mean-zero vectors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.SpectralD Sarkozy.Recentering Sarkozy.L20Cap
open Sarkozy.Labellings Sarkozy.Variance.RootMarginal Sarkozy.PartV Sarkozy.BlockInputs
open scoped InnerProductSpace
open Completions
variable {p : ℕ} [Fact p.Prime]

private theorem chi_pos (hp : 4096≤p) : 0<chiBar (q p) (r p) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hq : 0<q p := by unfold q; positivity
  have hr : 0<r p := by unfold r; positivity
  have h := factors hp
  have ha := rootMarginal_aP_nonneg hq hr.le h.1
  have hu : 0<upsTimes (q p) (r p) := by unfold upsTimes; positivity
  have hu1 : 0<1-upsTimes (q p) (r p) := by have := h.1; linarith
  have hs : lowerProd (q p) (r p)≤1 := by
    unfold Sarkozy.Variance.RootMarginal.lowerProd
    have h0 := mul_le_mul (show 1-upsTimes (q p) (r p)≤1 by linarith)
      (show 1-upsTimes (q p) (r p)-16*q p≤1 by linarith) h.1.le zero_le_one
    have h1 := mul_le_mul h0 (show 1-24*aP (q p) (r p)≤1 by linarith) h.2.le (by norm_num)
    linarith
  have hu' : 0<upsPlus (q p) (r p) := by unfold upsPlus; positivity
  have hR : 1<Rp (q p) (r p) := by
    rw [Rp,lt_div_iff₀ (rootMarginal_lowerProd_pos hq h)]
    nlinarith only [hu',hs,sq_nonneg (upsPlus (q p) (r p))]
  have hd : 0< Dfull (q p) (r p) := by
    have hM : 0<DeltaMax (q p) (r p) := by unfold DeltaMax; positivity
    have h2 : 0<Delta2 (q p) (r p) := by unfold Delta2; positivity
    unfold Dfull; positivity
  have hl := rootMarginal_Llow_pos hq h
  exact lt_min (div_pos (sq_pos_of_pos (sub_pos.mpr hR)) (by linarith)) (div_pos (sq_pos_of_pos hd) (sq_pos_of_pos hl))

theorem selected_chiBar (hp : 4096≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    ‖Spectral.cutOp cut hn (Spectral.cutOne cut hn)-Spectral.cutOne cut hn‖^2≤chiBar (q p) (r p) := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  exact (selected_variance_identity h3 hn h6).trans_le
    (row_chiBar hp h3 h6 (weilBound_of_target w p (by omega)) ao)

noncomputable def threshold (i : Fin 33) (p : ℕ) : ℝ :=
  1-(p:ℝ)*chiBar (q p) (r p)/((params i .chamber).B:ℝ)

/-- A single unnormalized, one-sided Rayleigh bound on the indicated
subspace. Neither the constant part nor the star part enters this input. -/
def InvariantBound (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p)),
    UpperPrime.Layer.Invariant cut v → ⟪Spectral.cutOne cut hn,v⟫_ℝ=0 →
    ⟪v,Cx.nsOp cut hn v-Cx.collOp cut hn v⟫_ℝ ≤ threshold i p * ‖v‖^2 * Cx.Z0 cut hn

theorem upper_of_invariant (i : Fin 33) (hp : 4096≤p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) (h : InvariantBound i p) :
    MiddleCertificates.CutUpper (p:=p) cut (params i .chamber).B := by
  have hB : (0:ℝ)<((params i .chamber).B:ℝ) := by
    exact_mod_cast (by decide +kernel : ∀ j : Fin 33,0<(params j .chamber).B) i
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hχ := chi_pos hp
  have hth : threshold i p<1 := by
    unfold threshold; exact sub_lt_self _ (div_pos (mul_pos hp0 hχ) hB)
  intro hn v
  have hz : 0<Cx.Z0 cut hn := mul_pos (by positivity) (cut.cutZ_pos hn)
  let δ := Real.sqrt (chiBar (q p) (r p))
  have hδ : δ^2=chiBar (q p) (r p) := Real.sq_sqrt hχ.le
  have hm (u) (hu : ⟪u,Spectral.cutOne cut hn⟫_ℝ=0) :
      |⟪u,Spectral.cutOp cut hn (Spectral.cutOne cut hn)⟫_ℝ| ≤ δ*‖u‖ := by
    rw [←sub_zero ⟪_,_⟫_ℝ,←hu,←inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (selected_chiBar hp h3 w ao hn)) (norm_nonneg u)).trans_eq (mul_comm _ _))
  have hc (u) (hI : UpperPrime.Layer.Invariant cut u) (hu : ⟪Spectral.cutOne cut hn,u⟫_ℝ=0) :
      ⟪u,Spectral.cutOp cut hn u⟫_ℝ ≤ threshold i p*‖u‖^2 := by
    rw [Cx.cutOp_eq_K0,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ hz,
      Cx.K0_expansion cut hn (by omega),hu,zero_smul,zero_add,inner_sub_right,inner_add_right,
      UpperPrime.Layer.star_centered cut hn u hI hu,zero_add,←inner_sub_right]
    exact h hn u hI hu
  have H := UpperPrime.Layer.upper cut hn hth hm hc v
  rw [hδ,threshold,sub_sub_cancel] at H
  convert H using 1; field_simp

def Lower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : (Half→ZMod p)→ℝ),
    -((params i .chamber).g*(Real.sqrt p)⁻¹)*nrm (cut.halfLaw hn) f^2 ≤
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (wKer cut hn (weight p (Selected.root i))) f f

theorem uniform_cap (i : Fin 33) (hi : i.val<26) (hp : pieceStart i≤p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) (hL : Lower i p) (hI : InvariantBound i p) : AtPrime i .chamber p := by
  intro hn f; refine ⟨hL hn f,?_⟩
  have hp' := (MiddlePrimeInputs.pieceStart_ge i).trans hp
  have h := upper_of_invariant i (by omega) h3 w ao hI hn (l2Map (cut.halfLaw hn) f)
  rw [(Spectral.cutOp_form cut hn f f).1,norm_l2Map_sq] at h
  have hr : Selected.root i = .uniform := by unfold Selected.root pieceRoot; simp only [hi, ↓reduceIte]
  rw [hr]
  have hk : wKer (F:=ZMod p) cut hn (weight p .uniform)=fun x y => cut.cutK x y/cut.cutZ hn := by
    funext x y; simp only [wKer,weight,one_mul]
    change _ / (cut.cutZ hn*(graphLaw cut.G hn).expect (fun _ => (1:ℝ)))=_
    rw [FiniteLaw.expect_const,mul_one]
  rw [hk,nrm_sq_expect]; exact h

end Sarkozy.RecordInduction.MiddleRoot.L20

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

/-- Twenty-six uniform chamber lower bounds and invariant nonstar/collision
bounds, seven tilted chambers, and the final coherent layer. -/
structure InvariantChamberEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val<26 → p%4=3 → pieceStart i≤p → p<pieceStop i →
    L20.Lower i p ∧ L20.InvariantBound i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p%4=3 → pieceStart i≤p → p<pieceStop i →
    AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem chamberCoherentEstimates_of_invariant (w : Target.Weil) (ao : Target.AhlgrenOno)
    (h : InvariantChamberEstimates) : ChamberCoherentEstimates where
  chamber i p _ h3 hp hs := by
    by_cases hi : i.val<26
    · exact L20.uniform_cap i hi hp h3 w ao (h.uniform i p hi h3 hp hs).1 (h.uniform i p hi h3 hp hs).2
    · exact h.tilted i p (by omega) h3 hp hs
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
