module

public import Supplement.SelectedMiddleL20MidpointScalars
public import Supplement.SelectedMiddleL20PhysicalNonstar
public import Supplement.SelectedMiddleL20CollisionPrice
public import Supplement.SelectedMiddleL20Normalizer

/-! The published positive prime cap for every one of the 26 uniform
two-layer chamber records follows from the physical count variance and
the exhaustive nonstar and balanced collision bounds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.InfluenceGlue Sarkozy.L20Cap Sarkozy.SpectralD Sarkozy.BlockInputs
open Completions
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime]

private theorem row_checks : ∀ i : Fin 33, i.val<26 →
    Midpoint.majorant (1/((pieceStart i).sqrt:ℚ)) ≤ (params i .chamber).B*(1-40000/(pieceStart i:ℚ)) := by
  decide +kernel

omit [Fact p.Prime] in
private theorem variance_gate (i : Fin 33) (hi : i.val<26) (hX : pieceStart i≤ p) :
    Midpoint.price p/(1-40000/(p:ℝ))≤ ((params i .chamber).B:ℝ)/p := by
  have hA := MiddlePrimeInputs.pieceStart_ge i
  have hP : (16777216:ℝ)≤ p := by exact_mod_cast hA.trans hX
  have hp0 : 0<(p:ℝ) := by linarith
  have a0 : (0:ℝ)<pieceStart i := by exact_mod_cast (show 0<pieceStart i by omega)
  have hX' : (pieceStart i:ℝ)≤ p := by exact_mod_cast hX
  have hroot : (4096:ℕ)≤ (pieceStart i).sqrt := Nat.le_sqrt.mpr (by omega)
  have hroot' : (4096:ℝ)≤ (pieceStart i).sqrt := by exact_mod_cast hroot
  have hc : (↑(pieceStart i).sqrt:ℝ)≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.sqrt_le' _).trans hX)
  have hB : (0:ℝ)<(params i .chamber).B := by
    exact_mod_cast (by decide +kernel : ∀ j : Fin 33,0<(params j .chamber).B) i
  let R : ℝ := 1/((pieceStart i).sqrt:ℝ)
  have harg := Midpoint.scaled (p:=p) (hA.trans hX) (R:=R) (one_div_le_one_div_of_le (by norm_num) hroot')
    (one_div_le_one_div_of_le (by linarith) hc)
  have htab : Midpoint.majorant R ≤ ((params i .chamber).B:ℝ)*(1-40000/(pieceStart i:ℝ)) := by
    have h := Rat.cast_le (K:=ℝ).mpr (row_checks i hi)
    simpa [R,Midpoint.majorant,Midpoint.amplitude] using h
  have hd : 0<1-40000/(p:ℝ) := by have := (div_lt_one hp0).mpr (by linarith : (40000:ℝ)<p); linarith
  have hcut : 40000/(p:ℝ)≤ 40000/(pieceStart i:ℝ) := div_le_div_of_nonneg_left (by norm_num) a0 hX'
  have hfar : 1-40000/(pieceStart i:ℝ)≤1-40000/(p:ℝ) := by linarith
  have ha := harg.trans (htab.trans (mul_le_mul_of_nonneg_left hfar hB.le))
  rw [div_le_div_iff₀ hd hp0,mul_comm (Midpoint.price p)]
  exact ha

private theorem raw_centered (hp : 2^24≤ p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p))
    (hI : UpperPrime.Layer.Invariant cut v) (hc : ⟪Spectral.cutOne cut hn,v⟫_ℝ=0) :
    ⟪v,Spectral.cutOp cut hn v⟫_ℝ≤ 40000/(p:ℝ)*‖v‖^2 := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hZ : 9/10≤ Cx.Z0 cut hn := by
    rw [Cx.Z0,cross_size,normalizer h3 hn h6]
    exact mass_nine_tenths hp h3 h6 (weilBound_of_target w p (by omega))
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ)<9/10) hZ
  have co := (abs_le.mp (collision_bound (by omega) h3 w hn v)).1
  have hc' := mul_le_mul_of_nonneg_right (collision_price_le hp) (sq_nonneg ‖v‖)
  have hns := (abs_real_inner_le_norm v (Cx.nsOp cut hn v)).trans
    (mul_le_mul_of_nonneg_left (Cylinder.selected hp h3 w four hn v) (norm_nonneg _))
  rw [Cx.cutOp_eq_K0,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ hz,Cx.K0_expansion cut hn (by omega),
    hc,zero_smul,zero_add,inner_sub_right,inner_add_right,UpperPrime.Layer.star_centered cut hn v hI hc,zero_add]
  have p0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hr := mul_le_mul_of_nonneg_left hZ (show 0≤ 40000/(p:ℝ)*‖v‖^2 by positivity)
  have hbase : 0≤ (p:ℝ)⁻¹*‖v‖^2 := by positivity
  have hs := (le_abs_self _).trans hns
  apply le_trans _ hr
  simp only [div_eq_mul_inv] at hc' hs ⊢
  nlinarith only [co,hc',hs,hbase]

/-- Selected physical positive prime estimate on all 26 uniform pieces. -/
theorem uniform_upper (i : Fin 33) (hi : i.val<26) (hX : pieceStart i≤ p)
    (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) :
    MiddleCertificates.CutUpper (p:=p) cut (params i .chamber).B := by
  intro hn v
  have hp := (MiddlePrimeInputs.pieceStart_ge i).trans hX
  have hP : (16777216:ℝ)≤ p := by exact_mod_cast hp
  have p0 : 0<(p:ℝ) := by linarith
  let δ := Real.sqrt (Midpoint.price p)
  have hχ : 0≤ Midpoint.price p := by unfold Midpoint.price; positivity
  have hδ : δ^2=Midpoint.price p := Real.sq_sqrt hχ
  have hm (u) (hu : ⟪u,Spectral.cutOne cut hn⟫_ℝ=0) :
      |⟪u,Spectral.cutOp cut hn (Spectral.cutOne cut hn)⟫_ℝ|≤ δ*‖u‖ := by
    rw [←sub_zero ⟪_,_⟫_ℝ,←hu,←inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (Midpoint.selected (by omega) h3 w ao hn)) (norm_nonneg u)).trans_eq (mul_comm _ _))
  have H := UpperPrime.Layer.upper cut hn (δ:=δ) (ε:=40000/(p:ℝ))
    ((div_lt_one p0).mpr (by linarith)) hm (raw_centered hp h3 w four hn) v
  rw [hδ] at H
  exact H.trans (mul_le_mul_of_nonneg_right (add_le_add_right (variance_gate i hi hX) 1) (sq_nonneg _))

theorem uniform_of_lower (i : Fin 33) (hi : i.val<26) (hX : pieceStart i≤ p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) (hL : Lower i p) : AtPrime i .chamber p := by
  intro hn f; refine ⟨hL hn f,?_⟩
  have h := uniform_upper i hi hX h3 w ao four hn (l2Map (cut.halfLaw hn) f)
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

/-- The 26 uniform chamber records require only their negative side. -/
structure ChamberLowerTiltedEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val<26 → p%4=3 → pieceStart i≤ p → p<pieceStop i → L20.Lower i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26≤ i.val → p%4=3 → pieceStart i≤ p → p<pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤ p → p<pieceStop 32 → AtPrime 32 .layer p

theorem chamberCoherentEstimates_of_lower (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : ChamberLowerTiltedEstimates) : ChamberCoherentEstimates where
  chamber i p _ h3 hp hs := by
    by_cases hi : i.val<26
    · exact L20.uniform_of_lower i hi hp h3 w ao four (h.uniform i p hi h3 hp hs)
    · exact h.tilted i p (by omega) h3 hp hs
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
