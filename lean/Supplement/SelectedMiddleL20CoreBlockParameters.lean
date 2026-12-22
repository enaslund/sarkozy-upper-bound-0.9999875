module

public import Supplement.SelectedMiddleL20PrivateBlockNorm
public import Sarkozy.PositiveRoots.CoherentMassMoment

/-! The physical Z norm and the mass-vector variation for the protected core block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))]

noncomputable def zSquared (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  coreLaw.expect (fun C : CoreT (ZMod p) => (fieldLaw p).expect (fun z => coreZKernel C.val z^2))/((p:ℝ)-1)

theorem zSquared_nonneg : 0≤zSquared p := by
  have h1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_le
  exact div_nonneg (coreLaw.expect_nonneg fun _ => (fieldLaw p).second_moment_nonneg _) (by linarith)

theorem physical_Z_norm (h3 : p%4=3) (f : ZMod p→ℝ) :
    nrm coreLaw (recOp (fieldLaw p) (fun C : CoreT (ZMod p) => coreZKernel C.val) f)≤
      Real.sqrt (zSquared p)*nrm (fieldLaw p) f := by
  let μ := fieldLaw p
  let h := center μ f
  have hf : μ.expect h=0 := expect_center _ _
  have he := coreKernel_mean_zero_norm_sq (JointRows.PaleyGauss.chi_neg_one h3)
    (fun C : CoreT (ZMod p) => coreZKernel C.val) coreZKernel_affine (fun C => coreZKernel_mean_zero C.val) h hf
  rw [ZMod.card] at he
  have H : nrm coreLaw (recOp μ (fun C : CoreT (ZMod p) => coreZKernel C.val) h)≤
      Real.sqrt (zSquared p)*nrm μ h :=
    nrm_le_of_sq_le _ _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt zSquared_nonneg]; exact he.le)
  have ec := recOp_center_of_row_mean_zero μ (fun C : CoreT (ZMod p) => coreZKernel C.val) (fun C => coreZKernel_mean_zero C.val) f
  change _=recOp μ _ f at ec
  change nrm coreLaw (recOp μ _ f)≤_
  rw [←ec]
  exact H.trans (mul_le_mul_of_nonneg_left (nrm_center_le μ f) (Real.sqrt_nonneg _))

/-- Converts a bound for the actual first moment into the paper's g_z bound.
A nonnegative discarded square is the only loss. -/
theorem zSquared_le_of_mean (h3 : p%4=3) {m : ℝ}
    (hm : coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val-1) ≤ m) :
    zSquared p≤(1+(14/15:ℝ)*m)/(1-(p:ℝ)⁻¹) := by
  have p1 : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hp : (0:ℝ)<p := by linarith
  have h1 : 0<(p:ℝ)-1 := by linarith
  have hbase (C : CoreT (ZMod p)) : (fieldLaw p).expect (fun z => coreZKernel C.val z^2)≤
      (p:ℝ)*(1+(14/15:ℝ)*(Kbar C.val-1)) := by
    rw [coreZKernel_second_moment h3 C]
    nlinarith only [mul_nonneg hp.le (sq_nonneg (Kbar C.val-1))]
  have he := coreLaw.expect_mono hbase
  simp only [FiniteLaw.expect_const_mul,FiniteLaw.expect_add,FiniteLaw.expect_const] at he
  unfold zSquared
  have e : (1+(14/15:ℝ)*m)/(1-(p:ℝ)⁻¹)=((p:ℝ)*(1+(14/15:ℝ)*m))/((p:ℝ)-1) := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (he.trans (by gcongr)) h1.le

noncomputable def dKappa (p : ℕ) :=
  Real.sqrt ((5*(p:ℝ)⁻¹+34*(p:ℝ)⁻¹*rp p+11*(p:ℝ)⁻¹^3)/Variance.RootMarginal.Z4 ((p:ℝ)⁻¹))+2*(p:ℝ)⁻¹

theorem Kbar_variation (h3 : p%4=3) (h7 : 7<p) (ao : Target.AhlgrenOno) :
    nrm coreLaw (fun C : CoreT (ZMod p) => Kbar C.val-1)≤dKappa p := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hr : rp p*Real.sqrt p=1 := by unfold rp; apply inv_mul_cancel₀; positivity
  have hs := core_softW_second_moment h3 h7 ao hr
  simp only [one_div] at hs
  rw [←nrm_sq_expect] at hs
  have hsoft := Real.le_sqrt_of_sq_le hs
  have hn : nrm (coreLaw (F:=ZMod p)) (fun _ => 2/(p:ℝ))=2/(p:ℝ) := by
    simpa only [mul_one,nrm_one,abs_of_nonneg (by positivity : 0≤2/(p:ℝ))] using nrm_smul (coreLaw (F:=ZMod p)) (2/(p:ℝ)) (fun _ => 1)
  rw [funext (Kbar_softW (by omega : p≠2))]
  apply (nrm_add_le _ _ _).trans
  rw [hn,dKappa,div_eq_mul_inv]; linarith

noncomputable def dA (p : ℕ) := ((2+eta p+16*(p:ℝ)⁻¹)*dKappa p+15*(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)

theorem mass_variation [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (h7 : 7<p) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    nrm coreLaw (fun C : CoreT (ZMod p) => rmass C-1)≤dA p := by
  have hη (C : CoreT (ZMod p)) : |Kbar C.val-1|≤eta p := by
    simpa only [ZMod.card,eta] using Kbar_dev (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
      (weilBound_of_target w p (by omega)) C.property.1
  simpa only [dA,ZMod.card] using PositiveRoots.nrm_rmass_sub_one_le (JointRows.PaleyGauss.chi_neg_one h3) hη (Kbar_variation h3 h7 ao)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
