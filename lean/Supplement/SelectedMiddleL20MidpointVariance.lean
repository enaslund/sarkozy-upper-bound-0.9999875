module

public import Supplement.SelectedMiddleL20MidpointDeviation

/-! Squared fluctuation of the physical chamber row with midpoint
centering of the deletion ranges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
open Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.Cuts
open Sarkozy.Variance Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]

noncomputable def moment (q r : ℝ) : ℝ := (5*q+34*q*r+11*q^3)/Z4 q

noncomputable def price (p : ℕ) : ℝ :=
  (slope (q p) (r p)*Real.sqrt (moment (q p) (r p))+offset (q p) (r p))^2 /
    Sarkozy.Variance.RootMarginal.lowerProd (q p) (r p)^2

private theorem normalize {S : Type*} [Fintype S] (μ : FiniteLaw S) (s : S→ℝ) {c L D : ℝ}
    (hL : 0<L) (he : L≤ μ.expect s) (hd : μ.expect (fun x => (s x-c)^2)≤ D^2) :
    μ.expect (fun x => (s x/μ.expect s-1)^2)≤ D^2/L^2 := by
  have hm := hL.trans_le he
  have hc : μ.expect (fun x => (s x-c)^2)=μ.expect (fun x => s x^2)-2*c*μ.expect s+c^2 := by
    calc _ = μ.expect (fun x => (s x^2-(2*c)*s x)+c^2) := μ.expect_congr (fun x => by ring)
         _ = _ := by rw [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,FiniteLaw.expect_const]
  rw [hc] at hd
  have hvar : μ.expect (fun x => (s x-μ.expect s)^2)≤ D^2 := by
    rw [μ.expect_sq_sub_mean]; nlinarith only [hd,sq_nonneg (μ.expect s-c)]
  calc _ = μ.expect (fun x => (s x-μ.expect s)^2)*(μ.expect s^2)⁻¹ := by
         rw [←FiniteLaw.expect_mul_const]; apply μ.expect_congr
         intro x; field_simp [hm.ne']
       _ ≤ D^2 / μ.expect s^2 := by rw [div_eq_mul_inv]; gcongr
       _ ≤ D^2/L^2 := by gcongr

/-- A midpoint bound for the Section 22 normalized row on its source law. -/
theorem row [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h3 : p%4=3) (hp : 4096≤ p) (h6 : 6≤ Fintype.card (ZMod p))
    (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno) :
    nrm (halfLaw h6) (fun x : Space p => recOp (halfLaw h6) (cutT h6) (fun _ => 1) x-1)^2≤ price p := by
  let μ := halfLaw (F:=ZMod p) h6
  let b : PairT (ZMod p) := Classical.choice inferInstance
  have hP : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hq : 0<q p := by unfold q; positivity
  have hr : 0≤ r p := by unfold r; positivity
  have hA := rootMarginal_aP_nonneg hq hr (factors hp).1
  have hroot : r p*Real.sqrt p=1 := one_div_mul_cancel (Real.sqrt_pos.mpr hP).ne'
  have ho := PositiveRoots.CoherentFrame.core_softW_second_moment h3 (by omega) ao hroot
  have hM : μ.expect (fun x => (character x)^2)≤ moment (q p) (r p) :=
    (halfLaw_core_marginal h6 _).trans_le ho
  have ha : 0≤ slope (q p) (r p) := by unfold slope; positivity
  have hb : 0≤ offset (q p) (r p) := by unfold offset; positivity
  have hd := rootMarginal_sq_le_of_pointwise μ ha hb (pointwise h3 hp w b) (Real.sqrt_le_sqrt hM)
  have he := μ.const_le_expect (fun x => (count_range hp h3 w b x).1)
  have H := normalize μ (statistic b) (rootMarginal_lowerProd_pos hq (factors hp)) he hd
  rw [nrm_sq_expect]
  exact (μ.expect_congr (fun x => by rw [statistic_row h3 h6 b (odd_pos h3 hp w b) x])).trans_le H

/-- The same midpoint variance bound on the selected Hilbert-space cut. -/
theorem selected (hp : 4096≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    ‖Spectral.cutOp cut hn (Spectral.cutOne cut hn)-Spectral.cutOne cut hn‖^2≤ price p := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  exact (selected_variance_identity h3 hn h6).trans_le
    (row h3 hp h6 (weilBound_of_target w p (by omega)) ao)

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
