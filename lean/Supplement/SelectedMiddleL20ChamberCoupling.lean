module

public import Supplement.SelectedMiddleL20PhysicalVariance
public import Sarkozy.MiddleCertificates.Route

/-! The Section 22 constant-vector estimate for the exact Hilbert-space
operator of the selected two-layer chamber, and its Schur bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.L20Cap
open Sarkozy.Recentering Sarkozy.Variance.RootMarginal Completions
variable {p : ℕ} [Fact p.Prime]

private theorem one_kernel {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (k : Ω→Ω→ℝ) :
    Spectral.kernelOp μ k (l2Map μ (fun _ => 1)) - l2Map μ (fun _ => 1) =
      l2Map μ (fun x => recOp μ k (fun _ => 1) x-1) := by
  ext x
  change (Spectral.kernelOp μ k (l2Map μ (fun _ => 1))).ofLp x - (l2Map μ (fun _ => 1)).ofLp x = _
  rw [Spectral.kernelOp_ofLp,l2Map_ofLp,l2Map_ofLp]
  simp only [l2Map_ofLp,mul_one,recOp,FiniteLaw.expect,mul_sub,mul_sum]
  congr 1
  apply sum_congr rfl; intro y _
  have e := Real.mul_self_sqrt (μ.nonneg y)
  calc _ = Real.sqrt (μ.weight x)*(Real.sqrt (μ.weight y)*Real.sqrt (μ.weight y))*k x y := by ring
       _ = _ := by rw [e]; ring

noncomputable def variancePrice (p : ℕ) : ℝ := Dfull (q p) (r p)^2 / Llow (q p) (r p)^2

theorem selected_variance_identity [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty) (h6 : 6≤Fintype.card (ZMod p)) :
    ‖Spectral.cutOp cut hn (Spectral.cutOne cut hn) - Spectral.cutOne cut hn‖^2 =
      nrm (L20Cap.halfLaw h6) (fun x : Space p => recOp (L20Cap.halfLaw h6) (cutT h6) (fun _ => 1) x-1)^2 := by
  let ν := cut.halfLaw hn
  let K (x y : Half→ZMod p) := cut.cutK x y/cut.cutZ hn
  have e (x : Space p) : recOp ν K (fun _ => 1) (physical x) =
      recOp (halfLaw h6) (cutT h6) (fun _ => 1) x := by
    unfold recOp
    rw [expect hn h6]
    exact FiniteLaw.expect_congr _ (fun y => by dsimp only [Function.comp_apply,K]; rw [normalized h3 hn h6])
  change ‖Spectral.kernelOp ν K (l2Map ν (fun _ => 1))-l2Map ν (fun _ => 1)‖^2=_
  rw [one_kernel,norm_l2Map_sq,expect hn h6]
  rw [nrm_sq_expect]
  exact FiniteLaw.expect_congr _ (fun x => by dsimp only [Function.comp_apply]; rw [e x])

theorem selected_variance (hp : 4096≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    ‖Spectral.cutOp cut hn (Spectral.cutOne cut hn) - Spectral.cutOne cut hn‖^2≤variancePrice p := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  exact (selected_variance_identity h3 hn h6).trans_le
    (row_variance h3 hp h6 (weilBound_of_target w p (by omega)) ao)

/-- A centered compression and its scalar gate suffice for the uniform
positive prime cap. The coupling input is proved on the selected cut. -/
theorem upper_of_centered (hp : 4096≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    {β B : ℝ} (hβ : β<1) (hB : variancePrice p/(1-β)≤B/p)
    (hcomp : ∀ (hn : (injLabellings (ZMod p) cut.G).Nonempty) (f : EuclideanSpace ℝ (Half→ZMod p)),
      inner ℝ (Spectral.cutOne cut hn) f=0 →
      |inner ℝ f (Spectral.cutOp cut hn f)|≤β*‖f‖^2) :
    MiddleCertificates.CutUpper (p:=p) cut B := by
  have hV : 0≤variancePrice p := by unfold variancePrice; positivity
  apply MiddleCertificates.cutUpper_of_compression cut (e:=Real.sqrt (variancePrice p)) hβ _ _ hcomp
  · rwa [Real.sq_sqrt hV]
  · intro hn
    exact (Real.le_sqrt (norm_nonneg _) hV).2 (selected_variance hp h3 w ao hn)

end Sarkozy.RecordInduction.MiddleRoot.L20
