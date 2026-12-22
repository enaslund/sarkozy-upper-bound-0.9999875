module

public import Supplement.SelectedMiddleL20PhysicalCounts
public import Sarkozy.PositiveRoots.CoherentMassMoment
public import Sarkozy.Spectral.GlueSupport

/-! The second root-marginal variance estimate on the actual uniform
two-layer chamber row (Section 22). -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.Variance Sarkozy.Variance.RootMarginal
variable {p : ℕ} [Fact p.Prime]
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem density_formula {S : Type*} [Fintype S] (μ : FiniteLaw S) (hs : ∀ x,0<μ.weight x)
    (f : S → ℝ) :
    chiSq (fun y => μ.weight y*f y/∑ z,μ.weight z*f z) μ.weight =
      μ.expect (fun y => (f y / μ.expect f-1)^2) := by
  rw [chiSq_eq_density hs]
  unfold FiniteLaw.expect
  apply sum_congr rfl; intro y _
  rw [mul_div_assoc,mul_div_cancel_left₀ _ (hs y).ne']

theorem statistic_row (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (b : PairT (ZMod p))
    (hO : 0<((odd b).card:ℝ)) (x : Space p) :
    recOp (halfLaw h6) (cutT h6) (fun _ => 1) x =
      statistic b x / (halfLaw h6).expect (statistic b) := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hv : ((odd b).card:ℝ)*((p:ℝ)/16)^2≠0 := by positivity
  rw [normalized_row h3 h6]
  unfold statistic
  rw [show (halfLaw h6).expect (fun y : Space p => (count y:ℝ)/(((odd b).card:ℝ)*((p:ℝ)/16)^2))=
    (halfLaw h6).expect (fun y => (count y:ℝ))/(((odd b).card:ℝ)*((p:ℝ)/16)^2) by
      simp only [div_eq_mul_inv,FiniteLaw.expect_mul_const]]
  exact (div_div_div_cancel_right₀ hv _ _).symm

/-- The physical chamber row variance is at most the Section 22 bound
`D_full²/L_low²`, using the Weil and Ahlgren–Ono literature inputs. -/
theorem row_variance (h3 : p%4=3) (hp : 4096≤p) (h6 : 6≤Fintype.card (ZMod p))
    (w : Labellings.WeilBound (ZMod p)) (ao : Target.AhlgrenOno) :
    nrm (halfLaw h6) (fun x : Space p => recOp (halfLaw h6) (cutT h6) (fun _ => 1) x-1)^2 ≤
      Dfull (q p) (r p)^2 / Llow (q p) (r p)^2 := by
  classical
  let μ := halfLaw (F:=ZMod p) h6
  let S := {x : Space p // 0<μ.weight x}
  let ν : FiniteLaw S := Spectral.restrictLaw μ
  let b : PairT (ZMod p) := Classical.choice inferInstance
  have hP : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hroot : r p*Real.sqrt p=1 := by
    show 1/Real.sqrt p*Real.sqrt p=1
    exact one_div_mul_cancel (Real.sqrt_pos.mpr hP).ne'
  have hν : ∀ y,0<ν.weight y := fun (y:S) => y.property
  let coord (k : Fin 4) (y : S) := y.val.1.val k
  let n1 (y : S) : ℝ := ((Even.old y.val.2∩Even.pool y.val.1).card:ℝ)
  let n (y : S) : ℝ := (Even.choices y.val).card
  let s (y : S) := statistic b y.val
  have hmom := PositiveRoots.CoherentFrame.core_softW_second_moment h3 (by omega) ao hroot
  have H := rootMarginal_ii_second_of_labels (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    (JointRows.PaleyGauss.chi_neg_one h3) w ν hν (q:=q p) (r:=r p) (by rw [ZMod.card])
    (by rw [ZMod.card]; exact hroot) (factors hp) (coord 0) (coord 1) (coord 2) (coord 3)
    (fun y => ⟨y.val.1.property.1.ne (by decide),y.val.1.property.1.ne (by decide),
      y.val.1.property.1.ne (by decide),y.val.1.property.1.ne (by decide),
      y.val.1.property.1.ne (by decide),y.val.1.property.1.ne (by decide)⟩)
    (fun y => ⟨y.val.1.property.2.1,y.val.1.property.2.2.1,y.val.1.property.2.2.2.1⟩)
    n1 n s (fun y => by
      have hb := Even.deleted_two y.val
      have : (Even.old y.val.2∩Even.pool y.val.1).card=0 ∨
          (Even.old y.val.2∩Even.pool y.val.1).card=1 ∨ (Even.old y.val.2∩Even.pool y.val.1).card=2 := by omega
      dsimp only [n1]
      exact_mod_cast this)
    (fun y => Even.count_real y.val) (by
      rw [ZMod.card]
      exact (Spectral.expect_restrict μ _).trans_le ((halfLaw_core_marginal h6 _).trans_le hmom))
    (fun y => by rw [ZMod.card]; exact statistic_bounds h3 hp w b y.val)
  rw [density_formula ν hν s] at H
  have hEs : ν.expect s=μ.expect (statistic b) := Spectral.expect_restrict μ _
  rw [hEs] at H
  have hAll := (Spectral.expect_restrict μ (fun x => (statistic b x/μ.expect (statistic b)-1)^2)).symm.trans_le H
  rw [nrm_sq_expect]
  exact (μ.expect_congr (fun x => by rw [statistic_row h3 h6 b (odd_pos h3 hp w b) x])).trans_le hAll

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
