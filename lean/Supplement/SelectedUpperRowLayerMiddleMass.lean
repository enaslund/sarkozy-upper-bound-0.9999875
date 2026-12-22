module

public import Supplement.SelectedUpperRowLayerMiddleLinear
public import Supplement.SelectedUpperRowLayerMiddleConditioning

/-! Uniform comparison of the two normalizing masses before averaging
over the middle labels, with error of order 1/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
  Sarkozy.ExtractionK Sarkozy.JointRows
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

theorem mass_comparison (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (b : Y p) (hb : Function.Injective (unc b)) :
    let μ := flatRef hp h3 W b hb
    let Z := fun s=>RowsA.mass μ (Coll.rawKer s)
    0<Z sign ∧ 0<Z matchSign ∧
    Z sign ≤ (1+27500/(p:ℝ))*Z matchSign ∧ Z matchSign≤(1+27500/(p:ℝ))*Z sign := by
  intro μ Z
  let ν := Marginal.sites hp h3 W b hb
  let lam := blockLaw ν
  let D := Marginal.diff ν
  let f := fun x=>kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have residual : |μ.expect f-μ.expect D|≤23000/(p:ℝ) := by
    rw [←FiniteLaw.expect_sub]
    apply (Cuts.abs_expect_le_nrm μ _).trans
    apply nrm_le_of_abs_le μ _ (by positivity)
    intro x hx
    have mem : x∈S b := by by_contra n;exact hx (by rw [flat_weight hp h3 W b hb];exact ite_eq_right n)
    exact cost hp h3 W b hb x mem
  have s := condition_diff hp h3 W b hb
  have c := product_mean hp h3 W b hb TV
  change |μ.expect D-lam.expect D|≤_ at s
  change |lam.expect D|≤_ at c
  have eq : Z sign-Z matchSign=μ.expect f := by simp only [Z,RowsA.mass,kf_one_one,f,FiniteLaw.expect_sub]
  have delta : |Z sign-Z matchSign|≤27140/(p:ℝ) := by
    rw [eq,show μ.expect f=(μ.expect f-μ.expect D)+(μ.expect D-lam.expect D)+lam.expect D by ring]
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    apply (add_le_add (add_le_add residual s) c).trans
    rw [←add_div,←add_div]
    norm_num
  have floor (s : Exterior.Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
      {k : ℕ} (hk : k≤3) (edges : (Coll.pairSet s).card=6*k) (deg : ∀j,(pinNY s j).card=k) :
      99/100≤Z s := by
    have a := row_mass hp h3 W b hb s hs hk edges deg
    have avg := (Cuts.abs_expect_le_nrm μ (fun x=>kone μ (Coll.rawKer s) x-1)).trans
      (nrm_le_of_abs_le μ _ (by positivity) a)
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,←kf_one_one,←RowsA.mass] at avg
    change |Z s-1|≤_ at avg
    linarith only [(abs_le.mp avg).1,RowFoldE.inv_sqrt_le hp]
  have F := floor sign (by decide +kernel) (k:=3) (by decide) (by decide +kernel) (by decide +kernel)
  have E := floor matchSign (by decide +kernel) (k:=2) (by decide) (by decide +kernel) (by decide +kernel)
  have g (s : Exterior.Sign) (h : 99/100≤Z s) : 27140/(p:ℝ)≤(27500/(p:ℝ))*Z s := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ p0.le
    linarith only [h]
  exact ⟨(by norm_num : (0:ℝ)<99/100).trans_le F,(by norm_num : (0:ℝ)<99/100).trans_le E,
    by linarith only [(abs_le.mp delta).2,g _ E],by linarith only [(abs_le.mp delta).1,g _ F]⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
