module

public import Supplement.SelectedUpperRowPathMass
public import Sarkozy.PartVLaws.TailSchur

/-! The physically counted row and column give both centered marginal
norms and control the normalizing mass of each pinned path. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

theorem first_moments (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective b) (s : Bool) :
    let μ := ref hp h3 W b
    let K := Coll.rawKer (F:=ZMod p) (sign s)
    let d := 50*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have hn (x) (hx : μ.weight x≠0) : x∈support b := by by_contra n; exact hx (ite_eq_right n)
  have hp0 : 0≤d := by dsimp only [d]; positivity
  have L := Sarkozy.PartVLaws.nrm_le_of_abs_le μ (fun x=>kone μ K x-1) hp0
    (fun x hx=>raw_row hp h3 W b x hb (hn x hx) s false)
  have R := Sarkozy.PartVLaws.nrm_le_of_abs_le μ (fun x=>kone' μ K x-1) hp0 (fun x hx=>by
    change |μ.expect (fun y=>Coll.rawKer (sign s) y x)-1|≤d
    rw [show (fun y=>Coll.rawKer (sign s) y x)=Coll.rawKer (orient s true) x from funext (fun y=>raw_swap _ x y)]
    exact raw_row hp h3 W b x hb (hn x hx) s true)
  have centered (f : Y p→ℝ) : nrm μ (cen μ f)≤nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(centered _).trans L,(centered _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

private theorem error_price {r : ℝ} (hr : r≤1/10000000) :
    RowsA.cconst (50*r) (10*r) (54200*r^2) (50*r) ≤ 100000*r^2 := by
  have e : 50*r≤1/1000 := by linarith
  have hd : 0<1-50*r := by linarith
  have a : (50*r*(10*r)+54200*r^2)/(1-50*r)≤55000*r^2 := by
    rw [div_le_iff₀ hd]
    nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg r),sq_nonneg r]
  have c : (50*r)^2/(1-50*r)^2≤2600*r^2 := by
    rw [div_le_iff₀ (pow_pos hd _)]
    have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/1000) (by linarith : 1-1/1000≤1-50*r) 2
    nlinarith only [mul_le_mul_of_nonneg_right hden (sq_nonneg r),sq_nonneg r]
  unfold RowsA.cconst
  linarith [sq_nonneg r]

theorem error_of_parts (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective b) (s : Bool) :
    let μ := ref hp h3 W b
    let D := sign s
    let r := (√(p:ℝ))⁻¹
    PerpBound μ (Coll.starKer D) (10*r) → FormBound μ (Coll.nsKer D) (4200*r^2) →
    FormBound μ (pinKer D) (50000*r^2) → ∀ f g : Y p→ℝ,
    |kf μ (RowsA.chartKernel μ (Coll.rawKer D)) f g-kf μ (Coll.starKer D) (cen μ f) (cen μ g)|≤
      100000*r^2*nrm μ f*nrm μ g := by
  intro μ D r star ns col f g
  have hr := RowFoldE.inv_sqrt_le hp
  have nn : 0≤r := by dsimp only [r]; positivity
  obtain ⟨mass,m₁,m₂⟩ := first_moments hp h3 W b hb s
  have h := RowsA.row_error_bound μ (Coll.rawKer D) (Coll.starKer D) (Coll.nsKer D) (pinKer D)
    (fun x y _ _=>Coll.rawKer_expansion D x y) mass (by dsimp only [r] at *; linarith)
    (show 0≤10*r by positivity) star ns col (N:=54200*r^2) (by ring_nf; rfl) m₁ m₂ f g
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price hr)
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
