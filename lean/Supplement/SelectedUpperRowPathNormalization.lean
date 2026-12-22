module

public import Supplement.SelectedUpperRowPathCompatibility

/-! Normalize each raw path by its own mass. The resulting physical
covariance is the chart kernel on the common pinned reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]
variable (s : Bool) (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b)
    (P : FiniteLaw (Y p×Y p)) (hP : FlatOn P (event s b))
local notation "μ" => ref hp h3 W b
local notation "K" => Coll.rawKer (F:=ZMod p) (sign s)

include hb hP in
theorem unnormalized_pair : ∃ d : ℝ,0<d ∧
    ∀ x y,(μ).weight x*(μ).weight y*K x y=d*P.weight (x,y) := by
  classical
  obtain ⟨c,hc⟩ := hP
  obtain ⟨z,hz⟩ : ∃ z,P.weight z≠0 := by
    by_contra! h
    have u := P.total
    simp only [h,sum_const_zero] at u
    norm_num at u
  have cc : 0<c := by
    have pos := lt_of_le_of_ne (P.nonneg z) (Ne.symm hz)
    rw [hc] at pos
    split at pos <;> linarith
  let a := ((support b).card:ℝ)⁻¹^2 * (2:ℝ)^(Coll.pairSet (sign s)).card
  have ap : 0<a := by
    have pos : (0:ℝ)<(support b).card := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty hp h3 W b))
    unfold a;positivity
  refine ⟨a/c,div_pos ap cc,?_⟩
  intro x y
  rw [raw_weight s hp h3 W b hb x y,hc]
  split <;> first | exact (div_mul_cancel₀ _ cc.ne').symm | exact (mul_zero _).symm

include hb hP in
theorem normalized_form (f g : Y p→ℝ) :
    kf μ (fun x y=>K x y/RowsA.mass μ K) f g=P.expect (fun z=>f z.1*g z.2) := by
  obtain ⟨d,hd,h⟩ := unnormalized_pair s hp h3 W b hb P hP
  have form (u v : Y p→ℝ) : kf μ K u v=d*P.expect (fun z=>u z.1*v z.2) := by
    unfold kf FiniteLaw.expect
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun x _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun y _=>?_
    linear_combination (u x*v y)*(h x y)
  have m : RowsA.mass μ K=d := by
    simpa only [RowsA.mass,one_mul,FiniteLaw.expect_const,mul_one] using form (fun _=>1) (fun _=>1)
  rw [m]
  calc _ = kf μ K f g/d := by
              unfold kf
              simp only [sum_div]
              exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring
       _ = _ := by rw [form,mul_div_cancel_left₀ _ hd.ne']

include hb hP in
theorem cov_eq_chart (f g : Y p→ℝ) : cov P f g=kf μ (RowsA.chartKernel μ K) f g := by
  have eq : foldCov μ (fun x y=>K x y/RowsA.mass μ K)=RowsA.chartKernel μ K := by
    funext x y
    simp only [foldCov,RowsA.chartKernel,RowsA.dens1,RowsA.dens2,RowsA.mass,kone,kone',←mul_div_assoc,←sum_div]
  rw [←eq,folded_form]
  simp only [normalized_form s hp h3 W b hb P hP,cov,one_mul,mul_one]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
