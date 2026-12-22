module

public import Supplement.FourCycleIncidenceEnergy
public import Supplement.FourCycleIncidenceSplit
public import Supplement.FourCycleIncidenceConstant
public import Sarkozy.DLK.Spectral

/-! An elementary proof of the complete four-cycle estimate, including all
ordered distinct projective pairs at every odd prime. It uses the quadratic
incidence argument in the review of the manuscript. -/
@[expose] public section

namespace Sarkozy.DLK.Incidence

open Finset Matrix Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]

private def matrix (x y : Index p) : ℝ := (fourCycleMatrix p x.val y.val : ℝ)
private def form (u v : Index p → ℝ) := ∑ x, ∑ y, u x * matrix x y * v y
private def mass (v : Index p → ℝ) := ∑ x, (v x)^2

private theorem form_add_left (u v w : Index p → ℝ) :
    form (fun x => u x+v x) w = form u w+form v w := by
  simp only [form,add_mul,sum_add_distrib]

private theorem form_add_right (u v w : Index p → ℝ) :
    form u (fun x => v x+w x) = form u v+form u w := by
  simp only [form,mul_add,sum_add_distrib]

private theorem form_symm (u v : Index p → ℝ) : form u v = form v u := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  unfold matrix
  rw [fourCycleMatrix_symm]
  ring

private theorem form_constant (hp : p ≠ 2) (u : Index p → ℝ) (m : ℝ) :
    form u (fun _ => m) = (∑ x, u x)*(-((p:ℝ)-1)*m) := by
  unfold form
  have ev (x : Index p) : (∑ y, u x*matrix x y*m) = u x*(-((p:ℝ)-1)*m) := by
    rw [←sum_mul,←mul_sum]
    change (u x * (∑ y : Index p, (fourCycleMatrix p x.val y.val : ℝ))) * m = _
    rw [fourCycle_row_sum hp]
    ring
  simp_rw [ev]
  rw [sum_mul]

private theorem centered_form (hp : p ≠ 2) (v : Index p → ℝ) (hz : ∑ x, v x = 0) :
    |form v v| ≤ 2*(p:ℝ)*mass v := by
  have pp : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  let col (y : Index p) := ∑ x, v x*matrix x y
  have gram := mul_le_mul_of_nonneg_left (centered_gram hp v hz)
    (show (0:ℝ) ≤ 2/(p-1:ℝ) from div_nonneg (by norm_num) (by linarith))
  have prod : (∑ y, (col y)^2) ≤ (2*(p:ℝ))^2*mass v :=
    ((split_columns v).trans gram).trans_eq (by unfold mass; field_simp [sub_ne_zero.mpr pp.ne'])
  have nn : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
  have cauchy := (sum_mul_sq_le_sq_mul_sq univ col v).trans (mul_le_mul_of_nonneg_right prod nn)
  have eq : form v v = ∑ y, col y*v y := by
    unfold form col; rw [sum_comm]; simp only [sum_mul]
  rw [eq]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) nn)).mp
  rw [sq_abs]
  exact cauchy.trans_eq (by unfold mass; ring)

private theorem form_bound (hp : p ≠ 2) (v : Index p → ℝ) : |form v v| ≤ 2*(p:ℝ)*mass v := by
  have : Nonempty (Index p) := ⟨⟨(none,some 0),by simp [distinctPairs]⟩⟩
  let n : ℝ := Fintype.card (Index p)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let m := (∑ x, v x)/n
  let u (x : Index p) := v x-m
  have hz : ∑ x, u x = 0 := by
    simp only [u,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change (∑ x, v x) - n * ((∑ x, v x)/n) = 0
    field_simp [hn.ne']
    ring
  have decomp : v = fun x => u x + m := funext fun x => (sub_add_cancel _ _).symm
  have hMass : mass v = mass u+n*m^2 := by
    calc
      mass v = ∑ x, ((u x)^2+2*m*u x+m^2) := by
        unfold mass; apply sum_congr rfl; intro x _; dsimp [u]; ring
      _ = _ := by simp only [sum_add_distrib,←mul_sum,hz,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,mass,n]
  have eq : form v v = form u u - ((p:ℝ)-1)*(n*m^2) := by
    conv_lhs => rw [decomp,form_add_left,form_add_right,form_add_right]
    rw [form_constant hp u, form_symm (fun _ => m) u,form_constant hp u,form_constant hp (fun _ => m),hz]
    simp only [sum_const,card_univ,nsmul_eq_mul,n]
    ring
  have pn : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have pos : 0 ≤ n*m^2 := mul_nonneg hn.le (sq_nonneg _)
  rw [eq,hMass]
  calc
    _ ≤ |form u u|+|((p:ℝ)-1)*(n*m^2)| := abs_sub _ _
    _ ≤ 2*(p:ℝ)*mass u + (2*(p:ℝ))*(n*m^2) := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) pos)]
      exact add_le_add (centered_form hp u hz) (mul_le_mul_of_nonneg_right (by linarith) pos)
    _ = _ := by ring

/-- The ordinary cuspidal character table is unnecessary for the four-cycle
bound. This proves the original definition, on the entire test space. -/
theorem fourCycle : Target.FourCycle := by
  intro p inst hp
  apply (quadForm_fourCycle_iff p).mpr
  intro v
  have e : v ⬝ᵥ (fourCycleMat p *ᵥ v) = form v v := by
    simp only [dotProduct,Matrix.mulVec,form,matrix,fourCycleMat,mul_sum,mul_assoc]
  rw [e]
  simpa only [mass,dotProduct,sq] using form_bound hp v

end Sarkozy.DLK.Incidence
