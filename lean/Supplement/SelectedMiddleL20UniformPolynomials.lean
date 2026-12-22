module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! One-dimensional rational inequalities for 0 < r ≤ 1/4096.
Writing r=1/(4096+u) converts each cleared inequality into a polynomial
with nonnegative coefficients in u≥0. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform

structure Range (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1 / 4096

theorem Range.substitute {r : ℝ} (h : Range r) : ∃ u : ℝ, 0 ≤ u ∧ r = (4096+u)⁻¹ := by
  refine ⟨r⁻¹-4096,?_,?_⟩
  · have hh : 4096*r≤1 := by linarith only [h.small]
    rw [sub_nonneg,le_inv_comm₀ (by norm_num) h.pos]
    linarith only [h.small]
  · rw [show 4096+(r⁻¹-4096)=r⁻¹ by ring,inv_inv]

macro "interval_polynomial" : tactic => `(tactic|
  (obtain ⟨u, hu, he⟩ := Range.substitute ‹Range _›
   have hd : (0:ℝ)<4096+u := by positivity
   rw [he, ←sub_nonneg]
   field_simp
   ring_nf
   positivity))

variable {r : ℝ} (h : Range r)

include h

theorem star_polynomial :
    (1-r^2)*(r^4+2*r^3)+8*r^4+33*r^6+25*r^8 ≤
      3*r^3*((1-r^2)*(1-3*r^2)*(1-7*r^2)) := by interval_polynomial

theorem variance_polynomial :
    5*r^2+34*r^3+11*r^6 ≤ (9/4*r-2*r^2)^2*((1-r^2)*(1-3*r^2)*(1-7*r^2)) := by interval_polynomial

theorem dA_polynomial :
    (2+(2*r^2+11*r)+16*r^2)*(9/4*r)+15*r^2 ≤ 5*r*(1-r^2) := by interval_polynomial

theorem mass_norm_polynomial :
    1+4*(3*r^2)+(6+4*(2*r^2+11*r)+(2*r^2+11*r)^2)*(2*r^2+11*r)^2+256*r^4*(1+2*(3*r^2)+(2*r^2+11*r)^2) ≤ (1+380*r^2)^2*(1-r^2)^2 := by interval_polynomial

theorem z_polynomial :
    1+(14/15)*(3*r^2) ≤ (1001/1000)*(1-r^2) := by interval_polynomial

theorem tau_numerator :
    2*(15+44*(3*r^2)+(42+12*(2*r^2+11*r))*(2*r^2+11*r)^2) ≤ (30+10700*r^2)*(1-r^2)^2*(1-2*r^2) := by interval_polynomial

theorem tau_upper :
    (30+10700*r^2)*r^2 ≤ (5478/1000*r)^2 := by interval_polynomial

theorem cross_sqrt :
    1-r^2 ≤ (71/100)^2*(2*(1-2*r^2)) := by interval_polynomial

theorem cross_prefactor :
    128*(2*r^2+11*r+1+16*r^2) ≤ 129*(1-r^2)^2 := by interval_polynomial

theorem rectangle_diagonal :
    (30+10700*r^2)*r^2 ≤ (r*((5477225576/1000000000)+11200*r^2))^2 := by interval_polynomial

theorem rectangle_complement :
    (2*r+290*r^2)^2 ≤ (r*((5477225576/1000000000)+11200*r^2))^2 := by interval_polynomial

theorem rectangle_determinant :
    (1684*r^3)^2 ≤ ((r*((5477225576/1000000000)+11200*r^2))^2-(30+10700*r^2)*r^2)*((r*((5477225576/1000000000)+11200*r^2))^2-(2*r+290*r^2)^2) := by interval_polynomial

theorem aZero_upper :
    4*r^2+60*r^4*(1001/1000) ≤ 4*r^2+2*r^3 := by interval_polynomial

theorem aOne_upper :
    2*r^2*(1+(2*r^2+11*r))^2+16*r^4 ≤ 4*r^2+2*r^3 := by interval_polynomial

theorem field_root :
    2 ≤ (142/100)^2*(1-r^2) := by interval_polynomial

theorem protected_extra :
    (4*r^2+2*r^3)+(8*r^2*r*(142/100+1)+2*(548/100)*r^2*r*(1+(2*r^2+11*r))*(1001/1000))+(16*r^2*(5*r)^2+4*r^2*((2*r^2+11*r)+5*r)^2) ≤ 4*r^2+36*r^3 := by interval_polynomial

theorem b_upper :
    64*r^2*(2+(2*r^2+11*r)) ≤ 129*r^2 := by interval_polynomial

theorem a_times_rectangle :
    (1+380*r^2)*(r*((5477225576/1000000000)+11200*r^2)) ≤ r*((5477225576/1000000000)+13300*r^2) := by interval_polynomial

theorem leading_polynomial :
    9/10 ≤ ((1-(2*r^2+11*r))*(1-(2*r^2+11*r)-16*r^2))^2-129*r^2 := by interval_polynomial

theorem leading_extra :
    (129*r^2)^2 ≤ (9/10)*(5*r^3) := by interval_polynomial

theorem schur_protected :
    r*((5477225576/1000000000)+13300*r^2)+(4*r^2+36*r^3) ≤ r*((5477225576/1000000000)+4*r+16500*r^2) := by interval_polynomial

theorem schur_complement :
    (r*((5477225576/1000000000)+11200*r^2))^2+129*r^2 ≤ r*((5477225576/1000000000)+4*r+16500*r^2) := by interval_polynomial

theorem schur_determinant :
    (129*r^2)^2 ≤ (r*((5477225576/1000000000)+4*r+16500*r^2)-(r*((5477225576/1000000000)+13300*r^2)+(4*r^2+36*r^3)))*(r*((5477225576/1000000000)+4*r+16500*r^2)-((r*((5477225576/1000000000)+11200*r^2))^2+129*r^2)) := by interval_polynomial

theorem private_pin :
    16*15*r^2 ≤ (155/10*r)^2*((1-r^2)*(1-3*r^2)*(1-7*r^2))*(1-r^2) := by interval_polynomial

theorem core_pin :
    16*(4*r+92*r^2)^2 ≤ (161/10*r)^2*((1-r^2)*(1-3*r^2)*(1-7*r^2))*(1-r^2) := by interval_polynomial

theorem pins_total :
    1024*r^2*(2*(155/10*r)+(155/10*r)^2)+256*r^2*(2*(161/10*r)+(161/10*r)^2) ≤ 40100*r^3 := by interval_polynomial

theorem double_pin :
    18087936*r^4 ≤ 4417*r^3*(1-r^2) := by interval_polynomial

theorem prob_floor :
    (1-10*r^2)*(1-r^2) ≤ (1-4*r^2)*(1-5*r^2) := by interval_polynomial

theorem normalization :
    r*((5477225576/1000000000)+4*r+16500*r^2)+5*r^3+40100*r^3+4417*r^3 ≤ (1-10*r^2)*(1-36*r^2)*(1-17*r^2)^2*r*((5477225576/1000000000)+4*r+64000*r^2) := by interval_polynomial

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
