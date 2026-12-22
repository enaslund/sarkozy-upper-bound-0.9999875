module

public import Supplement.PhysicalUpperStrictStar

/-! Restriction of the symmetric and skew SS stars to injective nine-label halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star

open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.FiveType.Blocks Sarkozy.PartVLaws
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

namespace Embedding

/-- Extend by zero from the image of a finite embedding. -/
private noncomputable def extend (e : A ↪ B) (f : A → ℝ) (z : B) : ℝ := by
  classical exact ∑ a, if e a=z then f a else 0

omit [Fintype B] [Nonempty A] [Nonempty B] in
private theorem on_image (e : A ↪ B) (f : A → ℝ) (a : A) : extend e f (e a)=f a := by
  classical simp [extend,e.injective.eq_iff]

private noncomputable abbrev ratio (A B : Type) [Fintype A] [Fintype B] : ℝ := (Fintype.card A:ℝ)/Fintype.card B

private theorem expect (e : A ↪ B) (f : A → ℝ) (h : B → ℝ) :
    (FiniteLaw.uniform B).expect (fun z => extend e f z*h z) =
      ratio A B*(FiniteLaw.uniform A).expect (fun a => f a*h (e a)) := by
  classical
  have ha : (Fintype.card A:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [FiniteLaw.expect_uniform,extend,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  unfold ratio
  field_simp

private theorem mean (e : A ↪ B) (f : A → ℝ) : (FiniteLaw.uniform B).expect (extend e f) =
    ratio A B*(FiniteLaw.uniform A).expect f := by simpa using expect e f (fun _ => 1)

private theorem norm (e : A ↪ B) (f : A → ℝ) : nrm (FiniteLaw.uniform B) (extend e f) =
    √(ratio A B)*nrm (FiniteLaw.uniform A) f := by
  unfold nrm ip
  rw [expect,Real.sqrt_mul (by unfold ratio; positivity)]
  simp only [on_image]

private theorem form (e : A ↪ B) (K : B → B → ℝ) (f g : A → ℝ) :
    kernelForm (FiniteLaw.uniform B) (FiniteLaw.uniform B) K (extend e f) (extend e g) =
      (ratio A B)^2 * kernelForm (FiniteLaw.uniform A) (FiniteLaw.uniform A) (fun x y => K (e x) (e y)) f g := by
  rw [kernelForm_apply,kernelForm_apply,expect]
  have inner (a : A) : (FiniteLaw.uniform B).expect (fun z => K (e a) z*extend e g z) =
      ratio A B*(FiniteLaw.uniform A).expect (fun b => K (e a) (e b)*g b) := by
    simpa only [mul_comm (K (e a) _) _] using expect e g (K (e a))
  simp_rw [inner,mul_left_comm (f _) (ratio A B)]
  rw [FiniteLaw.expect_const_mul]; ring

/-- A uniform restriction by an embedding costs exactly the reciprocal
fraction of admissible points for both orientations of a centered form. -/
theorem restrict (e : A ↪ B) (K : B → B → ℝ) (C : ℝ)
    (bound : ∀ f g, (FiniteLaw.uniform B).expect f=0 → (FiniteLaw.uniform B).expect g=0 →
      let T := kernelForm (FiniteLaw.uniform B) (FiniteLaw.uniform B) K
      let v := C*nrm (FiniteLaw.uniform B) f*nrm (FiniteLaw.uniform B) g
      |(T f g+T g f)/2|≤v ∧ |(T f g-T g f)/2|≤v)
    (f g : A → ℝ) (hf : (FiniteLaw.uniform A).expect f=0) (hg : (FiniteLaw.uniform A).expect g=0) :
    let T := kernelForm (FiniteLaw.uniform A) (FiniteLaw.uniform A) (fun x y => K (e x) (e y))
    let v := ((Fintype.card B:ℝ)/Fintype.card A)*C*nrm (FiniteLaw.uniform A) f*nrm (FiniteLaw.uniform A) g
    |(T f g+T g f)/2|≤v ∧ |(T f g-T g f)/2|≤v := by
  intro T v
  let d := ratio A B
  have hd : 0<d := by dsimp [d,ratio]; positivity
  obtain ⟨h,k⟩ := bound (extend e f) (extend e g) (by rw [mean,hf,mul_zero]) (by rw [mean,hg,mul_zero])
  have get {x y : ℝ} (hx : |(d^2*x+d^2*y)/2| ≤
      C*(√d*nrm (FiniteLaw.uniform A) f)*(√d*nrm (FiniteLaw.uniform A) g)) : |(x+y)/2|≤v := by
    rw [show (d^2*x+d^2*y)/2=d^2*((x+y)/2) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)] at hx
    have hr : C*(√d*nrm (FiniteLaw.uniform A) f)*(√d*nrm (FiniteLaw.uniform A) g)=
        d*(C*nrm (FiniteLaw.uniform A) f*nrm (FiniteLaw.uniform A) g) := by
      calc _ = (√d)^2*(C*nrm (FiniteLaw.uniform A) f*nrm (FiniteLaw.uniform A) g) := by ring
           _ = _ := by rw [Real.sq_sqrt hd.le]
    rw [hr,pow_two,mul_assoc] at hx
    have hx' := (mul_le_mul_iff_right₀ hd).mp hx
    have hdiv : |(x+y)/2| ≤ (C*nrm (FiniteLaw.uniform A) f*nrm (FiniteLaw.uniform A) g)/d := (le_div_iff₀ hd).mpr ((mul_comm _ d).le.trans hx')
    apply hdiv.trans_eq
    dsimp [v,d,ratio]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  simp only [form,norm] at h k
  constructor
  · exact get h
  · simpa only [←sub_eq_add_neg] using (get (x:=T f g) (y:= -(T g f)) (by simpa only [mul_neg,←sub_eq_add_neg] using k))

end Embedding

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star
