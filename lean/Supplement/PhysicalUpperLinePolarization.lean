module

public import Supplement.PhysicalUpperLineEdgeProjection
public import Supplement.PhysicalUpperSoftNineCoupling

/-! Polarization of a symmetric physical pair on its possibly singular
finite half marginal. All tests are functions of the observed labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge

open Finset Sarkozy.Recentering Sarkozy.F7Repair Nine.Soft.Stars.Insertion
variable {X : Type} [Fintype X]

theorem square_expect (m : FiniteLaw X) (f : X → ℝ) :
    m.expect (fun x => f x^2)=nrm m f^2 := by
  rw [nrm_sq]
  exact m.expect_congr fun x => sq _

omit [Fintype X] in
private theorem expand {Y : Type} [Fintype Y] (P : FiniteLaw Y) (l r : Y → X) (f g : X → ℝ) (a b : ℝ) :
    P.expect (fun z => (a*f (l z)+b*g (l z))*(a*f (r z)+b*g (r z)))=
      a^2*P.expect (fun z => f (l z)*f (r z))+a*b*P.expect (fun z => f (l z)*g (r z))+
      a*b*P.expect (fun z => g (l z)*f (r z))+b^2*P.expect (fun z => g (l z)*g (r z)) := by
  simp only [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_add]
  exact P.expect_congr fun z => by ring

theorem bilinear_of_diagonal (P : FiniteLaw (X × X)) (m : FiniteLaw X)
    (marg : ∀ f : X → ℝ,
      P.expect (fun z => f z.1)=m.expect f ∧ P.expect (fun z => f z.2)=m.expect f)
    (symm : ∀ f g : X → ℝ,form P f g=form P g f) {c : ℝ}
    (diag : ∀ f : X → ℝ,m.expect f=0 → |form P f f|≤c*nrm m f^2)
    (f g : X → ℝ) (hf : m.expect f=0) (hg : m.expect g=0) : |form P f g|≤c*nrm m f*nrm m g := by
  let a := nrm m g
  let b := nrm m f
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have crude : |form P f g|≤b*a := by
    apply (P.abs_expect_mul_le (fun z => f z.1) (fun z => g z.2)).trans_eq
    rw [(marg (fun x => f x^2)).1,(marg (fun x => g x^2)).2,square_expect,square_expect,
      Real.sqrt_sq hb,Real.sqrt_sq ha]
  change _≤c*b*a
  by_cases hab : b*a=0
  · rw [mul_assoc,hab,mul_zero]
    exact crude.trans hab.le
  have pos : 0<b*a := lt_of_le_of_ne (mul_nonneg hb ha) (Ne.symm hab)
  let w k := fun x => a*f x+k*g x
  have est k := diag (w k) (by simp only [w,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,hf,hg,mul_zero,add_zero])
  have H k : form P (w k) (w k)=a^2*form P f f+2*(a*k*form P f g)+k^2*form P g g := by
    rw [show form P (w k) (w k)=_ from expand P Prod.fst Prod.snd f g a k]
    change a^2*form P f f+a*k*form P f g+a*k*form P g f+k^2*form P g g=_
    rw [symm g f];ring
  have N k : nrm m (w k)^2=a^2*b^2+a*k*ip m f g+a*k*ip m g f+k^2*a^2 := by
    rw [nrm_sq,show ip m (w k) (w k)=_ from expand m id id f g a k]
    change a^2*ip m f f+a*k*ip m f g+a*k*ip m g f+k^2*ip m g g=_
    rw [←nrm_sq,←nrm_sq]
  have u := abs_le.mp (est b)
  have v := abs_le.mp (est (-b))
  rw [H,N] at u v
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a:=b*a) _ pos
    nlinarith only [u.1,v.2]
  · apply le_of_mul_le_mul_left (a:=b*a) _ pos
    nlinarith only [u.2,v.1]

end Sarkozy.RecordInduction.UpperRepair.LineEdge
