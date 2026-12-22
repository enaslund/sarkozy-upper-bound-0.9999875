module

public import Supplement.PhysicalUpperLineShifts

/-! Normalize the accepting indicator separately on each orbit of relative
translations. Its row and column averages against any translation-invariant
whole graph law are both exactly one. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.TranslationRepair
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]
abbrev Labels (V : Type) (p : ℕ) := V→ZMod p

def shift (c : ZMod p) : Labels V p ≃ Labels V p := Equiv.piCongrRight fun _=>Equiv.addRight c

def roots (s t : Chamber→V) (x y : Labels V p) (j : Chamber) := x (s j)-y (t j)

theorem good_translate (d : Chamber→ZMod p) (b : ZMod p) (c : ZMod p) :
    c∈good (fun j=>d j+b) ↔ c-b∈good d := by
  classical
  have eq (j : Chamber) : c-(d j+b)=c-b-d j := by abel
  simp only [good,mem_filter,mem_univ,true_and,accepts,eq]

theorem count_translate (d : Chamber→ZMod p) (b : ZMod p) :
    (good (fun j=>d j+b)).card=(good d).card := by
  classical
  let e := Equiv.subRight b
  exact card_equiv e fun c => good_translate d b c

noncomputable def kernel (d : Chamber→ZMod p) : ℝ :=
  if 0∈good d then (p:ℝ)/(good d).card else 0

theorem kernel_nonneg (d : Chamber→ZMod p) : 0≤kernel d := by
  unfold kernel;split <;> positivity

theorem kernel_sum (hp : 2^47≤p) (w : WeilBound (ZMod p)) (d : Chamber→ZMod p) :
    ∑ c : ZMod p,kernel (fun j=>d j-c)=(p:ℝ) := by
  classical
  have pos : (0:ℝ)<(good d).card := by
    have H := many hp w d
    have q : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    linarith
  have term (c : ZMod p) : kernel (fun j=>d j-c) = if c∈good d then (p:ℝ)/(good d).card else 0 := by
    unfold kernel
    simp only [sub_eq_add_neg,good_translate,count_translate,neg_neg,zero_add]
  simp only [term,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

private theorem expect_orbit (m : FiniteLaw (Labels V p))
    (hm : ∀ c x,m.weight (shift c x)=m.weight x) (f : Labels V p→ℝ)
    (hf : ∀ y,∑ c : ZMod p,f (shift c y)=(p:ℝ)) : m.expect f=1 := by
  have eq (c : ZMod p) : m.expect (fun y=>f (shift c y))=m.expect f := by
    unfold FiniteLaw.expect
    rw [←(shift c).sum_comp (fun y => m.weight y*f y)]
    simp only [hm]
  have h := m.expect_congr hf
  rw [FiniteLaw.expect_sum,FiniteLaw.expect_const] at h
  simp only [eq,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  have q : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

variable (s t : Chamber→V) (m : FiniteLaw (Labels V p))
variable (hm : ∀ c x,m.weight (shift c x)=m.weight x) (hp : 2^47≤p) (w : WeilBound (ZMod p))

include hm hp w in
theorem row (x : Labels V p) : m.expect (fun y=>kernel (roots s t x y))=1 := by
  apply expect_orbit m hm
  intro y
  have e (c : ZMod p) : roots s t x (shift c y)=fun j=>roots s t x y j-c := by
    funext j;change _-(_+c)=_-_-c;abel
  simpa only [e] using kernel_sum hp w (roots s t x y)

include hm hp w in
theorem col (y : Labels V p) : m.expect (fun x=>kernel (roots s t x y))=1 := by
  apply expect_orbit m hm
  intro x
  have e (c : ZMod p) : roots s t (shift c x) y=fun j=>roots s t x y j-(-c) := by
    funext j;change _+c-_= _-_-(-c);abel
  simp only [e]
  exact (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun c=>kernel (fun j=>roots s t x y j-c))).trans (kernel_sum hp w (roots s t x y))

noncomputable def weight (z : Labels V p × Labels V p) := m.weight z.1*(m.weight z.2*kernel (roots s t z.1 z.2))

include hm hp w in
theorem sum_row (x : Labels V p) : (∑ y,weight s t m (x,y))=m.weight x := by
  simp only [weight,←mul_sum]
  exact (congrArg (m.weight x * ·) (row s t m hm hp w x)).trans (mul_one _)

include hm hp w in
theorem sum_col (y : Labels V p) : (∑ x,weight s t m (x,y))=m.weight y := by
  have eq x : weight s t m (x,y)=m.weight y*(m.weight x*kernel (roots s t x y)) := by unfold weight;ring
  simp only [eq,←mul_sum]
  exact (congrArg (m.weight y * ·) (col s t m hm hp w y)).trans (mul_one _)

noncomputable def pair : FiniteLaw (Labels V p × Labels V p) where
  weight := weight s t m
  nonneg z := mul_nonneg (m.nonneg _) (mul_nonneg (m.nonneg _) (kernel_nonneg _))
  total := by rw [Fintype.sum_prod_type];simp only [sum_row s t m hm hp w,m.total]

end Sarkozy.RecordInduction.UpperRepair.TranslationRepair
