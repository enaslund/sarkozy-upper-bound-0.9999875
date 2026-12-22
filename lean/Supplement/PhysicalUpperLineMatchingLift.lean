module

public import Supplement.PhysicalUpperLineMatchingPrimePrices

/-! Lift the corrected pair of observed CL tuples to two original graph
labellings. Each full graph marginal remains exactly its original law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) G).Nonempty) (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
local notation "μ" => marginal hn
local notation "M" => graphLaw G hn
local notation "P" => repl hn hp h3 w
local notation "D" => correction hn hp h3 w

noncomputable def kernel (x y : Y p) : ℝ := matchK x y/mass hn*(1+(D).a x+(D).b y)

theorem kernel_nonneg (x y : Y p) : 0≤kernel hn hp h3 w x y :=
  mul_nonneg (div_nonneg (match_nonneg ..) (mass_pos hn hp h3 w).le)
    (by linarith [(abs_le.mp ((D).small_a x)).1,(abs_le.mp ((D).small_b y)).1])

theorem observed_weight (x y : Y p) : (P).weight (x,y)=(μ).weight x*((μ).weight y*kernel hn hp h3 w x y) := by
  change ((μ).weight x*((μ).weight y*matchK x y)/mass hn)*(1+(D).a x+(D).b y)=_
  unfold kernel
  ring

private theorem read_nonzero (x : X p) (hx : (M).weight x≠0) : (μ).weight (read x)≠0 :=
  (map_weight_ne_zero M read (read x)).mpr ⟨x,hx,rfl⟩

theorem kernel_row (x : X p) (hx : (M).weight x≠0) :
    (M).expect (fun y=>kernel hn hp h3 w (read x) (read y))=1 := by
  have e := (D).left (read x)
  change (∑ y,(P).weight (read x,y))=_ at e
  simp only [observed_weight,←mul_sum] at e
  have h := (mul_left_cancel₀ (read_nonzero hn x hx) (e.trans (mul_one _).symm))
  exact ((FiniteLaw.expect_map M read (kernel hn hp h3 w (read x))).symm).trans h

theorem kernel_col (y : X p) (hy : (M).weight y≠0) :
    (M).expect (fun x=>kernel hn hp h3 w (read x) (read y))=1 := by
  have e := (D).right (read y)
  change (∑ x,(P).weight (x,read y))=_ at e
  have term (x) : (P).weight (x,read y)=(μ).weight (read y)*((μ).weight x*kernel hn hp h3 w x (read y)) := by
    rw [observed_weight];ring
  simp only [term,←mul_sum] at e
  have h := (mul_left_cancel₀ (read_nonzero hn y hy) (e.trans (mul_one _).symm))
  exact ((FiniteLaw.expect_map M read (fun x=>kernel hn hp h3 w x (read y))).symm).trans h

noncomputable def fullWeight (x y : X p) := (M).weight x*((M).weight y*kernel hn hp h3 w (read x) (read y))

theorem full_left (x : X p) : ∑y,fullWeight hn hp h3 w x y=(M).weight x := by
  unfold fullWeight
  rw [←mul_sum]
  by_cases hx : (M).weight x=0
  · rw [hx,zero_mul]
  · change (M).weight x*((M).expect (fun y=>_))=_
    rw [kernel_row hn hp h3 w x hx,mul_one]

theorem full_right (y : X p) : ∑x,fullWeight hn hp h3 w x y=(M).weight y := by
  have term (x) : fullWeight hn hp h3 w x y=(M).weight y*((M).weight x*kernel hn hp h3 w (read x) (read y)) := by unfold fullWeight;ring
  simp only [term,←mul_sum]
  by_cases hy : (M).weight y=0
  · rw [hy,zero_mul]
  · change (M).weight y*((M).expect (fun x=>_))=_
    rw [kernel_col hn hp h3 w y hy,mul_one]

noncomputable def fullPair : FiniteLaw (X p×X p) where
  weight z := fullWeight hn hp h3 w z.1 z.2
  nonneg z := mul_nonneg ((M).nonneg _) (mul_nonneg ((M).nonneg _) (kernel_nonneg ..))
  total := by rw [Fintype.sum_prod_type];simp only [full_left,(M).total]

theorem lift_observes (f : Y p×Y p→ℝ) :
    (fullPair hn hp h3 w).expect (fun z=>f (read z.1,read z.2))=(P).expect f := by
  let test := fun x y=>kernel hn hp h3 w x y*f (x,y)
  have left : (fullPair hn hp h3 w).expect (fun z=>f (read z.1,read z.2))=
      (M).expect (fun x=>(M).expect (fun y=>test (read x) (read y))) := by
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type]
    simp only [mul_sum,fullPair,fullWeight,test]
    exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring
  have right : (P).expect f=(μ).expect (fun x=>(μ).expect (fun y=>test x y)) := by
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type]
    simp only [mul_sum,observed_weight,test]
    exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring
  rw [left,right]
  simp only [marginal,FiniteLaw.expect_map]
  rfl

theorem full_shift (c : ZMod p) (x y : X p) :
    (fullPair hn hp h3 w).weight (TranslationRepair.shift c x,TranslationRepair.shift c y)=
      (fullPair hn hp h3 w).weight (x,y) := by
  have er (z : X p) : read (TranslationRepair.shift c z)=TranslationRepair.shift c (read z) := rfl
  have ek (a b : Y p) : matchK (TranslationRepair.shift c a) (TranslationRepair.shift c b)=matchK a b := by
    have eq (j) : TranslationRepair.shift c b (rot j)-TranslationRepair.shift c a j=b (rot j)-a j := add_sub_add_right_eq_sub ..
    simp only [matchK,eq]
  have inv (z : X p) : (M).weight (TranslationRepair.shift c z)=(M).weight z := graphLaw_weight_translate G hn c z
  simp only [fullPair,fullWeight,inv,er,kernel,ek,(D).shift_a,(D).shift_b]

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
