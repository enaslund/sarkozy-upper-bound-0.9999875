module

public import Supplement.PhysicalUpperSoftNineHalf
public import Sarkozy.Labellings.Sequential

/-! One insertion with arbitrary signed real coefficients in [-1,1]
and an arbitrary set of previously occupied labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def product (roots : ι → ZMod p) (s : ι → ℝ) (x : ZMod p) : ℝ :=
  ∏ i,(1+s i*chiRe (x-roots i))

omit [DecidableEq ι] in
theorem product_bounds (roots : ι → ZMod p) (s : ι → ℝ) (hs : ∀ i,|s i|≤1) (x : ZMod p) :
    0≤product roots s x ∧ product roots s x≤2^Fintype.card ι := by
  have hb (i : ι) : |s i*chiRe (x-roots i)|≤1 := by
    rw [abs_mul]
    have habs : |chiRe (x-roots i)|≤1 := by
      by_cases h : x-roots i=0
      · simp [chiRe,h]
      · rcases quadraticChar_dichotomy h with hv|hv <;> simp [chiRe,hv]
    exact (mul_le_mul (hs i) habs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hn (i : ι) : 0≤1+s i*chiRe (x-roots i) := by linarith only [(abs_le.mp (hb i)).1]
  refine ⟨prod_nonneg fun i _ => hn i,?_⟩
  calc product roots s x ≤ ∏ _i : ι,(2:ℝ) := prod_le_prod₀ (fun i _ => hn i)
          (fun i _ => by linarith only [(abs_le.mp (hb i)).2])
       _ = _ := by simp

theorem weighted_count (w : WeilBound (ZMod p)) (roots : ι → ZMod p) (inj : Function.Injective roots)
    (s : ι → ℝ) (hs : ∀ i,|s i|≤1) :
    |(∑ x,product roots s x)-(p:ℝ)|≤ softError p (Fintype.card ι) := by
  have eq : (∑ x,product roots s x)=∑ S ∈ (univ : Finset ι).powerset,(∏ i ∈ S,s i)*(rootSum (S.image roots):ℝ) := by
    simp only [product,prod_one_add]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    simp only [rootSum,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib,prod_image (fun i _ j _ h => inj h),map_prod,Int.cast_prod]
    rfl
  have unit (S : Finset ι) : |∏ i ∈ S,s i|≤1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hs i)
  rw [eq,←add_sum_erase _ _ (empty_mem_powerset _)]
  simp only [prod_empty,image_empty,rootSum_empty,ZMod.card,Int.cast_natCast,one_mul,add_sub_cancel_left]
  unfold softError
  rw [←sum_subsetBound _ ι]
  apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro S hS
  have ne := (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS)).image roots
  have b := abs_rootSum_le w ne
  rw [card_image_of_injective _ inj,ZMod.card] at b
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (unit S) (abs_nonneg _)).trans ((one_mul _).le.trans b)

theorem excluded_count (w : WeilBound (ZMod p)) (roots : ι → ZMod p) (inj : Function.Injective roots)
    (s : ι → ℝ) (hs : ∀ i,|s i|≤1) (used : Finset (ZMod p)) :
    (p:ℝ)-softError p (Fintype.card ι)-2^Fintype.card ι*used.card ≤ ∑ x ∈ usedᶜ,product roots s x ∧
    (∑ x ∈ usedᶜ,product roots s x)≤(p:ℝ)+softError p (Fintype.card ι) := by
  have h := abs_le.mp (weighted_count w roots inj s hs)
  have total := sum_compl_add_sum used (product roots s)
  have upper : (∑ x ∈ used,product roots s x)≤(2:ℝ)^Fintype.card ι*used.card := by
    apply (sum_le_sum (fun x (_ : x∈used) => (product_bounds roots s hs x).2)).trans_eq
    simp [mul_comm]
  have lower := sum_nonneg (fun x (_ : x∈used) => (product_bounds roots s hs x).1)
  constructor <;> linarith only [h.1,h.2,total,upper,lower]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
