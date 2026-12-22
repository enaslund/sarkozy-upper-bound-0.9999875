module

public import Supplement.SelectedOrdinarySingleData
public import Supplement.SelectedOrdinaryMarginalFibres

/-! Strict conditional laws for one physical kernel at the selected lower floor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.Target Sarkozy.SecondOrder Sarkozy.Labellings Marginal
variable {p : ℕ} [Fact p.Prime]

noncomputable def strand (d : Bool) (b x : Flat p) (i : I) : ℝ :=
  ∑T∈Marginal.group i,(coeff d T:ℝ)*tau p (roots b x i T) (x i)

theorem strand_at (d : Bool) (b x : Flat p) (i : I) (z : ZMod p) :
    strand d b (Function.update x i z) i=∑T : Marginal.group i,(coeff d T.val:ℝ)*tau p (roots b x i T.val) z := by
  simp only [strand,roots_update,Function.update_self]
  exact (sum_coe_sort (Marginal.group i) (fun T=>(coeff d T:ℝ)*tau p (roots b x i T) z)).symm

theorem depends (d : Bool) (b : Flat p) (i : I) (x y : Flat p) (h : ∀j,j ≤ i → x j=y j) :
    strand d b x i=strand d b y i := by
  apply sum_congr rfl
  intro T hT
  have eq : roots b x i T=roots b y i T := by
    apply image_congr
    rintro (j|j) hj
    · rfl
    · exact h j (le_pivot hT (mem_of_mem_erase hj))
  rw [eq,h i le_rfl]

theorem fibre_floor (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (x : Flat p) (i : I) :
    (fibre b x i).Nonempty ∧ (p:ℝ)/16/(fibre b x i).card≤100001/100000 := by
  have ca : (A b i).card≤(fibre b x i).card+11 :=
    (card_le_card_sdiff_add_card (s:=A b i) (t:=avoid x i)).trans (Nat.add_le_add_left (avoid_card x i) _)
  have cr : ((A b i).card:ℝ)≤(fibre b x i).card+11 := by exact_mod_cast ca
  have old := (abs_le.mp (old_counts W hb i)).1
  have H := mul_le_mul_of_nonneg_right (Base.sqrt_floor hp) (Real.sqrt_nonneg (p:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at H
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have bound : (p:ℝ)/16≤(100001/100000)*(fibre b x i).card := by linarith only [H,old,cr,big]
  have pos : (0:ℝ)<(fibre b x i).card := by linarith only [bound,big]
  exact ⟨card_pos.mp (by exact_mod_cast pos),(div_le_iff₀ pos).mpr bound⟩

theorem fibre_sum (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (x : Flat p) (i : I) {v : ZMod p} (good : Function.update x i v∈S b) (f : ZMod p→ℝ) :
    (∑z,(Base.law hp W hb).weight (Function.update x i z)*f z)=((S b).card:ℝ)⁻¹*∑z∈fibre b x i,f z := by
  classical
  have wt (z : ZMod p) : (Base.law hp W hb).weight (Function.update x i z)=
      if z∈fibre b x i then ((S b).card:ℝ)⁻¹ else 0 := by
    change (if Function.update x i z ∈S b then _ else 0)=_
    simp only [fibre_mem good]
  simp only [wt,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
