module
public import Supplement.PhysicalUpperLineDenseLowArmRows
import all Supplement.PhysicalUpperLineDenseLowMixedForms

/-! Exact rational support prices for the nonconstant one-sided star trace.
All two-point traces are constant on the feasible chart and disappear on
centred test functions. -/
@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.Recentering Sarkozy.Cuts
variable {p : ℕ} [Fact p.Prime] {s : Bool}

def neighbors (D : Insertion.Coeff) (j : I) : Finset I := univ.filter fun i=>D i j≠0
def sets (D : Insertion.Coeff) (j : I) := (neighbors D j).powerset.filter fun S=>2≤S.card
def coeff (D : Insertion.Coeff) (j : I) (S : Finset I) : ℚ := ∏ i∈S,D i j
def dfee (S : Finset I) : ℕ := if S.card=2 then 0 else S.card-1
def cost (D : Insertion.Coeff) : ℚ := ∑ j,∑ S∈sets D j,|coeff D j S| * dfee S

private theorem sparse (D : Insertion.Coeff) (x : I→ZMod p) :
    arm D x=∑ j,∑ S∈sets D j,(coeff D j S:ℝ)*starMean S x := by
  unfold arm
  apply sum_congr rfl
  intro j _
  simp only [coeff,Rat.cast_prod]
  apply (sum_subset ?_ ?_).symm
  · intro S h
    exact mem_supports.mpr (mem_filter.mp h).2
  · intro S hS no
    have n : ¬S⊆neighbors D j := fun hh=>no (mem_filter.mpr ⟨mem_powerset.mpr hh,mem_supports.mp hS⟩)
    obtain ⟨i,hi,ni⟩:=not_subset.mp n
    have z : D i j=0 := by simpa [neighbors] using ni
    rw [prod_eq_zero hi (by simp [z]),zero_mul]

private noncomputable def pairConst (p : ℕ) (S : Finset I) : ℝ := if S.card=2 then -(p:ℝ)⁻¹ else 0

private theorem trace (hp : p≠2) (w : WeilBound (ZMod p)) (x : I→ZMod p) (hx : Function.Injective x)
    (S : Finset I) (hS : 2≤S.card) : |starMean S x-pairConst p S|≤(dfee S:ℝ)*rp p := by
  by_cases two : S.card=2
  · obtain ⟨i,j,ij,eq⟩:=exists_pair_of_card_two two
    have val:=starMean_pair hp x (fun eq=>ij (hx eq))
    rw [←eq] at val
    simp [pairConst,dfee,two,val]
  · have c : ((S.card-1:ℕ):ℝ)=(S.card:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤S.card),Nat.cast_one]
    simpa only [pairConst,dfee,two,ite_false,sub_zero,c] using
      abs_starMean_le w (card_pos.mp (by omega):S.Nonempty) x hx.injOn

theorem pointwise (D : Insertion.Coeff) (hp : p≠2) (w : WeilBound (ZMod p)) :
    ∃ c : ℝ,∀ x : I→ZMod p,Function.Injective x → |arm D x-c|≤(cost D:ℝ)*rp p := by
  refine ⟨∑ j,∑ S∈sets D j,(coeff D j S:ℝ)*pairConst p S,?_⟩
  intro x hx
  rw [sparse,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,←mul_sub]
  simp only [cost,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Rat.cast_abs,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro S hs
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace hp w x hx S (mem_filter.mp hs).2) (abs_nonneg _)

theorem one_side (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (hp : p≠2) (w : WeilBound (ZMod p)) (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) :
    |High.form (halfLaw hn) (High.star D) f (fun _=>1)|≤(cost D:ℝ)*rp p*nrm (halfLaw hn) f := by
  let μ:=halfLaw hn
  obtain ⟨c,hc⟩:=row hn D
  obtain ⟨b,hb⟩:=pointwise (p:=p) D hp w
  let R:=fun x : I→ZMod p=>(arm D x-b)
  have pos : 0≤(cost D:ℝ)*rp p := by unfold cost rp; positivity
  have norm := Low.row_nrm μ R pos (fun x hx=>hb x (by
    have feasible : x∈injLabellings (ZMod p) (halfGraph s) := by
      by_contra no
      exact hx (ite_eq_right no)
    exact fun i j eq=>((mem_injLabellings_iff_feasible _ _).mp feasible).1 i (mem_univ _) j (mem_univ _) eq))
  have form: High.form μ (High.star D) f (fun _=>1)=ip μ R f := by
    have eq:=Low.row_form μ (High.star D) f hf false
    simp only [Bool.false_eq_true,ite_false] at eq
    rw [eq]
    simp only [Recentering.ip,R]
    change μ.expect (fun x=>((halfLaw hn).expect (High.star D x)-1)*f x)=_
    simp_rw [hc]
    simp only [sub_mul,add_mul,FiniteLaw.expect_sub,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,show μ.expect f=0 from hf,mul_zero,zero_add,one_mul,sub_zero]
  rw [form]
  exact (abs_ip_le μ R f).trans (mul_le_mul_of_nonneg_right norm (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
