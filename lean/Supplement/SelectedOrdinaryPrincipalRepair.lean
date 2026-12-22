module

public import Supplement.SelectedOrdinaryPrincipalOldLaw
public import Supplement.SelectedOrdinaryPrincipalRidges

/-! Removal of the old-root constant and two-root residues after restriction to the true injective exterior. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws
variable {p : ℕ} [Fact p.Prime]

theorem softSite_sum (h3 : p%4=3) (b : Flat p) (j : I) (z : ZMod p) :
    softSite b j z=∑U∈oldSets,(pinSignProd j U:ℝ)*mon b U z := by
  have c (i : I) : chiR p ((pinSign i j:ℤ):ZMod p)=(pinSign i j:ℝ) := by
    rcases signs false i j with h|h|h <;> change pinSign i j=_ at h <;> rw [h] <;> norm_num [chiR,chi_neg_one h3]
  have e : softSite b j z=∏i∈old j,(1+(pinSign i j:ℝ)*chiR p (z-b i)) := by
    unfold softSite Column.value Column.oldN
    rw [prod_disjSum,prod_empty,mul_one]
    apply prod_congr rfl;intro i _
    change 1+chiR p ((pinSign i j:ZMod p)*(z-b i))=_
    rw [chiR_mul,c]
  rw [e,prod_one_add]
  calc _ = ∑U∈(old j).powerset,(pinSignProd j U:ℝ)*mon b U z := by
             apply sum_congr rfl;intro U _;simp only [pinSignProd,mon,Int.cast_prod,prod_mul_distrib]
       _ = _ := by
             apply sum_subset (fun U hu=>mem_biUnion.mpr ⟨j,mem_univ _,hu⟩)
             intro U _ no
             have clear : pinSignProd j U=0 := by by_contra nz;exact no (mem_powerset.mpr (subset_old nz))
             rw [clear,Int.cast_zero,zero_mul]

theorem full_sum (h3 : p%4=3) (b : Flat p) (T : Finset I) (z : ZMod p) :
    full b T z=∑U∈oldSets,(weight T U:ℝ)*mon b U z := by
  simp only [full,softSite_sum h3,mul_sum,weight_eq,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm];apply sum_congr rfl;intro U _;apply sum_congr rfl;intro j _;ring

def excludedMonomials (T : Finset I) := oldSets \ activePins T

theorem full_minus_ideal (h3 : p%4=3) (ν : I→FiniteLaw (ZMod p)) (b : Flat p) (T : Finset I) (x : Flat p) :
    wOp ν T (full b T) x-wOp ν T (ideal b T) x=∑U∈excludedMonomials T,(weight T U:ℝ)*wOp ν T (mon b U) x := by
  rw [map_sub,←map_sum]
  apply congrArg (fun g=>wOp ν T g x)
  funext z
  rw [full_sum h3]
  change (∑U∈oldSets,_)-(∑U∈activePins T,_)=∑U∈oldSets \ activePins T,_
  have sub : activePins T ⊆ oldSets := filter_subset ..
  exact sub_eq_iff_eq_add.mpr (sum_sdiff sub).symm

theorem weight_empty (T : Finset I) : |(weight T ∅:ℝ)|≤(absMass T:ℝ) := by
  simp only [weight_eq,pinSignProd,prod_empty,mul_one,absMass,Int.cast_sum,Int.cast_abs]
  exact abs_sum_le_sum_abs .. 

theorem low_bound (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b x : Flat p}
    (hb : Function.Injective b) (good : x∈S b) (T : Finset I) (ne : T.Nonempty) :
    let ν:=Base.sites hp W hb
    |wOp ν T (full b T) x-wOp ν T (ideal b T) x|≤(absMass T:ℝ)*(51/(p:ℝ)) := by
  intro ν
  let fee:=(absMass T:ℝ)*(51/(p:ℝ))
  have t0 : 0<T.card := card_pos.mpr ne
  have price0 : 0≤fee := mul_nonneg ((by exact_mod_cast absMass_nonneg T : (0:ℝ)≤(absMass T:ℝ))) (by positivity)
  have pt (U : Finset I) (m : U∈excludedMonomials T) :
      |(weight T U:ℝ)*wOp ν T (mon b U) x| ≤ if U=∅ then fee else 0 := by
    have e:=mem_sdiff.mp m
    have small : U.card+T.card<3 := by by_contra! no;exact e.2 (mem_filter.mpr ⟨e.1,no⟩)
    by_cases one : T.card=1
    · obtain ⟨i,eq⟩:=card_eq_one.mp one
      have q:=singleton_low hp h3 W hb good i U (by omega)
      subst T
      rw [q,mul_zero,abs_zero]
      split <;> first | exact price0 | apply le_rfl
    · have tu : T.card=2 := by omega
      have nil : U=∅ := card_eq_zero.mp (by omega)
      subst U
      rw [ite_eq_left rfl,abs_mul]
      exact mul_le_mul (weight_empty T) (pair_ridge hp h3 W hb good T tu) (abs_nonneg _) ((by exact_mod_cast absMass_nonneg T : (0:ℝ)≤(absMass T:ℝ)))
  rw [full_minus_ideal h3]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum pt)).trans
  rw [sum_ite_eq']
  split <;> first | apply le_rfl | exact price0

theorem ideal_comparison (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let ν:=Base.sites hp W hb
    let μ:=Base.law hp W hb
    nrm μ (fun x=>principal ν x-(∑T∈supports,wOp ν T (ideal b T) x)) ≤1000000*(√(p:ℝ))⁻¹^2 := by
  intro ν μ
  let H:=sumOps ν (full b)
  let J:=sumOps ν (ideal b)
  let r:=(√(p:ℝ))⁻¹
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have fine : nrm μ (fun x=>H x-J x)≤50000/(p:ℝ) := by
    apply nrm_le_of_abs_le μ _ (by positivity)
    intro x hx
    have good : x∈S b := by by_contra n;exact hx (ite_eq_right n)
    change |(∑T∈supports,wOp ν T (full b T) x)-(∑T∈supports,wOp ν T (ideal b T) x)|≤_
    rw [←sum_sub_distrib]
    apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun T m=>low_bound hp h3 W hb good T (nonempty_iff_ne_empty.mpr (mem_erase.mp m).1)))).trans
    rw [←sum_mul]
    have z : (∑T∈supports,(absMass T:ℝ))≤960 := by exact_mod_cast total_abs
    apply (mul_le_mul_of_nonneg_right z (show (0:ℝ)≤51/(p:ℝ) by positivity)).trans
    simp only [div_eq_mul_inv]
    linarith only [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]
  have fullPrice := (Column.strict_change hp W hb (fun x=>principal ν x-H x)).trans
    (mul_le_mul_of_nonneg_left (full_norm hp h3 W hb) (by norm_num : (0:ℝ)≤1001/1000))
  have eq : (fun x=>principal ν x-J x)=(fun x=>(principal ν x-H x)+(H x-J x)) := by funext x;ring
  change nrm μ (fun x=>principal ν x-J x)≤1000000*r^2
  rw [eq]
  apply (Cuts.nrm_add_le μ _ _).trans
  apply (add_le_add fullPrice fine).trans
  rw [div_eq_mul_inv (550000:ℝ),div_eq_mul_inv (50000:ℝ),←rr]
  linarith only [sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
