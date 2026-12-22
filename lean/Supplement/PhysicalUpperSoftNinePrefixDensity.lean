module

public import Supplement.PhysicalUpperSoftNineSequential

/-! The order-independent weighted density on a partially occupied graph.
Adding a fresh label reproduces its exact signed edge factors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
variable {p : ℕ} [Fact p.Prime] {V : Type*} [LinearOrder V]

noncomputable def pair (D : V → V → ℚ) (x : V → ZMod p) (i j : V) : ℝ :=
  1+(D i j:ℝ)*chiRe (x j-x i)

noncomputable def ordered (D : V → V → ℚ) (x : V → ZMod p) (i j : V) : ℝ :=
  if i<j then pair D x i j else 1

omit [LinearOrder V] in
theorem pair_symm (h3 : p%4=3) (D : V → V → ℚ) (skew : ∀ i j,D j i= -D i j) (x : V → ZMod p) (i j : V) :
    pair D x j i=pair D x i j := by
  unfold pair
  have eq : chiRe (x i-x j)= -chiRe (x j-x i) :=
    (congrArg (fun t : ZMod p => chiRe t) (by abel : x i-x j= -(x j-x i))).trans
      (chiRe_neg (p:=p) (by omega) h3 (x j-x i))
  rw [skew i j,eq,Rat.cast_neg,neg_mul_neg]

omit [LinearOrder V] in
private theorem pair_nn (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (x : V → ZMod p) (i j : V) : 0≤pair D x i j := by
  have b := (product_bounds (fun _ : Unit => x i) (fun _ => (D i j:ℝ)) (fun _ => by exact_mod_cast h i j) (x j)).1
  simpa only [product,Fintype.prod_unique,pair] using b

noncomputable def rectangle (D : V → V → ℚ) (A : Finset V) (x : V → ZMod p) :=
  ∏ i ∈ A,∏ j ∈ A,ordered D x i j

noncomputable def graphPrefix (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (A : Finset V) : Prefix p V A where
  value x := if Set.InjOn x A then rectangle D A x else 0
  nonneg x := by
    split
    · exact prod_nonneg fun i _ => prod_nonneg fun j _ => by unfold ordered; split; exact pair_nn D h x i j; norm_num
    · rfl
  distinct x hx := by split at hx <;> simp_all
  onSet x y he := by
    have agree : Set.EqOn x y A := he
    have eq : Set.InjOn x A ↔ Set.InjOn y A := ⟨fun b => b.congr agree,fun b => b.congr agree.symm⟩
    simp only [eq]
    split
    · exact prod_congr rfl fun i hi => prod_congr rfl fun j hj => by simp only [ordered,pair,he i hi,he j hj]
    · rfl

omit [LinearOrder V] in
private theorem new_factors (D : V → V → ℚ) (A : Finset V) (v : V) (x : V → ZMod p) :
    product (fun i : neighbors D A v => x i) (fun i => (D i v:ℝ)) (x v)= ∏ i ∈ A,pair D x i v := by
  change (∏ i : neighbors D A v,pair D x (i:V) v)=_
  rw [Finset.prod_coe_sort (neighbors D A v) (fun i => pair D x i v)]
  apply prod_subset (filter_subset ..)
  intro i hiA hi
  have zero : D i v=0 := by by_contra hn; exact hi (mem_filter.mpr ⟨hiA,hn⟩)
  simp only [pair,zero,Rat.cast_zero,zero_mul,add_zero]

private theorem rectangle_insert (h3 : p%4=3) (D : V → V → ℚ) (skew : ∀ i j,D j i= -D i j)
    (A : Finset V) (v : V) (hv : v∉A) (x : V → ZMod p) :
    rectangle D (insert v A) x=rectangle D A x*∏ i ∈ A,pair D x i v := by
  have p1 (i : V) (hi : i∈A) : ordered D x v i*ordered D x i v=pair D x i v := by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hi hv) with h|h
    · simp [ordered,h,not_lt_of_gt h]
    · simp only [ordered,h,not_lt_of_gt h,ite_true,ite_false,mul_one]
      exact pair_symm h3 D skew x i v
  unfold rectangle
  have diag : ordered D x v v=1 := by simp [ordered]
  simp only [prod_insert hv,diag,one_mul,prod_mul_distrib]
  rw [←mul_assoc,mul_comm _ (∏ i ∈ A,∏ j ∈ A,ordered D x i j),←prod_mul_distrib]
  exact congrArg _ (prod_congr rfl p1)

theorem graphPrefix_extend (h3 : p%4=3) (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (skew : ∀ i j,D j i= -D i j)
    (A : Finset V) (v : V) (hv : v∉A) (x : V → ZMod p) :
    ((graphPrefix D h A).extend D h v hv).value x=(graphPrefix D h (insert v A)).value x := by
  have dis : x v∉A.image x ↔ x v∉x '' (A:Set V) := by simp
  change (if Set.InjOn x A then _ else 0)*fresh D A v x (x v)=if Set.InjOn x (insert v A : Finset V) then _ else 0
  have ins : Set.InjOn x (↑(insert v A):Set V) ↔ Set.InjOn x A ∧ x v∉x '' (A:Set V) := by rw [coe_insert,Set.injOn_insert hv]
  by_cases ha : Set.InjOn x A
  · by_cases hc : x v∈A.image x
    · have c := mt dis.mpr (not_not.mpr hc)
      have fail := fun hIns => c (ins.mp hIns).2
      rw [ite_eq_left ha,ite_eq_right fail]
      simp [fresh,hc]
    · rw [ite_eq_left ha,ite_eq_left (ins.mpr ⟨ha,dis.mp hc⟩)]
      simp only [fresh,ite_eq_right hc,new_factors,rectangle_insert h3 D skew A v hv]
  · rw [ite_eq_right ha,ite_eq_right (fun hv => ha (ins.mp hv).1),zero_mul]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
