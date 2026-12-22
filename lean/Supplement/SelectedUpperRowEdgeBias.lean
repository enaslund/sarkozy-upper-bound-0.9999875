module

public import Supplement.SelectedUpperRowLayerMiddleSingleton

/-! The character bias between two strict pin cells. The endpoints can
have up to nine frozen neighbours each. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.PartV
variable {p : ℕ} [Fact p.Prime]

def coefficient (i j : ℕ) : ℕ := if i=0 ∨ j=0 then 0 else
  if i=1 ∧ j=1 then 1 else (2*((if 2 ≤ i then i else j)/2))*(i+j-1)+1

def cost (m a b : ℕ) : ℕ :=
  (∑i∈range (a+1),∑j∈range (b+1),a.choose i*b.choose j*coefficient i j)+2*m*(2^a+2^b)

theorem fold_budget : ∀a b : Fin 6,a.val+b.val≤6 → cost 16 a.val b.val≤1350 := by decide +kernel

omit [Fact p.Prime] in
private theorem coeff_le (hp : 10^14≤p) {i j : ℕ} (hi : i≤9) (hj : j≤9) :
    twoVarCoeff p i j ≤ coefficient i j := by
  have H : 1/√(p:ℝ)≤1/10000000 := by rw [one_div];exact RowFoldE.inv_sqrt_le hp
  have H0 : 0≤1/√(p:ℝ) := by positivity
  have H2 := pow_le_pow_left₀ H0 H 2
  interval_cases i <;> interval_cases j <;>
    norm_num [twoVarCoeff,coefficient,Target.twoVarBound,Target.gam,one_div] at H H2 ⊢ <;>
    linarith only [H,H2]

/-- A cell is a strictly signed neighbourhood outside the full frozen image. -/
structure Cell (X : Finset (ZMod p)) where
  roots : Finset (ZMod p)
  contained : roots ⊆ X
  sgn : ZMod p→ℤ
  pm : ∀z∈roots,sgn z=1 ∨ sgn z= -1
  bounded : ∀z,|sgn z|≤1

def Cell.values {X : Finset (ZMod p)} (A : Cell X) :=
  univ.filter fun y=>y∉X ∧ ∀z∈A.roots,quadraticChar (ZMod p) (y-z)=A.sgn z

def Cell.soft {X : Finset (ZMod p)} (A : Cell X) (y : ZMod p) : ℤ :=
  ∏z∈A.roots,(1+A.sgn z*quadraticChar (ZMod p) (y-z))

private theorem soft_indicator {X : Finset (ZMod p)} (A : Cell X) {y : ZMod p} (hy : y∉X) :
    (A.soft y:ℝ)=if y∈A.values then (2:ℝ)^A.roots.card else 0 := by
  have h := prod_soft_eq (F:=ZMod p) (fun z : A.roots=>z.1) (fun z=>A.sgn z.1) (fun z=>A.pm z z.2)
    (x:=y) (fun z e=>hy (e ▸ A.contained z.2))
  rw [Fintype.card_coe] at h
  unfold Cell.soft
  rw [←prod_coe_sort A.roots,h]
  simp [Cell.values,hy]

private theorem graded_small {d : ℕ} (hd : d≤9) : gradedA d≤1538 ∧ gradedB d≤255 ∧ (2:ℝ)^d≤512 := by
  interval_cases d <;> norm_num [gradedA,gradedB]

omit [Fact p.Prime] in
private theorem root_size (hp : 10^14≤p) : 1540*√(p:ℝ)+18000≤(p:ℝ)/1000 := by
  have s : 10^7 ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (by norm_num : (10^7)^2=10^14).trans_le hp)
  nlinarith only [s,mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg (p:ℝ)),Real.mul_self_sqrt (Nat.cast_nonneg p)]

private theorem soft_mass (hp : 10^14≤p) (W : WeilBound (ZMod p)) {X : Finset (ZMod p)} (A : Cell X)
    (d : A.roots.card≤9) : ((∑y,A.soft y:ℤ):ℝ) ≤ 2*p := by
  have h := soft_count_bound W (fun z : A.roots=>z.1) Subtype.val_injective
    (fun z=>A.sgn z.1) (fun z=>A.pm z z.2)
  have e (y : ZMod p) : (∏ i : A.roots,(1+A.sgn i.1*quadraticChar (ZMod p) (y-i.1)))=A.soft y := by
    unfold Cell.soft
    rw [←prod_coe_sort A.roots]
  simp only [Fintype.card_coe,ZMod.card,e] at h
  change |((∑y,A.soft y:ℤ):ℝ)-p|≤_ at h
  linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right (graded_small d).1
    (Real.sqrt_nonneg (p:ℝ)),(graded_small d).2.1,root_size hp,Real.sqrt_nonneg (p:ℝ),Nat.cast_nonneg (α:=ℝ) p]

theorem size (hp : 10^14≤p) (W : WeilBound (ZMod p)) {X : Finset (ZMod p)} (hX : X.card≤34)
    (A : Cell X) (d : A.roots.card≤9) : (p:ℝ)*(999/1000) ≤ 2^A.roots.card*A.values.card := by
  have h := (extension_bounds W (fun z : A.roots=>z.1) Subtype.val_injective (fun z=>A.sgn z.1)
    (fun z=>A.pm z z.2) X (fun z=>A.contained z.2)).2
  have eq : admissible (fun z : A.roots=>z.1) (fun z=>A.sgn z.1) X=A.values := by ext y;simp [Cell.values,admissible]
  rw [eq,Fintype.card_coe,ZMod.card] at h
  have H := graded_small d
  have Hx : (X.card:ℝ)≤34 := by exact_mod_cast hX
  linarith only [h,mul_le_mul_of_nonneg_right H.1 (Real.sqrt_nonneg (p:ℝ)),H.2.1,
    mul_le_mul H.2.2 Hx (Nat.cast_nonneg _) (by norm_num),root_size hp,Real.sqrt_nonneg (p:ℝ)]

theorem bias (hp : 10^14≤p) (h2 : p≠2) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    {X : Finset (ZMod p)} {m : ℕ} (hX : X.card≤ m) (A B : Cell X) (da : A.roots.card≤9) (db : B.roots.card≤9) :
    (2:ℝ)^(A.roots.card+B.roots.card)*|∑y∈A.values,∑z∈B.values,((quadraticChar (ZMod p) (z-y):ℤ):ℝ)|≤(cost m A.roots.card B.roots.card:ℝ)*p := by
  have H := two_variable_restricted TV h2 A.roots B.roots ∅ ∅ (by simp) (by simp) A.sgn B.sgn
    A.pm B.pm A.bounded B.bounded (m:=m) (Su:=2) (Sv:=2) X X (soft_mass hp W A da) (soft_mass hp W B db) hX hX
  simp only [prod_empty,map_one,one_mul,card_empty,add_zero] at H
  let a := A.roots.card
  let b := B.roots.card
  let χ := fun (z : ZMod p)=>((quadraticChar (ZMod p) z:ℤ):ℝ)
  have sub (A : Cell X) : A.values⊆Xᶜ := fun _ h=>mem_compl.mpr (mem_filter.mp h).2.1
  have eq : ∑y∈Xᶜ,∑z∈Xᶜ,(A.soft y:ℝ)*(B.soft z:ℝ)*χ (z-y) =
      2^(a+b)*(∑y∈A.values,∑z∈B.values,χ (z-y)) := by
    rw [pow_add,mul_sum]
    calc
      _ = ∑y∈Xᶜ,if y∈A.values then (2:ℝ)^a*2^b*∑z∈B.values,χ (z-y) else 0 := by
        apply sum_congr rfl;intro y hy
        rw [soft_indicator A (mem_compl.mp hy)]
        by_cases u : y∈A.values
        · simp only [ite_eq_left u]
          calc
            _ = ∑z∈Xᶜ,if z∈B.values then (2:ℝ)^a*2^b*χ (z-y) else 0 := by
              apply sum_congr rfl;intro z hz
              rw [soft_indicator B (mem_compl.mp hz)]
              split <;> ring
            _ = _ := by rw [sum_ite_mem,inter_eq_right.mpr (sub B),mul_sum]
        · simp [u]
      _ = _ := by rw [sum_ite_mem,inter_eq_right.mpr (sub A)]
  change |∑y∈Xᶜ,∑z∈Xᶜ,(A.soft y:ℝ)*(B.soft z:ℝ)*χ (z-y)|≤_ at H
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(a+b))] at H
  apply H.trans
  have C : (∑i∈range (a+1),∑j∈range (b+1),(a.choose i:ℝ)*b.choose j*twoVarCoeff p i j) ≤
      ((∑i∈range (a+1),∑j∈range (b+1),a.choose i*b.choose j*coefficient i j:ℕ):ℝ) := by
    push_cast
    apply sum_le_sum;intro i hi
    apply sum_le_sum;intro j hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact coeff_le hp (by have := mem_range.mp hi;omega) (by have := mem_range.mp hj;omega)
  push_cast at C
  unfold cost
  push_cast
  change (p:ℝ)*(∑i∈range (a+1),∑j∈range (b+1),(a.choose i:ℝ)*b.choose j*twoVarCoeff p i j)+m*(2^a*2+2^b*2)*p≤
    ((∑i∈range (a+1),∑j∈range (b+1),(a.choose i:ℝ)*b.choose j*coefficient i j)+2*m*(2^a+2^b))*p
  nlinarith only [mul_le_mul_of_nonneg_left C (Nat.cast_nonneg (α:=ℝ) p)]


/-- Either ordering of the endpoints bounds the same absolute bias. -/
def best (m a b : ℕ) := min (cost m a b) (cost m b a)

theorem either_bias (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    {X : Finset (ZMod p)} {m : ℕ} (hX : X.card≤ m) (A B : Cell X) (da : A.roots.card≤9) (db : B.roots.card≤9) :
    (2:ℝ)^(A.roots.card+B.roots.card)*|∑y∈A.values,∑z∈B.values,((quadraticChar (ZMod p) (z-y):ℤ):ℝ)|≤(best m A.roots.card B.roots.card:ℝ)*p := by
  have f := bias hp (by omega : p≠2) W TV hX A B da db
  have e := bias hp (by omega : p≠2) W TV hX B A db da
  have rev : (∑z∈B.values,∑y∈A.values,((quadraticChar (ZMod p) (y-z):ℤ):ℝ))=
      -(∑y∈A.values,∑z∈B.values,((quadraticChar (ZMod p) (z-y):ℤ):ℝ)) := by
    rw [sum_comm]
    simp only [←sum_neg_distrib]
    apply sum_congr rfl;intro y _
    apply sum_congr rfl;intro z _
    exact_mod_cast ReservedFold.chi_rev h3 z y
  rw [add_comm B.roots.card,rev,abs_neg] at e
  unfold best
  rcases min_choice (cost m A.roots.card B.roots.card) (cost m B.roots.card A.roots.card) with h|h <;> rw [h]
  · exact f
  · exact e

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
