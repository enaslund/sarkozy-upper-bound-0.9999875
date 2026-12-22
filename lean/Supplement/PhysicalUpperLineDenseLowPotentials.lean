module

public import Supplement.PhysicalUpperLineDenseLowMarkov
public import Supplement.PhysicalUpperInvariantCoupling

/-! The two-step minorization and the marginal equations give uniform bounds on
the potentials of the existing corrected law, with zero extension off support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low

open Finset Sarkozy.F7Repair
variable {X : Type*} [Fintype X] {ν : FiniteLaw (X×X)} {m : FiniteLaw X}

theorem bounded_potentials {C U : ℝ} (Q : LE.InvariantCoupling ν m C) (u0 : 0≤U)
    (diffX : ∀ x, |m.weight x-mX ν x|≤U*mX ν x)
    (diffY : ∀ y, |m.weight y-mY ν y|≤U*mY ν y)
    (contract : ∀ b : SY ν→ℝ,(resY ν).expect b=0 → ∀ B : ℝ, 0≤B →
      (∀ t, |b t|≤B) → ∀ z,|condB ν (condA ν b) z|≤(1/16)*B) :
    ∃ A B : X→ℝ,(∀ x,|A x|≤(47/15)*U) ∧ (∀ y,|B y|≤(32/15)*U) ∧
      ∀ x y,Q.law.weight (x,y)=ν.weight (x,y)*(1+A x+B y) := by
  classical
  obtain ⟨f,g,_,_,rep⟩ := Q.additive
  let c := (resY ν).expect (fun y=>g y.1)
  let a := fun x : SX ν=>f x.1+c
  let b := fun y : SY ν=>g y.1-c
  have center : (resY ν).expect b=0 := by simp [b,c,FiniteLaw.expect_sub]
  have eq (x : SX ν) (y : SY ν) : Q.law.weight (x.1,y.1)=ν.weight (x.1,y.1)*(1+a x+b y) := by
    rw [rep]; dsimp only [a,b]; ring
  have eqX (x : SX ν) : mX ν x.1*(a x+condA ν b x)=m.weight x.1-mX ν x.1 := by
    have row : (∑ y : SY ν, Q.law.weight (x.1,y.1))=m.weight x.1 :=
      (sum_SY ν (fun y=>Q.law.weight (x.1,y)) (fun y hy=>by
        rw [rep,weight_eq_zero_of_mY ν hy,zero_mul])).trans (Q.left x.1)
    simp_rw [eq,mul_add,mul_one] at row
    rw [sum_add_distrib,sum_add_distrib,←sum_mul,sum_SY_weight] at row
    rw [condA_apply]
    field_simp [x.2]
    nlinarith only [row]
  have eqY (y : SY ν) : mY ν y.1*(b y+condB ν a y)=m.weight y.1-mY ν y.1 := by
    have col : (∑ x : SX ν, Q.law.weight (x.1,y.1))=m.weight y.1 :=
      (sum_SX ν (fun x=>Q.law.weight (x,y.1)) (fun x hx=>by
        rw [rep,weight_eq_zero_of_mX ν hx,zero_mul])).trans (Q.right y.1)
    simp_rw [eq,mul_add,mul_one] at col
    rw [sum_add_distrib,sum_add_distrib,←sum_mul,sum_SX_weight] at col
    rw [condB_apply]
    field_simp [y.2]
    nlinarith only [col]
  let dx : SX ν→ℝ := a+condA ν b
  let dy : SY ν→ℝ := b+condB ν a
  have dxbound (x : SX ν) : |dx x|≤U := by
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (mX_nonneg ν _) x.2.symm)).mp
    rw [←abs_of_nonneg (mX_nonneg ν _) ,← abs_mul]
    change |mX ν x.1*(a x+condA ν b x)|≤_
    rw [eqX,abs_of_nonneg (mX_nonneg ν _),mul_comm]
    exact diffX x.1
  have dybound (y : SY ν) : |dy y|≤U := by
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (mY_nonneg ν _) y.2.symm)).mp
    rw [←abs_of_nonneg (mY_nonneg ν _) ,←abs_mul]
    change |mY ν y.1*(b y+condB ν a y)|≤_
    rw [eqY,abs_of_nonneg (mY_nonneg ν _),mul_comm]
    exact diffY y.1
  have hb (z : SY ν) : |b z|≤(32/15)*U := by
    obtain ⟨y,_,hy⟩ := exists_max_image univ (fun t : SY ν=>|b t|) ⟨z,mem_univ z⟩
    have M := contract b center _ (abs_nonneg (b y)) (fun t=>hy t (mem_univ t)) y
    have balance : b y=dy y-condB ν dx y+condB ν (condA ν b) y := by simp [dy,dx]; ring
    have recb := (abs_add_le (dy y-condB ν dx y) (condB ν (condA ν b) y)).trans
      (add_le_add ((abs_sub ..).trans (add_le_add (dybound y) (abs_condB ν dx dxbound y))) M)
    rw [←balance] at recb
    linarith only [recb,hy z (mem_univ z)]
  have ha (x : SX ν) : |a x|≤(47/15)*U := by
    have balance : a x=dx x-condA ν b x := by simp [dx]
    have bound := (abs_sub (dx x) (condA ν b x)).trans (add_le_add (dxbound x) (abs_condA ν b hb x))
    rw [←balance] at bound
    linarith only [bound]
  let A := fun x=>if h : mX ν x≠0 then a ⟨x,h⟩ else 0
  let B := fun y=>if h : mY ν y≠0 then b ⟨y,h⟩ else 0
  refine ⟨A,B,?_,?_,?_⟩
  · intro x; dsimp only [A]; split
    · exact ha _
    · simp only [abs_zero]; positivity
  · intro y; dsimp only [B]; split
    · exact hb _
    · simp only [abs_zero]; positivity
  · intro x y
    by_cases hx : mX ν x=0
    · rw [rep,weight_eq_zero_of_mX ν hx,zero_mul,zero_mul]
    by_cases hy : mY ν y=0
    · rw [rep,weight_eq_zero_of_mY ν hy,zero_mul,zero_mul]
    simpa only [A,B,dite_eq_left hx,dite_eq_left hy] using eq ⟨x,hx⟩ ⟨y,hy⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
