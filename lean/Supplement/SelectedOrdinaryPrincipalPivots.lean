module

public import Supplement.SelectedOrdinaryPrincipalH5
public import Supplement.SelectedOrdinaryPrincipalMonomials

/-! With at most one nonpivot exterior label fixed, all active monomials give
distinct moving-root sets of rank two through five. This remains valid when
the pivot itself happens to collide with its predecessor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]

def roots (b : Flat p) (E : Finset (ZMod p)) (U : Finset I) : Finset (ZMod p) := U.image b ∪ E
noncomputable def bias (p : ℕ) (T : Finset I) (m : ℕ) : ℝ :=
  ∑U∈activePins T,(weight T U:ℝ)*((if Odd (U.card+m) then 1 else 0)/(p:ℝ))
noncomputable def pivotRaw (b : Flat p) (T : Finset I) (E : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  (FiniteLaw.uniform (ZMod p)).expect (fun y=>ideal b T y*(∏t∈E,chiR p (y-t))*chiR p (y-z))

omit [Fact p.Prime] in
theorem block_disjoint (b : Flat p) {E : Finset (ZMod p)} (sep : ∀k,b k∉E) (U : Finset I) :
    Disjoint (U.image b) E := by
  apply disjoint_left.mpr
  intro v h hv
  obtain ⟨i,_,rfl⟩:=mem_image.mp h
  exact sep i hv

omit [Fact p.Prime] in
theorem roots_card {b : Flat p} (hb : Function.Injective b) {E : Finset (ZMod p)} (sep : ∀k,b k∉E) (U : Finset I) :
    (roots b E U).card=U.card+E.card := by
  rw [roots,card_union_of_disjoint (block_disjoint b sep U),card_image_of_injective U hb]

omit [Fact p.Prime] in
theorem roots_injective {b : Flat p} (hb : Function.Injective b) {E : Finset (ZMod p)} (sep : ∀k,b k∉E) :
    Function.Injective (roots b E) := by
  intro U V eq
  ext i
  have mem (S : Finset I) : b i∈roots b E S ↔ i∈S := by simp [roots,sep i,hb.eq_iff]
  exact (mem U).symm.trans ((congrArg (b i∈·) eq).to_iff.trans (mem V))

theorem one_pivot {b : Flat p} (hb : Function.Injective b) {E : Finset (ZMod p)} (sep : ∀k,b k∉E) (U : Finset I) (z : ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (fun y=>mon b U y*(∏t∈E,chiR p (y-t))*chiR p (y-z))+
      ((if Odd (U.card+E.card) then 1 else 0)/(p:ℝ))=tau p (roots b E U) z := by
  simp only [FiniteLaw.expect_uniform,ZMod.card,tau,roots_card hb sep,one_div,Int.cast_sum,map_mul,map_prod,Int.cast_mul,Int.cast_prod]
  have eq (y : ZMod p) : (∏a∈roots b E U,((quadraticChar (ZMod p) (y-a):ℤ):ℝ))=mon b U y*∏t∈E,chiR p (y-t) := by
    rw [roots,prod_union (block_disjoint b sep U),prod_image (fun _ _ _ _ h=>hb h)]
    rfl
  simp only [eq,chiR]
  ring

theorem pivot_formula {b : Flat p} (hb : Function.Injective b) {E : Finset (ZMod p)} (sep : ∀k,b k∉E) (T : Finset I) (z : ZMod p) :
    pivotRaw b T E z+bias p T E.card=∑U∈activePins T,(weight T U:ℝ)*tau p (roots b E U) z := by
  unfold pivotRaw ideal bias
  simp only [sum_mul,expect_finset_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro U _
  rw [←one_pivot hb sep U z,mul_add,←FiniteLaw.expect_const_mul]
  congr 1
  apply FiniteLaw.expect_congr;intro y;ring

theorem pivot_energy (hp : 10^14≤p) (W : WeilBound (ZMod p)) (moving : MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i : I) {T : Finset I} {E : Finset (ZMod p)}
    (sep : ∀k,b k∉E) (length : T.card=E.card+1) (small : T.card≤2) :
    let r := (√(p:ℝ))⁻¹
    (Base.sites hp W hb i).expect (fun z=>(pivotRaw b T E z+bias p T E.card)^2)≤
      (1+11*r)*r^2*((squareMass T:ℝ)+2833*r*(pinMass T:ℝ)^2) := by
  classical
  intro r
  let D := activePins T
  let R (U : ↥D) := roots b E U.val
  let a (U : ↥D) := (weight T U.val:ℝ)
  have ranks (U : ↥D) : 2≤(R U).card ∧ (R U).card≤5 := by
    change 2≤(roots b E U.val).card ∧ _
    rw [roots_card hb sep]
    have n:=card_pins U.property
    omega
  have q:=h5 hp W moving hb i R ((roots_injective hb sep).comp Subtype.val_injective) ranks a
  have eq (z) : pivotRaw b T E z+bias p T E.card=∑U:↥D,a U*tau p (R U) z := by
    rw [sum_coe_sort D (fun U=>(weight T U:ℝ)*tau p (roots b E U) z)]
    exact pivot_formula hb sep T z
  have sq : (∑U:↥D,a U^2)=(squareMass T:ℝ) := by
    rw [sum_coe_sort D (fun U=>(weight T U:ℝ)^2)]
    simp only [squareMass,Int.cast_sum,Int.cast_pow,D]
  have am : pivL a=(pinMass T:ℝ) := by
    unfold pivL
    rw [sum_coe_sort D (fun U=>|(weight T U:ℝ)|)]
    simp only [pinMass,Int.cast_sum,Int.cast_abs,D]
  simp_rw [eq]
  simpa only [sq,am] using q

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
