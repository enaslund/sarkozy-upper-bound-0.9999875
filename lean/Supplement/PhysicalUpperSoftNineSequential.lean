module

public import Supplement.PhysicalUpperSoftNineInsertion
public import Sarkozy.JointRows.StarHoeffding

/-! A graded insertion in any order. Fixed coordinates may have arbitrary
laws. Only the inserted coordinate is averaged uniformly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.FiveType.Blocks Sarkozy.JointRows.Star
variable {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]

structure Prefix (p : ℕ) (V : Type*) [DecidableEq V] (A : Finset V) where
  value : (V → ZMod p) → ℝ
  nonneg : ∀ x,0≤value x
  onSet : ∀ x y,(∀ i ∈ A,x i=y i) → value x=value y
  distinct : ∀ x,value x≠0 → Set.InjOn x A

def neighbors (D : V → V → ℚ) (A : Finset V) (v : V) := A.filter fun i => D i v≠0

noncomputable def fresh (D : V → V → ℚ) (A : Finset V) (v : V) (x : V → ZMod p) (t : ZMod p) :=
  if t∈A.image x then 0 else
    product (fun i : neighbors D A v => x i) (fun i => (D i v:ℝ)) t

omit [Fintype V] [DecidableEq V] in
theorem fresh_congr (D : V → V → ℚ) (A : Finset V) (v : V) {x y : V → ZMod p}
    (h : ∀ i ∈ A,x i=y i) (t : ZMod p) : fresh D A v x t=fresh D A v y t := by
  unfold fresh
  rw [image_congr h]
  have eq : (fun i : neighbors D A v => x i)=(fun i : neighbors D A v => y i) :=
    funext fun i => h _ (mem_filter.mp i.property).1
  rw [eq]

omit [Fintype V] [DecidableEq V] in
theorem rate_nonneg (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (A : Finset V) (v : V) (x : V → ZMod p) (t : ZMod p) :
    0≤fresh D A v x t := by
  unfold fresh
  split
  · rfl
  · exact (product_bounds _ _ (fun i => by exact_mod_cast h i v) t).1

noncomputable def Prefix.extend {A : Finset V} (P : Prefix p V A) (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1)
    (v : V) (hv : v∉A) : Prefix p V (insert v A) where
  value x := P.value x*fresh D A v x (x v)
  nonneg x := mul_nonneg (P.nonneg _) (rate_nonneg D h A v x _)
  onSet x y eq := by
    have old (i : V) (hi : i∈A) := eq i (mem_insert_of_mem hi)
    rw [P.onSet x y old,fresh_congr D A v old,eq v (mem_insert_self ..)]
  distinct x hx := by
    obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hx
    rw [coe_insert,Set.injOn_insert hv]
    refine ⟨P.distinct x hp,?_⟩
    rintro ⟨i,hi,he⟩
    have bad : x v∈A.image x := mem_image.mpr ⟨i,hi,he⟩
    simp [fresh,bad] at ht

noncomputable def lowerRate (p t z : ℕ) : ℝ := max 0 (1-(softError p t+2^t*z)/p)
noncomputable def upperRate (p t : ℕ) : ℝ := 1+softError p t/p

omit [Fintype V] in
theorem fresh_price (w : WeilBound (ZMod p)) (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (A : Finset V)
    (v : V) (x : V → ZMod p) (distinct : Set.InjOn x A) :
    let n := (neighbors D A v).card
    let r := (FiniteLaw.uniform (ZMod p)).expect (fresh D A v x)
    lowerRate p n A.card≤r ∧ r≤upperRate p n := by
  let N := neighbors D A v
  let B := A.image x
  let a := fun i : N => (D i v:ℝ)
  have inj : Function.Injective (fun i : N => x i) := fun i j eq =>
    Subtype.ext (distinct (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 eq)
  have b := excluded_count w (fun i : N => x i) inj a (fun i => by dsimp [a]; exact_mod_cast h i v) B
  have cb : B.card=A.card := card_image_of_injOn distinct
  rw [cb,Fintype.card_coe] at b
  have e : (FiniteLaw.uniform (ZMod p)).expect (fresh D A v x)=(∑ t ∈ Bᶜ,product (fun i : N => x i) a t)/p := by
    rw [FiniteLaw.expect_uniform,ZMod.card]
    congr 1
    unfold fresh
    change (∑ t,if t∈B then 0 else product (fun i : N => x i) a t)=_
    rw [←sum_compl_add_sum B]
    have z : (∑ t ∈ B,if t∈B then 0 else product (fun i : N => x i) a t)=0 :=
      sum_eq_zero fun t ht => by rw [ite_eq_left ht]
    rw [z,add_zero]
    exact sum_congr rfl fun t ht => ite_eq_right (mem_compl.mp ht)
  have pos : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have nn := (FiniteLaw.uniform (ZMod p)).expect_nonneg (rate_nonneg D h A v x)
  dsimp only
  rw [e] at nn ⊢
  constructor
  · apply max_le nn
    rw [sub_div' pos.ne',div_le_div_iff_of_pos_right pos]
    simp only [one_mul]
    linarith only [b.1]
  · apply (div_le_div_of_nonneg_right b.2 pos.le).trans_eq
    rw [add_div,div_self pos.ne']
    rfl

theorem extend_price (w : WeilBound (ZMod p)) (ν : V → FiniteLaw (ZMod p)) {A : Finset V} (P : Prefix p V A)
    (D : V → V → ℚ) (h : ∀ i j,|D i j|≤1) (v : V) (hv : v∉A) (uniform : ν v=FiniteLaw.uniform (ZMod p)) :
    let μ := Sarkozy.FiveType.Blocks.blockLaw ν
    let n := (neighbors D A v).card
    μ.expect P.value*lowerRate p n A.card≤μ.expect (P.extend D h v hv).value ∧
      μ.expect (P.extend D h v hv).value≤μ.expect P.value*upperRate p n := by
  let μ := Sarkozy.FiveType.Blocks.blockLaw ν
  let cost := fun x : V → ZMod p => (FiniteLaw.uniform (ZMod p)).expect (fresh D A v x)
  have refresh (x : V → ZMod p) (t : ZMod p) : (P.extend D h v hv).value (Function.update x v t)=P.value x*fresh D A v x t := by
    have same (i : V) (hi : i∈A) : Function.update x v t i=x i := Function.update_of_ne (ne_of_mem_of_not_mem hi hv) t x
    simp only [Prefix.extend,Function.update_self,P.onSet _ _ same,fresh_congr D A v same]
  have eq : μ.expect (P.extend D h v hv).value=μ.expect (fun x => P.value x*cost x) := by
    rw [←expect_condMean ν v (P.extend D h v hv).value]
    apply μ.expect_congr
    intro x
    change (ν v).expect _=_
    simp only [uniform,refresh,FiniteLaw.expect_const_mul,cost]
  dsimp only
  change μ.expect P.value*_≤μ.expect _ ∧ μ.expect _≤μ.expect P.value*_
  rw [eq,←FiniteLaw.expect_mul_const,←FiniteLaw.expect_mul_const]
  constructor <;> apply μ.expect_mono <;> intro x <;> by_cases hx : P.value x=0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (fresh_price w D h A v x (P.distinct x hx)).1 (P.nonneg x)
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (fresh_price w D h A v x (P.distinct x hx)).2 (P.nonneg x)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
