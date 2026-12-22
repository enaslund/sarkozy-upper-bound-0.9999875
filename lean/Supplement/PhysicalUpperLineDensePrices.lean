module

public import Supplement.PhysicalUpperLineDensePinnedLaw

/-! Integrating the free eighteen labels pays their graded Weil insertion
price. The bound applies to any number of distinct external pins and any
validated insertion order. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
open Finset Sarkozy.Labellings Sarkozy.FiveType.Blocks Sarkozy.PartV
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
  (graphPrefix rectangle budget ValidOrder valid_price)

variable {m p : ℕ} [Fact p.Prime] {s : Bool}
private theorem prefix_pinned (D : Matrix m) (h) (x : Fin m → ZMod p) (y : I → ZMod p) (hx : Function.Injective x) :
    (graphPrefix (matrix s D) h (pinned m)).value (pack x y)=1 := by
  simp only [graphPrefix,pinned_inj,hx,ite_true,pinned_rectangle]

private theorem prefix_whole (D : Matrix m) (h) (x : Fin m → ZMod p) (y : I → ZMod p) (hx : Function.Injective x) :
    (graphPrefix (matrix s D) h univ).value (pack x y)=internal p s y*kernel D x y := by
  simp only [graphPrefix,whole_inj,hx,true_and,whole_rectangle,internal,kernel]
  by_cases distinct : Set.InjOn y (univ : Finset I) <;> by_cases dis : ∀ i j,x i≠y j <;>
    simp_all [mul_comm]

noncomputable def halfMass (p : ℕ) [Fact p.Prime] (k : Bool) := (flat p).expect (internal p k)

omit [Fact p.Prime] in
private theorem budget_le (hp : P3≤p) (c : ℕ × ℕ) :
    budget p c ≤ c.1/13550000 + (c.2:ℝ)/183618441838592 := by
  have hq : (183618441838592:ℝ)≤p := by exact_mod_cast (show 183618441838592≤p from hp)
  have hp0 : 0<(p:ℝ) := by linarith only [hq]
  have hs : (13550000:ℝ)≤Real.sqrt p := (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith only [hq])
  have sr := Real.sq_sqrt hp0.le
  have slope : 13550000*Real.sqrt p≤p := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p:ℝ)),sr]
  rw [budget,add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℝ)<13550000)]
    nlinarith only [mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg c.1 : (0:ℝ)≤c.1)]
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hq

omit [Fact p.Prime] in
theorem multipliers (hp : P3≤p) (c : ℕ × ℕ) (t : ℝ) (ht : 0≤t)
    (ok : c.1/13550000+(c.2:ℝ)/183618441838592 ≤ t/(1+t)) :
    1-t ≤ 1-budget p c ∧ Real.exp (budget p c) ≤ 1+t := by
  have pt : 0<1+t := by linarith only [ht]
  have b := (budget_le hp c).trans ok
  have prod : budget p c*(1+t) ≤ t := (le_div_iff₀ pt).mp b
  have paid : 1-budget p c≤Real.exp (-budget p c) := by linarith only [Real.add_one_le_exp (-budget p c)]
  have gate := mul_le_mul_of_nonneg_left paid (Real.exp_pos (budget p c)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at gate
  constructor
  · apply sub_le_sub_left (b.trans _) 1
    apply (div_le_iff₀ pt).mpr
    nlinarith only [sq_nonneg t]
  · have safe : 1/(1+t) ≤ 1-budget p c := (div_le_iff₀ pt).mpr (by linarith only [prod])
    have pass := (mul_le_mul_of_nonneg_left safe (Real.exp_pos (budget p c)).le).trans gate
    rw [mul_one_div,div_le_iff₀ pt] at pass
    simpa only [one_mul] using pass

theorem half_price (h3 : p%4=3) (w : WeilBound (ZMod p)) (s : Bool)
    (l : List I) (c : ℕ × ℕ) (hv : ValidOrder (original s) ∅ l c) :
    1-budget p c ≤ halfMass p s ∧ halfMass p s ≤ Real.exp (budget p c) := by
  let D := original s
  let h := (old_edges s).1
  let ν := fun _ : I => FiniteLaw.uniform (ZMod p)
  have bounds := valid_price w h3 D h (old_edges s).2.1 ν ∅ l c hv (fun _ _ => rfl)
  have eq : (graphPrefix (p:=p) D h ∅).value=fun _ => 1 := by
    funext x
    simp [graphPrefix,rectangle]
  dsimp only at bounds
  rw [eq,FiniteLaw.expect_const,one_mul,one_mul] at bounds
  have flat_eq := Sarkozy.Variance.CharacterGraph.label_expect_block (internal p s)
  change halfMass p s=(blockLaw ν).expect (graphPrefix D h univ).value at flat_eq
  rwa [flat_eq]

theorem scaled_price (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Matrix m) (unit : ∀ i j,|D i j|≤1)
    (x : Fin m → ZMod p) (hx : Function.Injective x) (l : List (Sites m)) (c : ℕ × ℕ)
    (hv : ValidOrder (matrix s D) (pinned m) l c) :
    let r := (halfLaw hn).expect (kernel D x)
    1-budget p c ≤ halfMass p s*r ∧ halfMass p s*r ≤ Real.exp (budget p c) := by
  have b := valid_price w h3 (matrix s D) (matrix_unit s D unit) (matrix_skew s D) (fixedLaws x)
    (pinned m) l c hv (fixed_uniform x)
  dsimp only at b
  simpa only [fixed_expect,prefix_pinned D _ x _ hx,prefix_whole D _ x _ hx,FiniteLaw.expect_const,one_mul,
    flat_density h3 hn,halfMass] using b

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
