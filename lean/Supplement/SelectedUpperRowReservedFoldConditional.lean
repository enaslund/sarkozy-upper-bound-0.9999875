module

public import Supplement.SelectedUpperRowReservedFoldSupport

/-! Exact conditional row of the product law, including its normalization.
Bounds on the three atom sizes price every eligible cross collision at
19.01/p and every within-triple collision at 12.01/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.Labellings Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem card_estimate (hp : 10^14≤p) (n : ℕ) (h : (p:ℝ)/4-5≤n) :
    0<(n:ℝ) ∧ (n:ℝ)⁻¹ ≤ (4001/1000)/(p:ℝ) := by
  have hp' : (10:ℝ)^14 ≤ p := by exact_mod_cast hp
  have a : 0<(n:ℝ) := by linarith
  refine ⟨a,?_⟩; rw [←one_div,div_le_div_iff₀ a (by linarith : (0:ℝ)<p)]; linarith

private theorem free_estimate (hp : 10^14≤p) (b : Y p) : ((freeSet b).card:ℝ)⁻¹≤(1001/1000)/(p:ℝ) := by
  have hp' : (10:ℝ)^14 ≤ p := by exact_mod_cast hp
  have P : (0:ℝ)<(freeSet b).card := Nat.cast_pos.mpr (card_pos.mpr (free_nonempty hp b))
  rw [←one_div,div_le_div_iff₀ P (by linarith : (0:ℝ)<p)]
  have c := card_middle b
  have N : (M b).card≤p := by omega
  rw [freeSet,card_compl,ZMod.card,Nat.cast_sub N]
  have c' : ((M b).card:ℝ)≤3 := by exact_mod_cast c
  linarith

theorem neighbour_nonempty (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : rowOK b x) :
    (backward b (x 2)).Nonempty ∧ (forward b (x 0)).Nonempty := by
  exact ⟨card_pos.mp (Nat.cast_pos.mp (card_estimate hp _ (backward_card h3 W b _ hx.2.2).1).1),
    card_pos.mp (Nat.cast_pos.mp (card_estimate hp _ (forward_card W b _ hx.1).1).1)⟩

noncomputable def pinnedBox (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : rowOK b x) :=
  box (Coll.unifOn (backward b (x 2)) (neighbour_nonempty hp h3 W b x hx).1) (freeLaw hp b)
    (Coll.unifOn (forward b (x 0)) (neighbour_nonempty hp h3 W b x hx).2)

private theorem box_conditions (b x y : Y p) (hx : rowOK b x) : baseOK b x y ↔
    y 0∈backward b (x 2) ∧ y 1∈freeSet b ∧ y 2∈forward b (x 0) := by
  rw [baseOK, and_iff_right hx]; simp only [rowOK,backward,forward,mem_filter]; tauto

theorem pinned_factor (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : rowOK b x) (y : Y p) :
    (physicalBase hp h3 W b).weight (x,y)=(Thin.left (physicalBase hp h3 W b)).weight x*(pinnedBox hp h3 W b x hx).weight y := by
  let B := pinnedBox hp h3 W b x hx
  let a := ((backward b (x 2)).card:ℝ)
  let f := ((freeSet b).card:ℝ)
  let c := ((forward b (x 0)).card:ℝ)
  let z := atom b*a*f*c
  have d := neighbour_nonempty hp h3 W b x hx
  have a0 : a≠0 := (Nat.cast_pos.mpr (card_pos.mpr d.1) : (0:ℝ)<a).ne'
  have f0 : f≠0 := (Nat.cast_pos.mpr (card_pos.mpr (free_nonempty hp b)) : (0:ℝ)<f).ne'
  have c0 : c≠0 := (Nat.cast_pos.mpr (card_pos.mpr d.2) : (0:ℝ)<c).ne'
  have H (v : Y p) : (physicalBase hp h3 W b).weight (x,v)=z*B.weight v := by
    classical
    rw [support_weight]
    change _=z*(box _ _ _).weight v
    rw [box_weight,if_congr (box_conditions b x v hx) rfl rfl]
    change (if _∧_∧_ then atom b else 0)=z*((if v 0∈backward b (x 2) then a⁻¹ else 0)*
      ((if v 1∈freeSet b then f⁻¹ else 0)*(if v 2∈forward b (x 0) then c⁻¹ else 0)))
    by_cases A : v 0∈backward b (x 2) <;> by_cases F : v 1∈freeSet b <;> by_cases C : v 2∈forward b (x 0) <;>
      simp only [A,F,C,and_true,and_false,ite_true,ite_false,mul_zero,zero_mul]; dsimp only [z]; field_simp
  have marginal : (Thin.left (physicalBase hp h3 W b)).weight x=z := by
    rw [Thin.left_weight]; simp only [H,←mul_sum,B.total,mul_one]
  rw [marginal]; exact H y

private theorem uniform_atom (S : Finset (ZMod p)) (h : S.Nonempty) (t : ZMod p) :
    (Coll.unifOn S h).weight t ≤ (S.card:ℝ)⁻¹ := by
  change (if t∈S then _ else 0)≤_; split <;> first | exact le_rfl | positivity

/-- The two row losses are intentionally separate. Internal failures affect
the retained marginal, and only cross failures enter the Schur charge. -/
theorem pinned_losses (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : rowOK b x) :
    (pinnedBox hp h3 W b x hx).expect (fun y=>mark (crossBad x y)) ≤ (1901/100)/(p:ℝ) ∧
    (pinnedBox hp h3 W b x hx).expect (fun y=>mark (insideBad y)) ≤ (1201/100)/(p:ℝ) := by
  let a := Coll.unifOn (backward b (x 2)) (neighbour_nonempty hp h3 W b x hx).1
  let f := freeLaw hp b
  let c := Coll.unifOn (forward b (x 0)) (neighbour_nonempty hp h3 W b x hx).2
  let k := (4001/1000)/(p:ℝ)
  let m := (1001/1000)/(p:ℝ)
  have A (u : ZMod p) : a.weight u≤k := (uniform_atom _ _ u).trans (card_estimate hp _ (backward_card h3 W b _ hx.2.2).1).2
  have F (u : ZMod p) : f.weight u≤ m := (uniform_atom _ _ u).trans (free_estimate hp b)
  have C (u : ZMod p) : c.weight u≤k := (uniform_atom _ _ u).trans (card_estimate hp _ (forward_card W b _ hx.1).1).2
  have mk : m≤k := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)
  have q := (show 0≤(p:ℝ)⁻¹ by positivity)
  constructor
  · apply (box_cross a f c x A F C).trans; dsimp only [k,m]; simp only [div_eq_mul_inv]; norm_num; linarith only [q]
  · apply (box_inside a f c (fun u=>(F u).trans mk) C).trans; dsimp only [k]; simp only [div_eq_mul_inv]; norm_num; linarith only [q]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
