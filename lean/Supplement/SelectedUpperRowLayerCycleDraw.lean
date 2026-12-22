module

public import Supplement.SelectedUpperRowLayerCycleCounts
public import Supplement.SelectedUpperRowLayerCycleProduct

/-! Drawing the six available labels independently gives the exact
conditional law of the two-cycle product at a fixed charged row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.JointRows Sarkozy.Labellings Sarkozy.PartVLaws Sarkozy.Peyre
open ReservedFold.FoldProduct (mark)
variable {p : ℕ} [Fact p.Prime]

def dup (p : ℕ) : T p×T p≃Y p where
  toFun u := ![u.1,u.2]
  invFun y := (y 0,y 1)
  left_inv _ := rfl
  right_inv y := by funext i;fin_cases i <;> rfl

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p)
    (hb : Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2)) (hx : ∀ t,Row b t (x t))

include hp h3 W hb hx in
theorem cell_pos (t : Fin 2) (j : Fin 3) : (options b t (x t) j).Nonempty := by
  have a := options_card hp h3 W b hb t (x t) (hx t) j
  exact card_pos.mp (Nat.cast_pos.mp ((by positivity : (0:ℝ)<p/20).trans_le a))

noncomputable abbrev cell (t : Fin 2) (j : Fin 3) :=
  Coll.unifOn (options b t (x t) j) (cell_pos hp h3 W b x hb hx t j)
noncomputable abbrev triple (t : Fin 2) := FiniteLaw.pi (cell hp h3 W b x hb hx t)
noncomputable def draw := ((triple hp h3 W b x hb hx 0).product (triple hp h3 W b x hb hx 1)).map (dup p)

theorem cell_cap (t : Fin 2) (j : Fin 3) (u : ZMod p) :
    (cell hp h3 W b x hb hx t j).weight u ≤ 20/(p:ℝ) := by
  apply le_trans (show (cell hp h3 W b x hb hx t j).weight u≤((options b t (x t) j).card:ℝ)⁻¹ from by
    change (if u∈options b t (x t) j then ((options b t (x t) j).card:ℝ)⁻¹ else 0)≤_; split <;> first | exact le_rfl | positivity) ?_
  have h := options_card hp h3 W b hb t (x t) (hx t) j
  rw [←one_div,div_le_div_iff₀ (by exact_mod_cast (cell_pos hp h3 W b x hb hx t j).card_pos)
    (by positivity : (0:ℝ)<p)]
  linarith

theorem draw_expect (f : Y p→ℝ) :
    (draw hp h3 W b x hb hx).expect f=(triple hp h3 W b x hb hx 0).expect
      (fun u=>(triple hp h3 W b x hb hx 1).expect (fun v=>f ![u,v])) := by
  rw [draw,FiniteLaw.expect_map,FiniteLaw.expect_product];rfl

open Classical in
theorem draw_weight (y : Y p) :
    (draw hp h3 W b x hb hx).weight y=if ∀t,Part b t (x t) (y t)
      then ∏t,∏j,((options b t (x t) j).card:ℝ)⁻¹ else 0 := by
  rw [draw,map_equiv_weight]
  change (∏j,(cell hp h3 W b x hb hx 0 j).weight (y 0 j))*
      (∏j,(cell hp h3 W b x hb hx 1 j).weight (y 1 j))=_
  rw [←Fin.prod_univ_two (fun t=>∏j,(cell hp h3 W b x hb hx t j).weight (y t j))]
  split
  next valid =>
    refine prod_congr rfl fun t _=>prod_congr rfl fun j _=>?_
    exact ite_eq_left (((options_iff b t _ _ (hx t)).mp (valid t)) j)
  next invalid =>
    obtain ⟨t,ht⟩ := not_forall.mp invalid
    obtain ⟨j,hj⟩ := not_forall.mp (mt (options_iff b t _ _ (hx t)).mpr ht)
    exact prod_eq_zero (mem_univ t) (prod_eq_zero (mem_univ j) (ite_eq_right hj))

theorem base_given (hn : ∀ t,(fibre b t).Nonempty) (y : Y p) :
    (base b hn).weight (x,y)=(Thin.left (base b hn)).weight x*(draw hp h3 W b x hb hx).weight y := by
  classical
  let D := draw hp h3 W b x hb hx
  let C := ∏t,((fibre b t).card:ℝ)⁻¹
  let u := ∏t,∏j,((options b t (x t) j).card:ℝ)⁻¹
  have u0 : 0<u := prod_pos (fun t _=>prod_pos (fun j _=>inv_pos.mpr (by exact_mod_cast (cell_pos hp h3 W b x hb hx t j).card_pos)))
  have scale (z : Y p) : (base b hn).weight (x,z)=(C/u)*D.weight z := by
    rw [base_weight,draw_weight]
    split <;> first | exact (div_mul_cancel₀ C u0.ne').symm | simp
  have mass : (Thin.left (base b hn)).weight x=C/u := by rw [Thin.left_weight];simp_rw [scale];rw [←mul_sum,D.total,mul_one]
  rw [mass]; exact scale y

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
