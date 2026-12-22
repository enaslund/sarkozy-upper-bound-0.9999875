module

public import Supplement.SelectedUpperRowLayerCycleDraw

/-! Over the product of the two rotation orbits, exactly 27 possible
cross-parity equalities can spoil a completion of a charged outer row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
open ReservedFold.FoldProduct (mark mark_nonneg mark_exists expect_mark)
open Sarkozy.JointRows.StarOps (expect_finset_sum)
variable {p : ℕ} [Fact p.Prime]

private def bad (x y : Y p) (k : Fin 3) (i j : Fin 3) : Prop :=
  if k=0 then y 1 j=y 0 i else if k=1 then y 0 i=x 1 j else y 1 j=x 0 i

omit [Fact p.Prime] in
private theorem bad_iff (x y : Y p) : (∃ k : Fin 3×Fin 3×Fin 3,bad x y k.1 k.2.1 k.2.2) ↔ ¬(Across y ∧ Mixed x y) := by
  constructor
  · rintro ⟨⟨k,i,j⟩,e⟩ ⟨a,u,v⟩;fin_cases k
    · exact a i j e.symm
    · exact v j i e.symm
    · exact u i j e.symm
  · intro h;by_contra n
    apply h
    exact ⟨fun i j e=>n ⟨(0,i,j),e.symm⟩,fun i j e=>n ⟨(2,i,j),e.symm⟩,fun j i e=>n ⟨(1,i,j),e.symm⟩⟩

theorem draw_loss (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p)
    (hb : Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2)) (hx : ∀ t,Row b t (x t)) :
    (draw hp h3 W b x hb hx).expect (fun y=>mark (¬(Across y ∧ Mixed x y)))≤540/(p:ℝ) := by
  let D := draw hp h3 W b x hb hx
  let π := triple hp h3 W b x hb hx
  let cap := 20/(p:ℝ)
  have atom (t j u) : (π t).expect (fun w=>mark (w j=u))≤cap := by
    rw [show (π t).expect (fun w=>mark (w j=u))=(cell hp h3 W b x hb hx t j).expect (fun w=>mark (w=u))
      from FiniteLaw.expect_pi_coordinate (cell hp h3 W b x hb hx t) j (fun w=>mark (w=u)),expect_mark]
    exact cell_cap hp h3 W b x hb hx t j u
  have cost (e : Fin 3×Fin 3×Fin 3) : D.expect (fun y=>mark (bad x y e.1 e.2.1 e.2.2))≤cap := by
    obtain ⟨k,i,j⟩ := e
    rw [draw_expect]
    fin_cases k
    · apply (π 0).expect_le_const;intro u;exact atom 1 j (u i)
    · change (π 0).expect (fun u=>(π 1).expect (fun _=>mark (u i=x 1 j)))≤cap
      simp only [FiniteLaw.expect_const]; exact atom 0 i _
    · change (π 0).expect (fun _=>(π 1).expect (fun v=>mark (v j=x 0 i)))≤cap
      rw [FiniteLaw.expect_const];exact atom 1 j _
  have pt (y : Y p) : mark (¬(Across y ∧ Mixed x y))≤∑ e : Fin 3×Fin 3×Fin 3,mark (bad x y e.1 e.2.1 e.2.2) := by
    rw [←propext (bad_iff x y)]; exact mark_exists _
  apply (D.expect_mono pt).trans
  rw [expect_finset_sum]
  apply (sum_le_sum (fun i _=>cost i)).trans_eq
  simp [cap,Fintype.card_prod];ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
