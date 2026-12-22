module

public import Supplement.PhysicalUpperSoftNinePinnedLaw

/-! Pointwise row and column bounds on the two physical cross kernels.
The multiplier is the same nine-label completion mass in both channels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.FiveType.Blocks
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def halfMass (p : ℕ) [Fact p.Prime] (k : Fin 3) := (flat p).expect (internal p k)

theorem halfMass_price (w : WeilBound (ZMod p)) (h3 : p%4=3) (k : Fin 3) :
    1-budget p (halfCap k)≤halfMass p k ∧ halfMass p k≤Real.exp (budget p (halfCap k)) := by
  have model := Sarkozy.Variance.CharacterGraph.label_expect_block (internal p k)
  change halfMass p k=(blockLaw (fun _ : I => FiniteLaw.uniform (ZMod p))).expect (internal p k) at model
  rw [model]
  exact physical_half_price w h3 k

private theorem pinned_row (w : WeilBound (ZMod p)) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) (u : ∀ i j,|D i j|≤1)
    (flip : Bool) (l : List Whole) (c : ℕ × ℕ) (valid : ValidOrder (joint k (oriented flip D)) pinned l c)
    (x : I → ZMod p) (hx : x∈injLabellings (ZMod p) (halfGraph k)) :
    1-budget p c ≤ halfMass p k*rowFun (halfLaw hn) (channelH (oriented flip D)) x ∧
      halfMass p k*rowFun (halfLaw hn) (channelH (oriented flip D)) x ≤ Real.exp (budget p c) := by
  let J := oriented flip D
  have bounds := valid_price w h3 (joint k J) (joint_unit k D u flip) (joint_skew k J)
    (fixedLaws x) pinned l c valid (fixed_uniform x)
  dsimp only at bounds
  simp only [fixed_expect,pinned_kernel,whole_kernel,FiniteLaw.expect_const,mul_assoc,FiniteLaw.expect_const_mul,
    flat_density h3 hn] at bounds
  have pos : 0 < internal p k x := by rw [internal_eq h3,ite_eq_left hx]; exact internalScale_pos k
  exact ⟨(mul_le_mul_iff_right₀ pos).mp bounds.1,(mul_le_mul_iff_right₀ pos).mp bounds.2⟩

theorem oriented_kernel (h3 : p%4=3) (D : Coeff) (x y : I → ZMod p) :
    channelH (oriented true D) x y=channelH D y x := by
  have dis : (∀ i j,x i≠y j) ↔ (∀ j i,y j≠x i) := ⟨fun h j i => (h i j).symm,fun h i j => (h j i).symm⟩
  have term (i j : I) : cross (oriented true D) x y i j=cross D y x j i := by
    have v : chiRe (x i-y j)= -chiRe (y j-x i) :=
      (congrArg (fun z : ZMod p => chiRe z) (by abel : x i-y j= -(y j-x i))).trans
        (chiRe_neg (p:=p) (by omega) h3 _)
    simp only [cross,oriented,ite_true,Rat.cast_neg,v]
    ring
  rw [cross_kernel,cross_kernel]
  have mask : (if ∀ i j,x i≠y j then (1:ℝ) else 0)=(if ∀ j i,y j≠x i then 1 else 0) := by simp only [dis]
  have prod : (∏ i,∏ j,cross (oriented true D) x y i j)=∏ j,∏ i,cross D y x j i := by
    simp only [term]
    exact prod_comm
  exact congrArg₂ (·*·) mask prod

def RowInterval (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) (c : ℕ × ℕ) : Prop :=
  ∀ x ∈ injLabellings (ZMod p) (halfGraph k), ∀ flip,
    let row := (halfLaw hn).expect (fun y => if flip=true then channelH D y x else channelH D x y)
    1-budget p c ≤ halfMass p k*row ∧ halfMass p k*row ≤ Real.exp (budget p c)

theorem physical_row_intervals (w : WeilBound (ZMod p)) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    RowInterval hn (old k) (oldCap k) ∧ RowInterval hn (new φ) (newCap k) := by
  have interp (D : Coeff) (h : ∀ i j,|D i j|≤1) (c : ℕ × ℕ) (ls : Bool → List Whole)
      (proof : ∀ s,ValidOrder (joint k (oriented s D)) pinned (ls s) c) : RowInterval hn D c := by
    intro x hx s
    have b := pinned_row w h3 hn D h s _ _ (proof s) x hx
    cases s
    · exact b
    · simpa only [rowFun,oriented_kernel h3,ite_true] using b
  exact ⟨interp _ (old_edges k).1 _ _ (old_orders k),interp _ (new_edges k φ) _ _ (new_orders k φ hc)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
