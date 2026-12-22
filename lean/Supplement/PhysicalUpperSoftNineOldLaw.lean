module

public import Supplement.PhysicalUpperSoftNineOldChart

/-! Normalized dense integration equals integration on the original
two-layer graph for arbitrary joint observables, including full marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.BlockAdapter Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
variable (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)

private theorem cut_expect (f : (I → ZMod p) → ℝ) :
    ((spec k).halfLaw hn₂).expect (fun x => f (x ∘ cutChart k))=(halfLaw hn).expect f := by
  rw [upHalfLaw_expect _ _ _ _ _ (fieldGraph_upRestricts _ _) hn₂ hn,←chart_law hn,FiniteLaw.expect_map]
  apply (graphLaw _ hn).expect_congr
  intro x
  apply congrArg f
  funext i
  simp [cutChart,Function.comp_def]

private theorem cut_expect_pair (F : (I → ZMod p) → (I → ZMod p) → ℝ) :
    (((spec k).halfLaw hn₂).product ((spec k).halfLaw hn₂)).expect (fun z => F (z.1 ∘ cutChart k) (z.2 ∘ cutChart k))=
    (halfLaw hn).expect (fun x => (halfLaw hn).expect (F x)) := by
  rw [FiniteLaw.expect_product]
  simp only [cut_expect hn hn₂]
  exact cut_expect hn hn₂ (fun x => (halfLaw hn).expect (F x))

theorem old_mass_eq (h3 : p%4=3) :
    kmass (halfLaw hn) (channelH (old k))=(2:ℝ)^(spec k).mcross*(spec k).cutZ hn₂ := by
  change (halfLaw hn).expect (fun x => (halfLaw hn).expect (channelH (old k) x))=_
  rw [←cut_expect_pair hn hn₂]
  simp only [old_cut_kernel h3,FiniteLaw.expect_const_mul,SpecData.cutZ]

theorem physical_old_expect (h3 : p%4=3) (F : (I → ZMod p) → (I → ZMod p) → ℝ) :
    (graphLaw (G k (Fin 2)) hn₂).expect (fun y => F (half y 0 ∘ halfChart k) (half y 1 ∘ halfChart k)) =
      (halfLaw hn).expect (fun x => (halfLaw hn).expect (fun y =>
        channelH (old k) x y/kmass (halfLaw hn) (channelH (old k))*F x y)) := by
  let D := spec k
  let e := cutChart k
  let P := (D.halfLaw hn₂).product (D.halfLaw hn₂)
  let B := fun z : (D.cut.Half → ZMod p) × (D.cut.Half → ZMod p) => F (z.1 ∘ e) (z.2 ∘ e)
  have hh := D.expect_halves hn₂ (fun x y => F (x ∘ e) (y ∘ e))
  have left (y : V k (Fin 2) → ZMod p) : D.halfL y ∘ e=half y 0 ∘ halfChart k := rfl
  have right (y : V k (Fin 2) → ZMod p) : D.halfR y ∘ e=half y 1 ∘ halfChart k := by
    funext i
    change y ((halfChart k i).1,(halfChart k i).2.1,(1:Fin 2)-0)=_
    rw [sub_zero]
    rfl
  simp only [left,right] at hh
  change (graphLaw _ hn₂).expect (fun y => F (half y 0 ∘ halfChart k) (half y 1 ∘ halfChart k))=
    P.expect (fun z => D.cutK z.1 z.2*B z)/D.cutZ hn₂ at hh
  rw [hh,←cut_expect_pair hn hn₂ (fun x y => channelH (old k) x y/kmass (halfLaw hn) (channelH (old k))*F x y),old_mass_eq hn hn₂ h3]
  have scaled (z : (D.cut.Half → ZMod p) × (D.cut.Half → ZMod p)) :
      channelH (old k) (z.1 ∘ e) (z.2 ∘ e)/((2:ℝ)^D.mcross*D.cutZ hn₂)*B z =
        (D.cutK z.1 z.2*B z)*(D.cutZ hn₂)⁻¹ := by
    rw [old_cut_kernel h3]
    change (2:ℝ)^D.mcross*D.cutK z.1 z.2/(_*_)*B z=_
    field_simp
  change _=P.expect (fun z => channelH (old k) (z.1 ∘ e) (z.2 ∘ e)/((2:ℝ)^D.mcross*D.cutZ hn₂)*B z)
  rw [P.expect_congr scaled,FiniteLaw.expect_mul_const,div_eq_mul_inv]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
