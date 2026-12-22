module

public import Supplement.PhysicalUpperSoftNineHalf
public import Sarkozy.SpectralD.WeilStars
public import Sarkozy.Cuts.Swapped
public import Sarkozy.BracketEnergy.Assembly

/-! Singleton marginals and the complete one-variable star trace of the
physical nine-label half. Both normalizer estimates and marginal defects
use the same uniform coordinate and the same injective roots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

private theorem translated (c : ZMod p) (f : (I → ZMod p) → ℝ) :
    (halfLaw hn).expect (fun x => f (fun i => x i+c))=(halfLaw hn).expect f := by
  simpa only [one_mul] using graphLaw_expect_affine (halfGraph k) (chart_nonempty hn) (α:=1) (by simp) c f

/-- Each individual label is uniform under the physical graph law. -/
theorem coordinate_uniform (i : I) (f : ZMod p → ℝ) :
    (halfLaw hn).expect (fun x => f (x i))=(FiniteLaw.uniform (ZMod p)).expect f := by
  let u := FiniteLaw.uniform (ZMod p)
  let μ := halfLaw hn
  have hi (c : ZMod p) : μ.expect (fun x => f (x i+c))=μ.expect (fun x => f (x i)) :=
    translated hn c (fun x => f (x i))
  have hf (x : I → ZMod p) : u.expect (fun c => f (x i+c))=u.expect f := by
    exact uniform_expect_equiv (Equiv.addLeft (x i)) f
  calc μ.expect (fun x => f (x i)) = u.expect (fun c => μ.expect (fun x => f (x i+c))) := by simp only [hi,FiniteLaw.expect_const]
       _ = μ.expect (fun x => u.expect (fun c => f (x i+c))) := Cuts.expect_comm _ _ _
       _ = u.expect f := by simp only [hf,FiniteLaw.expect_const]

noncomputable def traceFactor (S : Finset I) (x : I → ZMod p) (a : ZMod p) : ℝ :=
  ∏ j ∈ S,chiRe (a-x j)

theorem trace_uniform (S : Finset I) (x : I → ZMod p) :
    (FiniteLaw.uniform (ZMod p)).expect (traceFactor S x)=starMean S x := by
  rw [FiniteLaw.expect_uniform,ZMod.card]
  simp only [starMean,starKer,traceFactor,←mul_sum,div_eq_inv_mul]

/-- Averaging the root labels at a fixed field value yields a constant
equal to the mean of the complete character trace. -/
theorem trace_average (S : Finset I) (a : ZMod p) :
    (halfLaw hn).expect (fun x => traceFactor S x a)=(halfLaw hn).expect (starMean S) := by
  let u := FiniteLaw.uniform (ZMod p)
  let μ := halfLaw hn
  have constant (c : ZMod p) : μ.expect (fun x => traceFactor S x c)=μ.expect (fun x => traceFactor S x a) := by
    have h := translated hn (a-c) (fun x => traceFactor S x a)
    simpa only [traceFactor,show ∀ v : ZMod p,a-(v+(a-c))=c-v by intro v; abel] using h
  calc μ.expect (fun x => traceFactor S x a) = u.expect (fun c => μ.expect (fun x => traceFactor S x c)) := by
          simp only [constant,FiniteLaw.expect_const]
       _ = μ.expect (fun x => u.expect (traceFactor S x)) := Cuts.expect_comm _ _ _
       _ = μ.expect (starMean S) := μ.expect_congr (trace_uniform S)

/-- The actual outer expectation of every nonempty star is bounded with the
exact exceptional constants for degrees one and two. -/
theorem trace_bound (hp2 : p≠2) (w : WeilBound (ZMod p)) {S : Finset I} (hs : S.Nonempty) :
    |(halfLaw hn).expect (starMean S)|≤aConst p S.card := by
  let μ := halfLaw hn
  apply (μ.abs_expect_le _).trans
  rw [←μ.expect_const (aConst p S.card)]
  apply BracketEnergy.expect_le_of_support
  intro x hx
  obtain ⟨_,_,_,inj⟩ := graphWeight_hyps (halfGraph k) (chart_nonempty hn)
  exact abs_starMean_le_aConst hp2 w hs x (fun i _ j _ he => by
    by_contra hij
    exact inj x i j hx hij he)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
