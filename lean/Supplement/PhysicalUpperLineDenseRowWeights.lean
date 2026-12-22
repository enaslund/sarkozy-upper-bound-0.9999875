module

public import Supplement.PhysicalUpperLineDenseChartDensity
public import Sarkozy.Cuts.RestrictionInj

/-! On the same eighteen-site chart, each marginal of the raw law is the
one-layer weight times its normalized row or column. The old marginal has
the same formula with the original signed matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion

open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.F7Repair
variable {p : ℕ} [Fact p.Prime] {s : Bool}

noncomputable abbrev normalizer (μ : FiniteLaw (I → ZMod p)) (D : Coeff) :=
  Zdense μ (fun i j => (D i j:ℝ))

noncomputable def row (μ : FiniteLaw (I → ZMod p)) (D : Coeff) (x : I → ZMod p) (flip : Bool) :=
  μ.expect (fun y => if flip then channelH D y x else channelH D x y)

theorem normalizer_eq (μ : FiniteLaw (I → ZMod p)) (D : Coeff) :
    normalizer μ D = μ.expect (fun x => row μ D x false) := by
  simp only [normalizer,Zdense,row,FiniteLaw.expect,Bool.false_eq_true,ite_false,mul_sum,←mul_assoc,channelH]

theorem old_weight (hn : (injLabellings (ZMod p) (G s)).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (h3 : p%4=3) (x : I → ZMod p) :
    let μ := halfLaw hn
    (oldMarginal hn₂).weight x=μ.weight x*(row μ (original s) x false/normalizer μ (original s)) := by
  have b := oldPair_expect hn hn₂ h3 (fun u _ => if u=x then (1:ℝ) else 0)
  have marg : (oldMarginal hn₂).weight x=(oldPair hn₂).expect (fun z => if z.1=x then 1 else 0) := by
    rw [←expect_indicator_eq,←(oldPair_marginals hn₂).1,FiniteLaw.expect_map]
    rfl
  rw [marg,b]
  simp only [Kdense,FiniteLaw.expect_mul_const]
  simp [FiniteLaw.expect,row,channelH,div_eq_mul_inv,normalizer,mul_ite,sum_mul,mul_assoc]

theorem raw_weights (v : Fin 3) (a : Fin 4) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (x : I → ZMod p) :
    let μ := halfLaw hn
    let ν := rawPair v a hp h3 w hn
    let d := normalizer μ (component v a)
    mX ν x = μ.weight x*(row μ (component v a) x false/d) ∧
      mY ν x = μ.weight x*(row μ (component v a) x true/d) := by
  let μ := halfLaw hn
  let D := component v a
  let Z := normalizer μ D
  constructor
  · change (∑ y,μ.weight x*μ.weight y*(channelH D x y/Z))=μ.weight x*(row μ D x false/Z)
    simp only [row,Bool.false_eq_true,ite_false,FiniteLaw.expect,mul_sum,div_eq_mul_inv,sum_mul,mul_assoc]
  · change (∑ y,μ.weight y*μ.weight x*(channelH D y x/Z))=μ.weight x*(row μ D x true/Z)
    simp only [row,ite_true,FiniteLaw.expect,mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro y _
    ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion
