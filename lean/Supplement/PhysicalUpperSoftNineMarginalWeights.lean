module

public import Supplement.PhysicalUpperSoftNineNewLaw
public import Supplement.PhysicalUpperSoftNineCorrected
public import Supplement.PhysicalUpperSoftNineRecentered
public import Sarkozy.Cuts.RestrictionInj

/-! The complete old and new marginal weights in the same nine-coordinate
chart. The identities also hold outside the common one-layer support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

def reader (p : ℕ) (k : Fin 3) : HalfSpace p k ≃ (I → ZMod p) where
  toFun f := f ∘ halfChart k
  invFun g := g ∘ (halfChart k).symm
  left_inv f := by funext v; simp [Function.comp_def]
  right_inv g := by funext i; simp [Function.comp_def]

private theorem weight_of_integral {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : FiniteLaw X) (μ : FiniteLaw Y) (e : X ≃ Y) (r : Y → ℝ)
    (eq : ∀ f : Y → ℝ,P.expect (f ∘ e)=μ.expect (fun y => r y*f y)) (x : X) :
    P.weight x=μ.weight (e x)*r (e x) := by
  have b := eq (fun y => if y=e x then 1 else 0)
  simp only [Function.comp_def,Equiv.apply_eq_iff_eq,expect_indicator_eq] at b
  exact b.trans (by simp [FiniteLaw.expect,mul_ite])

noncomputable abbrev rawNorm (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) :=
  normalizedKernel (halfLaw hn) (channelH (p:=p) D)

theorem old_chart_weight (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (x : HalfSpace p k) : (oldMarginal hn₂).weight x=(halfLaw hn).weight (reader p k x)*
      rowFun (halfLaw hn) (rawNorm hn (old k)) (reader p k x) := by
  apply weight_of_integral
  intro f
  rw [oldMarginal,FiniteLaw.expect_map]
  have b := physical_old_expect hn hn₂ h3 (fun u _ => f u)
  simp only [FiniteLaw.expect_mul_const] at b
  exact b

theorem new_chart_weights (w : Target.Weil) (hp : 2^47≤p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) (x : HalfSpace p k) :
    let ν := rawPair hn φ w hp
    let μ := halfLaw hn
    let e := reader p k
    let K := rawNorm hn (new φ)
    mX ν x=μ.weight (e x)*rowFun μ K (e x) ∧
    mY ν x=μ.weight (e x)*rowFun μ (fun v u => K u v) (e x) := by
  let ν := rawPair hn φ w hp
  let μ := halfLaw hn
  let e := reader p k
  let K := rawNorm hn (new φ)
  change (margX ν).weight x=μ.weight (e x)*rowFun μ K (e x) ∧
         (margY ν).weight x=μ.weight (e x)*rowFun μ (fun v u => K u v) (e x)
  constructor
  · apply weight_of_integral
    intro f
    rw [←expect_fst]
    have b := physical_new_expect w hp hn φ (fun u _ => f u)
    simp only [FiniteLaw.expect_mul_const] at b
    exact b
  · apply weight_of_integral
    intro f
    rw [←expect_snd]
    have b := physical_new_expect w hp hn φ (fun _ v => f v)
    apply b.trans
    change μ.expect (fun u => μ.expect (fun v => K u v*f v))=μ.expect (fun v => rowFun μ (fun v u => K u v) v*f v)
    rw [Cuts.expect_comm]
    simp only [FiniteLaw.expect_mul_const,rowFun]

theorem base_chart_weight (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (x : HalfSpace p k) :
    (graphLaw _ hn).weight x=(halfLaw hn).weight (reader p k x) := by
  have b := weight_of_integral (graphLaw _ hn) (halfLaw hn) (reader p k) (fun _ => 1) (fun f => by
    simp only [one_mul]
    rw [←chart_law hn,FiniteLaw.expect_map]
    rfl) x
  simpa only [mul_one] using b

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
