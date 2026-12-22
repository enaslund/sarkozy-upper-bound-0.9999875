module

public import Supplement.PhysicalUpperSoftNineOldLaw

/-! Integration on the uncorrected softened pair in the same physical chart
as the original two-layer law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Cuts Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem physical_new_expect (w : Target.Weil) (hp : 2^47≤p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (F : (I → ZMod p) → (I → ZMod p) → ℝ) :
    (rawPair hn φ w hp).expect (fun z => F (z.1 ∘ halfChart k) (z.2 ∘ halfChart k)) =
      (halfLaw hn).expect (fun x => (halfLaw hn).expect (fun y =>
        channelH (new φ) x y/kmass (halfLaw hn) (channelH (new φ))*F x y)) := by
  let μ := graphLaw _ hn
  let read := fun x : HalfSpace p k => x ∘ halfChart k
  let B := fun x y : I → ZMod p => channelH (new φ) x y/normalizer hn φ*F x y
  have pair : (rawPair hn φ w hp).expect (fun z => F (read z.1) (read z.2)) =
      (μ.product μ).expect (fun z => B (read z.1) (read z.2)) := by
    unfold FiniteLaw.expect
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rw [raw_weight,raw_chart]
    let H := channelH (p:=p) (new φ) (read x) (read y)
    change μ.weight x*μ.weight y*H/normalizer hn φ*F (read x) (read y) =
      (μ.weight x*μ.weight y)*(H/normalizer hn φ*F (read x) (read y))
    ring
  rw [pair,FiniteLaw.expect_product,new_mass_eq hn φ]
  have chart : μ.map read=halfLaw hn := chart_law hn
  change μ.expect (fun x => μ.expect (fun y => B (read x) (read y)))=(halfLaw hn).expect (fun x => (halfLaw hn).expect (B x))
  rw [←chart,FiniteLaw.expect_map]
  exact μ.expect_congr fun x => (FiniteLaw.expect_map μ read (B (read x))).symm

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
