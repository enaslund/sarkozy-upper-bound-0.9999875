module

public import Supplement.SelectedMiddleL20UniformRectangle
public import Supplement.SelectedMiddleL20UniformPins

/-! The protected Schur price and both classes of pins on the uniform chamber. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC

variable {p : ℕ} {r : ℝ} (d : PrimeRange p r)
include d

variable [Fact p.Prime] [Nonempty (CoreT (ZMod p))]
variable [Nonempty (PairT (ZMod p))]

theorem PrimeRange.schur (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    price p (rectPrice p) ≤ 5*r^3+schurCap r := by
  have hr := d.radius.pos
  have hc := d.rectangle h3 ao
  have hc0 : 0≤rectPrice p := Real.sqrt_nonneg _
  have ha0 : 0≤aNorm p := nrm_nonneg _ _
  have hA := (mul_le_mul (d.a h3 w ao) hc hc0 (by positivity)).trans (a_times_rectangle d.radius)
  have hb0 : 0≤bPrice p := by unfold bPrice eta; positivity
  unfold price
  apply add_le_add d.head_cost
  apply twoBlock_le_of_det (add_le_add hA (d.protected h3 ao))
    (add_le_add (pow_le_pow_left₀ hc0 hc 2) d.b) _ (schur_protected d.radius)
    (schur_complement d.radius) (schur_determinant d.radius)
  simpa only [abs_of_nonneg hb0] using d.b

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
