module

public import Supplement.PhysicalUpperLineEdgeProjection
public import Supplement.PhysicalUpperSoftNineFrameRounding

/-! The physical square-affine graph law supplies the angle between
distinct vertex coordinates without a new character-sum hypothesis. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineEdge

open Finset Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.SpectralD
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]

theorem affine_angle (h3 : p%4=3) (m : FiniteLaw (V → ZMod p))
    (hinv : ∀ (s c : ZMod p) (x : V → ZMod p),s≠0 → IsSquare s → m.weight (affLab s c x)=m.weight x)
    (hinj : ∀ (x : V → ZMod p) (k l : V),m.weight x≠0 → k≠l → x k≠x l)
    {i j : V} (hne : i≠j) :
    CoordinateAngle m (· i) (· j) (Nine.Soft.Stars.Frame.single p) := by
  intro u v _ hv
  have hm : meanC (fun z => (v z:ℂ))=0 := by
    rw [FiniteLaw.expect_uniform,ZMod.card,div_eq_zero_iff] at hv
    have hz := hv.resolve_right (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    unfold meanC
    rw [←Complex.ofReal_sum,hz,Complex.ofReal_zero,mul_zero]
  have hh := feat_vert_vert_entry (by omega) h3 m.weight m.nonneg m.total hinv hinj ∅ hne
    (fun z => (u z:ℂ)) (fun z => (v z:ℂ)) hm
  simp only [featKer,kerMap_vertKer,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at hh
  have norms (w : ZMod p → ℝ) : Real.sqrt (l2sq (fun z => (w z:ℂ)))=nrm (FiniteLaw.uniform _) w := by
    simp only [l2sq,Complex.norm_real,Real.norm_eq_abs,sq_abs,nrm,Recentering.ip,FiniteLaw.expect_uniform,ZMod.card]
    congr 1
    rw [div_eq_inv_mul]
    simp only [pow_two]
  rw [norms,norms,mul_assoc] at hh
  exact hh

end Sarkozy.RecordInduction.UpperRepair.LineEdge
