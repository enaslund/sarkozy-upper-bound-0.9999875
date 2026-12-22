module

public import Supplement.SelectedUpperRowPathFirstMoments
public import Supplement.SelectedUpperRowPathNonstar
public import Supplement.SelectedUpperRowPathCollision
public import Supplement.SelectedUpperRowPathRestricted
public import Supplement.SelectedUpperRowPathNormalization

/-! The physical matching and folded path covariances are their respective
centered stars up to a finite, norm-controlled error at every upper prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

theorem chart_error (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective b) (s : Bool) (f g : Y p→ℝ) :
    let μ := ref hp h3 W b
    let D := sign s
    let r := (√(p:ℝ))⁻¹
    |kf μ (RowsA.chartKernel μ (Coll.rawKer D)) f g-kf μ (Coll.starKer D) (cen μ f) (cen μ g)|≤
      100000*r^2*nrm μ f*nrm μ g := by
  apply error_of_parts hp h3 W b hb s (coarse_star hp h3 W b s) _ (collision hp h3 W b s) f g
  simpa only [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p),div_eq_mul_inv] using nonstar hp h3 W b s

theorem cov_star_error (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective b) (s : Bool) (P : FiniteLaw (Y p×Y p)) (hP : FlatOn P (event s b)) (f g : Y p→ℝ) :
    let μ := ref hp h3 W b
    let r := (√(p:ℝ))⁻¹
    |cov P f g-kf μ (Coll.starKer (sign s)) (cen μ f) (cen μ g)|≤100000*r^2*nrm μ f*nrm μ g := by
  rw [cov_eq_chart s hp h3 W b hb P hP]
  exact chart_error hp h3 W b hb s f g

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
