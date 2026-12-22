module

public import Supplement.PhysicalUpperSoftNineTraceTable

/-! The three certified physical star estimates in each channel of §26a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.PartV Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

abbrev realMatrix (D : Coeff) (i j : I) : ℝ := D i j

def ChannelStarBounds (D : Coeff) (prices : ℚ × ℚ × ℚ) : Prop :=
  let μ := halfLaw hn
  let K := softStarPart (p:=p) (realMatrix D)
  |μ.expect (fun x => μ.expect (K x))| ≤ (prices.1:ℝ)*(p:ℝ)⁻¹+(prices.2.1:ℝ)*rp p ∧
  nrm μ (center μ (fun x => μ.expect (K x))) ≤ (prices.2.2:ℝ)*rp p ∧
  nrm μ (center μ (fun y => μ.expect (fun x => K x y))) ≤ (prices.2.2:ℝ)*rp p

private theorem channel (hp3 : p%4=3) (w : WeilBound (ZMod p)) (D : Coeff) :
    ChannelStarBounds hn D (traceSummary D) := by
  let T : Coeff := fun i j => D j i
  have h := mass_price hn hp3 w (realMatrix D)
  change _ ≤ rowPrice (realMatrix D) _ + rowPrice (realMatrix T) _ at h
  rw [rowPrice_mass,rowPrice_mass] at h
  have L := left_marginal_price hn hp3 w (realMatrix D)
  change _ ≤ rowPrice (realMatrix T) _ at L
  rw [rowPrice_higher] at L
  have R := right_marginal_price hn hp3 w (realMatrix D)
  rw [rowPrice_higher] at R
  have h1 : (coefficientPrice T false:ℝ) ≤ (max (coefficientPrice D false) (coefficientPrice T false):ℚ) :=
    by exact_mod_cast le_max_right (coefficientPrice D false) (coefficientPrice T false)
  have h2 : (coefficientPrice D false:ℝ) ≤ (max (coefficientPrice D false) (coefficientPrice T false):ℚ) :=
    by exact_mod_cast le_max_left (coefficientPrice D false) (coefficientPrice T false)
  have hr : 0≤rp p := by unfold rp; positivity
  refine ⟨?_,L.trans (mul_le_mul_of_nonneg_right h1 hr),R.trans (mul_le_mul_of_nonneg_right h2 hr)⟩
  unfold traceSummary
  push_cast
  dsimp only [T] at h
  linarith only [h]

/-- Quadratic and higher terms in the normalizer and the larger of the two
centered marginal coefficients for the old and softened physical matrices. -/
theorem physical_channel_star_bounds (hp3 : p%4=3) (w : WeilBound (ZMod p)) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    ChannelStarBounds hn (old k) (oldTraceTable k) ∧ ChannelStarBounds hn (new φ) (newTraceTable k) := by
  rw [←old_trace_coefficients k,←new_trace_coefficients k φ hc]
  exact ⟨channel hn hp3 w _,channel hn hp3 w _⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
